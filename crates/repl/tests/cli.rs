use std::process::Command;

fn levy() -> Command {
    Command::new(env!("CARGO_BIN_EXE_levy"))
}

#[cfg(target_os = "linux")]
#[test]
fn a_failed_stdout_write_is_reported() {
    for args in [&["-e", "x"][..], &["--help"]] {
        let full = std::fs::OpenOptions::new()
            .write(true)
            .open("/dev/full")
            .unwrap();
        let output = levy().args(args).stdout(full).output().unwrap();
        assert!(!output.status.success());
        assert!(
            String::from_utf8(output.stderr)
                .unwrap()
                .contains("cannot write standard output")
        );
    }
}

#[test]
fn a_closed_output_pipe_ends_the_batch_quietly() {
    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let output = levy()
        .args(["-e", "x", "-e", ":unknown"])
        .stdout(writer)
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
}

/// Outside the prompt, Ctrl-C ends levy as it ends any other command: by the
/// signal, which is what tells a shell running it in a script to stop the
/// script too. Here levy waits for the rest of a piped line.
#[cfg(unix)]
#[test]
fn ctrl_c_ends_a_run_that_asks_nothing() {
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::Duration;

    let mut child = levy()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    input.write_all(b":fuel\nunfinished").unwrap();
    // The first line is answered once levy has set itself up.
    let mut response = String::new();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    output.read_line(&mut response).unwrap();
    assert!(response.contains("units of fuel"));
    assert!(
        Command::new("kill")
            .args(["-s", "INT", &child.id().to_string()])
            .status()
            .unwrap()
            .success()
    );

    let (send, receive) = mpsc::channel();
    let waiter = std::thread::spawn(move || send.send(child.wait()).unwrap());
    let status = receive.recv_timeout(Duration::from_secs(5));
    // Reap the child even if it went on waiting for the rest of the line.
    drop(input);
    waiter.join().unwrap();
    // SIGINT is signal 2 on every Unix.
    assert_eq!(status.unwrap().unwrap().signal(), Some(2));
    assert_eq!(output.read_line(&mut String::new()).unwrap(), 0);
}
