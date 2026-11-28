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

#[cfg(unix)]
#[test]
fn interrupt_wakes_the_cli_waiting_for_a_piped_line() {
    use std::io::{BufRead, BufReader, Write};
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
    // Reap the child even if it waited for EOF instead of handling Ctrl-C.
    drop(input);
    waiter.join().unwrap();
    assert_eq!(status.unwrap().unwrap().code(), Some(130));
    assert_eq!(output.read_line(&mut String::new()).unwrap(), 0);
}
