//! `levy`: a REPL for Lévy-optimal λ-calculus reduction.

mod dot;
mod session;

use std::io::{self, BufRead, IsTerminal, Write};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, SyncSender};

use rustyline::DefaultEditor;
use rustyline::error::ReadlineError;

use session::{Outcome, Output, Session};

const USAGE: &str = "\
Usage: levy [OPTIONS] [FILE]...

Loads the given files, then reads statements from the prompt.

Options:
  -e, --eval STATEMENT   run STATEMENT after loading the files, then exit
  -h, --help             show this text

With `-e`, or when standard input is not a terminal, nothing is asked: the
statements are run and the exit status tells whether all of them worked.
Each `-e` and each line of standard input is one statement or command, as at
the prompt, so a script whose statements run over several lines is run as FILE
or with `:load`.";

/// The exit status of a run that Ctrl-C put an end to, as shells report it.
const INTERRUPTED: u8 = 130;

/// What the command line asks for.
#[derive(Debug, Default, PartialEq, Eq)]
struct Options {
    files: Vec<String>,
    eval: Vec<String>,
    help: bool,
}

fn options(arguments: impl IntoIterator<Item = String>) -> Result<Options, String> {
    let mut options = Options::default();
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "-h" | "--help" => options.help = true,
            "-e" | "--eval" => {
                let statement = arguments
                    .next()
                    .ok_or_else(|| format!("`{argument}` needs a statement"))?;
                options.eval.push(statement);
            }
            flag if flag.starts_with('-') => return Err(format!("unknown option `{flag}`")),
            _ => options.files.push(argument),
        }
    }
    Ok(options)
}

/// Results go to standard output and remarks to standard error.
#[derive(Default)]
struct Console {
    write_error: Option<io::ErrorKind>,
}

impl Console {
    fn status(&self) -> ExitCode {
        match self.write_error {
            None | Some(io::ErrorKind::BrokenPipe) => ExitCode::SUCCESS,
            Some(_) => ExitCode::FAILURE,
        }
    }
}

impl Output for Console {
    fn line(&mut self, text: &str) {
        if !self.is_closed()
            && let Err(error) = writeln!(io::stdout().lock(), "{text}")
        {
            self.write_error = Some(error.kind());
            if error.kind() != io::ErrorKind::BrokenPipe {
                self.remark(&format!("levy: cannot write standard output: {error}"));
            }
        }
    }

    fn remark(&mut self, text: &str) {
        // Nothing can be done about a standard error that is gone.
        let _ = writeln!(io::stderr().lock(), "{text}");
    }

    fn is_closed(&self) -> bool {
        self.write_error.is_some()
    }
}

/// A session, where it writes, and how its inputs have fared.
struct Runner {
    session: Session,
    console: Console,
    /// Set by Ctrl-C while an evaluation runs.
    interrupt: Arc<AtomicBool>,
    failed: bool,
}

enum PipedInput {
    Line(io::Result<String>),
    End,
}

/// Where a run takes its statements from, which also decides what its exit
/// status says.
enum Mode {
    /// A person types them at the prompt. What fails there is answered
    /// there, so the exit status says only whether the output could be
    /// written.
    Prompt,
    /// The `-e` options give them. The exit status says whether all of them
    /// worked, and is 130 if Ctrl-C cut the run short.
    Eval,
    /// Standard input, which is not a terminal, gives one per line, and the
    /// exit status is as for `-e`. A pipe can stay open indefinitely, even
    /// halfway through a line, so the lines come through this channel, which
    /// the interrupt handler can wake as well.
    Piped(SyncSender<PipedInput>, Receiver<PipedInput>),
}

impl Mode {
    /// The mode that the options and standard input call for.
    fn of(options: &Options) -> Mode {
        if !options.eval.is_empty() {
            Mode::Eval
        } else if io::stdin().is_terminal() {
            Mode::Prompt
        } else {
            let (send, receive) = mpsc::sync_channel(1);
            Mode::Piped(send, receive)
        }
    }
}

impl Runner {
    fn new(wake_stdin: Option<SyncSender<PipedInput>>) -> Runner {
        let interrupt = Arc::new(AtomicBool::new(false));
        let flag = Arc::clone(&interrupt);
        if let Err(error) = ctrlc::set_handler(move || {
            flag.store(true, Ordering::Relaxed);
            if let Some(send) = &wake_stdin {
                // A queued line already wakes the reader, which checks the flag.
                let _ = send.try_send(PipedInput::End);
            }
        }) {
            eprintln!("levy: cannot install Ctrl-C handler: {error}");
        }
        Runner {
            session: Session::new(Arc::clone(&interrupt)),
            console: Console::default(),
            interrupt,
            failed: false,
        }
    }

    fn note(&mut self, outcome: Outcome) -> Outcome {
        self.failed |= outcome.failed;
        outcome
    }

    fn load(&mut self, path: &str) -> Outcome {
        let outcome = self.session.load(path, &mut self.console);
        self.note(outcome)
    }

    fn feed(&mut self, input: &str) -> Outcome {
        let outcome = self.session.execute(input, &mut self.console);
        self.note(outcome)
    }

    /// Whether a run that asks nothing should end here.
    fn is_over(&self, outcome: Outcome) -> bool {
        outcome.quit || self.console.is_closed() || self.interrupt.load(Ordering::Relaxed)
    }

    /// The exit status of a run in `mode`.
    fn status(&self, mode: &Mode) -> ExitCode {
        if let Mode::Prompt = mode {
            return self.console.status();
        }
        if self.interrupt.load(Ordering::Relaxed) {
            ExitCode::from(INTERRUPTED)
        } else if self.failed {
            ExitCode::FAILURE
        } else {
            self.console.status()
        }
    }
}

fn interact(runner: &mut Runner) -> rustyline::Result<()> {
    runner
        .console
        .line("levy: optimal λ-reduction. `:help` lists the commands.");
    if runner.console.is_closed() {
        return Ok(());
    }
    let mut editor = DefaultEditor::new()?;
    loop {
        match editor.readline("λ> ") {
            Ok(line) => {
                if !line.trim().is_empty() {
                    editor.add_history_entry(line.as_str())?;
                }
                // Ctrl-C stops the evaluation it is pressed during, no other.
                runner.interrupt.store(false, Ordering::Relaxed);
                if runner.feed(&line).quit || runner.console.is_closed() {
                    break Ok(());
                }
            }
            Err(ReadlineError::Interrupted) => {}
            Err(ReadlineError::Eof) => break Ok(()),
            Err(error) => break Err(error),
        }
    }
}

/// Runs the lines of standard input, one statement or command each, until
/// it ends, a line asks to quit, or Ctrl-C. The lines come through the
/// channel that `send` and `input` are the ends of.
fn read_piped(
    runner: &mut Runner,
    send: SyncSender<PipedInput>,
    input: &Receiver<PipedInput>,
) -> io::Result<()> {
    std::thread::spawn(move || {
        for line in io::stdin().lock().lines() {
            if send.send(PipedInput::Line(line)).is_err() {
                return;
            }
        }
        let _ = send.send(PipedInput::End);
    });
    while let Ok(PipedInput::Line(line)) = input.recv() {
        if runner.interrupt.load(Ordering::Relaxed) {
            break;
        }
        let outcome = runner.feed(&line?);
        if runner.is_over(outcome) {
            break;
        }
    }
    Ok(())
}

fn run(options: &Options) -> ExitCode {
    let mode = Mode::of(options);
    let wake_stdin = match &mode {
        Mode::Piped(send, _) => Some(send.clone()),
        Mode::Prompt | Mode::Eval => None,
    };
    let mut runner = Runner::new(wake_stdin);
    let asks = matches!(mode, Mode::Prompt);
    for file in &options.files {
        if asks {
            // Ctrl-C stops the file it is pressed during, as it stops a
            // `:load` at the prompt, and the files after it still load.
            runner.interrupt.store(false, Ordering::Relaxed);
        }
        let outcome = runner.load(file);
        if runner.console.is_closed() || (!asks && runner.is_over(outcome)) {
            return runner.status(&mode);
        }
    }
    match &mode {
        Mode::Prompt => {
            if let Err(error) = interact(&mut runner) {
                eprintln!("levy: {error}");
                return ExitCode::FAILURE;
            }
        }
        Mode::Eval => {
            for statement in &options.eval {
                let outcome = runner.feed(statement);
                if runner.is_over(outcome) {
                    break;
                }
            }
        }
        Mode::Piped(send, input) => {
            if let Err(error) = read_piped(&mut runner, send.clone(), input) {
                eprintln!("levy: cannot read standard input: {error}");
                return ExitCode::FAILURE;
            }
        }
    }
    runner.status(&mode)
}

fn main() -> ExitCode {
    let options = match options(std::env::args().skip(1)) {
        Ok(options) => options,
        Err(message) => {
            eprintln!("levy: {message}\n\n{USAGE}");
            return ExitCode::FAILURE;
        }
    };
    if options.help {
        let mut console = Console::default();
        console.line(USAGE);
        return console.status();
    }
    run(&options)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(arguments: &[&str]) -> Result<Options, String> {
        options(arguments.iter().map(|argument| (*argument).to_owned()))
    }

    #[test]
    fn reads_files_and_terms() {
        let options = parse(&["a.lam", "-e", "2 2", "b.lam"]).unwrap();
        assert_eq!(options.files, ["a.lam", "b.lam"]);
        assert_eq!(options.eval, ["2 2"]);
        assert!(!options.help);
    }

    #[test]
    fn rejects_bad_options() {
        assert_eq!(
            parse(&["--eval"]),
            Err("`--eval` needs a statement".to_owned())
        );
        assert!(parse(&["--frobnicate"]).is_err());
        assert!(parse(&["--help"]).unwrap().help);
    }
}
