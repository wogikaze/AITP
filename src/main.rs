use std::{
    ffi::OsString,
    fs::File,
    io::{self, BufReader},
    path::Path,
    process::ExitCode,
};

#[cfg(feature = "profile")]
#[global_allocator]
static ALLOC: aitp::profiler::CountingAllocator = aitp::profiler::CountingAllocator;

fn run(path: Option<OsString>) -> Result<usize, Box<dyn std::error::Error>> {
    match path {
        Some(path) if path != "-" => {
            let file = File::open(path)?;
            if let Ok(metadata) = file.metadata() {
                aitp::scheduler::set_size_hint(metadata.len());
            }
            Ok(aitp::scheduler::check(BufReader::with_capacity(64 * 1024, file))?)
        }
        _ => Ok(aitp::scheduler::check(io::stdin().lock())?),
    }
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let path = args.next();
    if args.next().is_some() {
        eprintln!("usage: aitp [FILE|-]");
        return ExitCode::FAILURE;
    }
    // Diagnostics (`AITP_DIAG`) go to stderr and their own log, never stdout.
    let monitor = aitp::diag::start(
        path.as_ref()
            .filter(|path| *path != "-")
            .map(Path::new),
    );
    let worker = std::thread::Builder::new()
        .stack_size(1024 * 1024 * 1024)
        .spawn(move || run(path).map_err(|err| err.to_string()));
    let result = match worker {
        Ok(worker) => match worker.join() {
            Ok(result) => result,
            Err(_) => {
                aitp::diag::finish(monitor, Some("checker thread panicked"));
                return ExitCode::from(3);
            }
        },
        Err(err) => {
            eprintln!("{err}");
            aitp::diag::finish(monitor, Some(&err.to_string()));
            return ExitCode::from(3);
        }
    };
    aitp::diag::finish(monitor, result.as_ref().err().map(String::as_str));
    match result {
        Ok(count) => {
            println!("checked {count} declaration(s)");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("{err}");
            if err.contains(": unsupported:")
                || err.ends_with("kernel resource limit exceeded")
                || err.ends_with("kernel recursion limit exceeded")
            {
                return ExitCode::from(2);
            }
            ExitCode::FAILURE
        }
    }
}
