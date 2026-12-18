//! Linux x86-64 CPU-time fallback for the instruction sampler. One append
//! per signal, no allocation, symbol lookup or shared sample buffer.
pub fn worker<T>(run: impl FnOnce() -> T) -> impl FnOnce() -> T {
    move || {
        register();
        run()
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linux {
    use std::io::Write;
    use std::os::fd::IntoRawFd;
    use std::sync::atomic::{AtomicI32, AtomicUsize, Ordering::Relaxed};

    #[cfg(feature = "attribution")]
    static USERS: AtomicUsize = AtomicUsize::new(0);
    static FD: AtomicI32 = AtomicI32::new(-1);
    static DROPPED: AtomicUsize = AtomicUsize::new(0);
    thread_local! {
        // Constant TLS without a destructor, initialized before walking frames.
        static TOP: AtomicUsize = const { AtomicUsize::new(0) };
    }

    pub fn register() {
        if FD.load(Relaxed) < 0 {
            return;
        }
        unsafe {
            let mut attr = std::mem::zeroed();
            if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) == 0 {
                let mut base = std::ptr::null_mut();
                let mut size = 0;
                if libc::pthread_attr_getstack(&attr, &mut base, &mut size) == 0 {
                    TOP.with(|top| top.store(base as usize + size, Relaxed));
                }
                libc::pthread_attr_destroy(&mut attr);
            }
        }
    }

    extern "C" fn tick(_: i32, _: *mut libc::siginfo_t, ctx: *mut libc::c_void) {
        let fd = FD.load(Relaxed);
        if fd < 0 {
            return;
        }
        // The stack pointer and mapped stack end bound every aligned read.
        // Unregistered threads (including the process main thread) yield a leaf.
        unsafe {
            let errno = libc::__errno_location();
            let saved = *errno;
            let regs = &(*ctx.cast::<libc::ucontext_t>()).uc_mcontext.gregs;
            let top = TOP.with(|t| t.load(Relaxed));
            let sp = regs[libc::REG_RSP as usize] as usize;
            let mut fp = regs[libc::REG_RBP as usize] as usize;
            let mut row = [0u64; 65];
            row[0] = libc::syscall(libc::SYS_gettid) as u64;
            row[1] = regs[libc::REG_RIP as usize] as u64;
            for slot in &mut row[2..] {
                if fp < sp || fp > top.saturating_sub(16) || fp & 7 != 0 || fp == 0 {
                    break;
                }
                *slot = *((fp + 8) as *const u64);
                let next = *(fp as *const usize);
                if next <= fp {
                    break;
                }
                fp = next;
            }
            let bytes = std::mem::size_of_val(&row);
            if libc::write(fd, row.as_ptr().cast(), bytes) != bytes as isize {
                DROPPED.fetch_add(1, Relaxed);
            }
            *errno = saved;
        }
    }

    unsafe extern "C" {
        fn setitimer(which: i32, new: *const libc::itimerval, old: *mut libc::itimerval) -> i32;
    }

    pub fn start() {
        let Some(path) = std::env::var_os("AITP_PROFILE") else { return };
        #[cfg(feature = "attribution")]
        if USERS.fetch_add(1, Relaxed) > 0 {
            register();
            return;
        }
        let mut out = std::fs::File::create(path).expect("create AITP_PROFILE");
        let exe = std::fs::read_link("/proc/self/exe").expect("read executable path");
        let maps = std::fs::read_to_string("/proc/self/maps").expect("read mappings");
        for line in maps.lines().filter(|s| s.ends_with(exe.to_string_lossy().as_ref())) {
            writeln!(out, "map {line}").unwrap();
        }
        writeln!(out, "sigprof-v2").unwrap();
        FD.store(out.into_raw_fd(), Relaxed);
        register();
        unsafe {
            let mut sa: libc::sigaction = std::mem::zeroed();
            sa.sa_sigaction = tick as *const () as usize;
            sa.sa_flags = libc::SA_SIGINFO | libc::SA_RESTART;
            assert_eq!(libc::sigaction(libc::SIGPROF, &sa, std::ptr::null_mut()), 0);
            let mut timer: libc::itimerval = std::mem::zeroed();
            timer.it_interval.tv_usec = 1000;
            timer.it_value.tv_usec = 1000;
            assert_eq!(setitimer(libc::ITIMER_PROF, &timer, std::ptr::null_mut()), 0);
        }
    }

    pub fn finish() {
        if FD.load(Relaxed) < 0 {
            return;
        }
        unsafe {
            #[cfg(feature = "attribution")]
            if USERS.fetch_sub(1, Relaxed) > 1 { return; }
            let off = std::mem::zeroed();
            setitimer(libc::ITIMER_PROF, &off, std::ptr::null_mut());
            libc::close(FD.swap(-1, Relaxed));
        }
        assert_eq!(DROPPED.swap(0, Relaxed), 0, "incomplete SIGPROF stream");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use linux::{finish, register, start};
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
mod unsupported {
    pub fn register() {}
    pub fn start() {}
    pub fn finish() {}
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub use unsupported::{finish, register, start};
