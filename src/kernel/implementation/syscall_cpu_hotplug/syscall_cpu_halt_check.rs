// `syscall_cpu_halt_check` was merged into `syscall_cpu_offline_check_locked`; this file keeps the module path `syscall_cpu_halt_check::*` resolving.
pub use super::syscall_cpu_offline_check_locked::{HaltCheckResult, cpu_halt_check};
