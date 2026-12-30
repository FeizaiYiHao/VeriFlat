// `syscall_ipc_queue_eof` was merged into `syscall_ipc_queue`; this file keeps the module path `syscall_ipc_queue_eof::*` resolving.
#[cfg(verus_keep_ghost)]
pub(super) use super::syscall_ipc_queue::{ipc_block_thread_on_endpoint_eof, ipc_enqueue_endpoint_waiter_eof, ipc_schedule_endpoint_waiter_eof, ipc_move_endpoint_waiter_to_transit_eof, ipc_schedule_transit_peer_eof, ipc_dequeue_endpoint_waiter_eof};
