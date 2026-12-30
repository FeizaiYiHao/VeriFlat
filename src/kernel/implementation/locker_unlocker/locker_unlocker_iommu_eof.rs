// `locker_unlocker_iommu_eof` was merged into `locker_unlocker_iommu_table`; this file keeps the module path `locker_unlocker_iommu_eof::*` resolving.
#[cfg(verus_keep_ghost)]
pub(super) use super::locker_unlocker_iommu_table::{wlock_iommu_table_eof, wunlock_iommu_table_eof, iommu_root_table_lock_op_eof};
