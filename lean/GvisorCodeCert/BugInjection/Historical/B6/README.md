# B6 — CVE-2026-95702

- **Category:** `historical_cve`
- **Target Files:** `pkg/sentry/vfs/mount.go`, `pkg/sentry/vfs/dentry.go`
- **Summary:** Reverts commit e4efb89c787e (CVE-2026-95702): restores premature mountpoint dentry DecRef on partial umount.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B6_cve_2026_95702_vfs_mount_refcount.diff` (`sha256=a3d1bb05bd07bfadf1994367905db6e98148818ed6497944fa6deac4a124f3b6`)
- **Canonical Witness Token:** `WITNESS_GVISOR_STALE_EPOCH_UAF`
