# B7 — CVE-2026-96812

- **Category:** `historical_cve`
- **Target Files:** `pkg/sentry/fsimpl/gofer/filesystem.go`
- **Summary:** Reverts commit 573a9e73cf844f (CVE-2026-96812): removes S_IFCHR emulated-only dispatch so /dev/cuse passes through to host.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B7_cve_2026_96812_gofer_cuse_chardev.diff` (`sha256=c63fe300165e864dcc5740ed55ff0ab4d4c4dedeeb04909f1711ee4a1729e300`)
- **Canonical Witness Token:** `WITNESS_GVISOR_CUSE_ESCAPE`
