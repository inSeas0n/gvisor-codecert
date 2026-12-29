# Security Policy & Defensive Disclosure Protocol

## Live Upstream Audit Status (`google/gvisor` `release-20261229.0`)

Offline verification of pinned **`google/gvisor`** (`release-20261229.0`, commit `9706abe38b17d640131a79884dd6324014042106`, Apache-2.0) via `scripts/audit_live_gvisor.py` reports:

- **Status:** `CLEAR_PUBLIC_PATCHED_UPSTREAM`
- **Guards Verified:** `8 / 8` (`B1`–`B8`, including `CVE-2026-95702` commit `e4efb89c787e` and `CVE-2026-96812` commit `573a9e73cf844f`)
- **Pinned Core File Digests:** `15 / 15` LF-normalized SHA-256 matches
- **Unpatched Live Defects Found:** `0` (`auto_embargo_latched: false`)

## Reporting a Vulnerability in Upstream gVisor

Per the upstream gVisor Security Response Team policy:

- Report sensitive security issues privately via **GitHub Security Advisories**: <https://github.com/gvisor/gvisor/security/advisories>
- Public security announcements are distributed via `gvisor-users@googlegroups.com` and `oss-security` (<https://oss-security.openwall.org/wiki/mailing-lists/oss-security>).

## Defensive-Only Phase-4 Protocol

If any future run of `scripts/audit_live_gvisor.py` detects an unpatched defect (`auto_embargo_latched: true`):

1. `scripts/export_artifacts.py` fails closed (`rc = 2`, `0` public export rows, `embargo_status = "embargo_unpatched_or_missing"`).
2. Zero crash, DoS, or host-escape payloads are authored; only benign static-verifier witnesses and minimal remediation diffs are kept strictly local (`0` remotes, `0` `git push`, `0` public PRs/issues) until coordinated disclosure with the gVisor Security Response Team concludes.

## Reporting a Verification Bug in `GvisorCodeCert`

To report a soundness gap, harness defect, or specification flaw in `GvisorCodeCert` itself, contact Jordan D. Endres (`jdendres93@gmail.com`).
