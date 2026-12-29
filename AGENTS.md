# AGENTS.md — GvisorCodeCert

Repo: `gvisor-codecert` (`v1.0.0`, Pure-Init Lean `4.37.0` + Go `1.27.4` `-race` verification of `google/gvisor` `release-20261229.0`, commit `9706abe38b17d640131a79884dd6324014042106`, consuming `ConstellationCore v2.10.0` across 5 pillars).

## Invariants

- **Read-Only Upstream:** Never edit `third_party/gvisor/`. Compile unmodified upstream `pkg/bpf` & `pkg/seccomp` via disposable `-overlay` JSON and apply `patches/B1..B8*.diff` strictly inside disposable `TemporaryDirectory()` sandboxes.
- **Zero-Choice Lean:** Build under `lean/` (`-DwarningAsError=true -Dwarn.sorry=true`); keep `0` Mathlib/`sorryAx`/`native_decide`/`grind`/`Classical.choice`/`Quot.sound` across all `70` public project theorems (`49 [] + 21 [propext]`, `46` Palomar pins). Never edit `lean/Vendor/ConstellationCoreSingle.lean` (`v2.10.0`). Keep `Proofs/*.lean` strictly theorem-only (Kernel #6 `0` smuggled defs).
- **Dual-TCB & Safe Host:** Keep Tier-1 (`SecuritySpec.lean`) `<= 5.0%` of project-owned LOC (`81 / 5,882 = 1.3771%`, excluding `Vendor/`). Keep `0` Go `"unsafe"`, `"C"`, or `//go:linkname` and `0` Python `eval`/`exec`/`ctypes`/`_ctypes`.
- **Embargo Wall:** If `scripts/audit_live_gvisor.py` latches `auto_embargo_latched: true`, emit `0` HF rows, keep `0` remotes, and follow `SECURITY.md`.

## Verification Commands (Run from Repository Root)

```bash
(cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean --stdout | diff -u ../artifacts/golden_vectors.json -)
GOWORK=off GOPROXY=off go test -race -v -count=1 ./go/...
python3 -m scripts.run_cve_reintro . --spec artifacts/cve_reintro_spec.json --pretty
python3 -m scripts.trust_audit self-test --pretty
python3 -m scripts.trust_audit boundary . --pretty
python3 -m scripts.audit_live_gvisor . --pretty
python3 scripts/verify_wave92c_z3_laws.py --verify-determinism
uv run --no-project --with pytest --with pyyaml --with z3-solver pytest tests/ -v -p no:cacheprovider
sha256sum -c SHA256SUMS.txt
```
