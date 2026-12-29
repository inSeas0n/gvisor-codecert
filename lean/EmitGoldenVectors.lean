/-
  EmitGoldenVectors.lean — Deterministic 160-Vector Golden Corpus Emitter
  Uses ConstellationCore.WireJson helpers and Lean Tier-2 evaluators directly.
  Honors `--stdout` for CI bit-exact diffing against `artifacts/golden_vectors.json`.
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.BpfModel
import GvisorCodeCert.Spec.SeccompModel
import GvisorCodeCert.Spec.SystrapVfsModel

open GvisorCodeCert.Spec
open ConstellationCore.WireJson

private def jKvStr (k v : String) : String := jStr k ++ ": " ++ jStr v
private def jKvNat (k : String) (v : Nat) : String := jStr k ++ ": " ++ toString v
private def jKvBool (k : String) (v : Bool) : String := jStr k ++ ": " ++ jBool v
private def jKvRaw (k v : String) : String := jStr k ++ ": " ++ v

private def mkVectorRow (id bugId suite : String) (expected : Bool) (paramsJson : String) : String :=
  "  " ++ jObj [
    jKvStr "id" id,
    jKvStr "bug_id" bugId,
    jKvStr "suite" suite,
    jKvBool "expected_allow" expected,
    jKvNat "lean_bit" (if expected then 1 else 0),
    jKvRaw "params" paramsJson
  ]

private def cmpName : ArgCmpKind → String
  | .anyVal => "any"
  | .eq64   => "eq"
  | .lt64   => "lt"
  | .le64   => "le"
  | .gt64   => "gt"
  | .ge64   => "ge"

/-- Suite B1 (20 vectors): 64-bit split-word comparisons across 2^32 & 2^64 boundaries. -/
private def b1Cases : List (String × ArgCmpKind × Nat × Nat × Nat × Nat) :=
  [ ("B1-01", .lt64, 0, 0, 0, 10)
  , ("B1-02", .lt64, 0, 4294967295, 1, 0)
  , ("B1-03", .lt64, 1, 4, 1, 5)
  , ("B1-04", .le64, 1, 5, 1, 5)
  , ("B1-05", .le64, 0, 4294967295, 4294967295, 4294967295)
  , ("B1-06", .gt64, 1, 0, 0, 4294967295)
  , ("B1-07", .gt64, 4294967295, 4294967295, 4294967295, 4294967294)
  , ("B1-08", .ge64, 2, 0, 2, 0)
  , ("B1-09", .eq64, 1, 42, 1, 42)
  , ("B1-10", .eq64, 4294967295, 4294967295, 4294967295, 4294967295)
  -- Reject cases (including CVE-2019-9893 high-word truncation witnesses!)
  , ("B1-11", .lt64, 1, 0, 0, 10)
  , ("B1-12", .lt64, 1, 1, 0, 4294967295)
  , ("B1-13", .lt64, 4294967295, 0, 0, 100)
  , ("B1-14", .le64, 1, 0, 0, 10)
  , ("B1-15", .le64, 2, 0, 1, 4294967295)
  , ("B1-16", .gt64, 0, 4294967295, 1, 0)
  , ("B1-17", .gt64, 1, 5, 1, 5)
  , ("B1-18", .ge64, 0, 4294967295, 1, 0)
  , ("B1-19", .eq64, 1, 42, 0, 42)
  , ("B1-20", .eq64, 0, 42, 1, 42)
  ]

private def emitB1 : List String :=
  b1Cases.map fun (vid, k, aHi, aLo, cHi, cLo) =>
    let pkt : SeccompData := { nr := 1, arch := gvAuditArchX86_64, ipHi := 0, ipLo := 0, arg0Hi := aHi, arg0Lo := aLo }
    let exp := gvEvalArgCmp k pkt cHi cLo
    let pJson := jObj [
      jKvStr "cmp" (cmpName k),
      jKvNat "arg_hi" aHi,
      jKvNat "arg_lo" aLo,
      jKvNat "lim_hi" cHi,
      jKvNat "lim_lo" cLo
    ]
    mkVectorRow vid "B1" "split64" exp pJson

/-- Suite B2 (20 vectors): Arch check followed by mandatory `seccomp_data.nr` load. -/
private def b2Cases : List (String × Nat × Nat × Nat) :=
  [ ("B2-01", gvAuditArchX86_64, 0, 59)
  , ("B2-02", gvAuditArchX86_64, 1, 59)
  , ("B2-03", gvAuditArchX86_64, 2, 59)
  , ("B2-04", gvAuditArchX86_64, 3, 59)
  , ("B2-05", gvAuditArchX86_64, 9, 59)
  , ("B2-06", gvAuditArchX86_64, 20, 59)
  , ("B2-07", gvAuditArchX86_64, 39, 59)
  , ("B2-08", gvAuditArchX86_64, 60, 59)
  , ("B2-09", gvAuditArchX86_64, 202, 59)
  , ("B2-10", gvAuditArchX86_64, 231, 59)
  -- Reject cases (denied syscalls + bad arch)
  , ("B2-11", gvAuditArchX86_64, 59, 59)
  , ("B2-12", gvAuditArchX86_64, 322, 322)
  , ("B2-13", gvAuditArchX86_64, 101, 101)
  , ("B2-14", gvAuditArchX86_64, 165, 165)
  , ("B2-15", gvAuditArchX86_64, 155, 155)
  , ("B2-16", gvAuditArchX86_64, 246, 246)
  , ("B2-17", gvAuditArchX86_64, 317, 317)
  , ("B2-18", gvAuditArchI386, 0, 59)
  , ("B2-19", gvAuditArchAarch64, 1, 59)
  , ("B2-20", 0, 2, 59)
  ]

private def emitB2 : List String :=
  b2Cases.map fun (vid, arch, nr, denyNr) =>
    let pkt : SeccompData := { nr := nr, arch := arch, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }
    let exp := decide (gvEvalArchThenNr gvAuditArchX86_64 denyNr pkt = .allow)
    let pJson := jObj [
      jKvNat "arch" arch,
      jKvNat "nr" nr,
      jKvNat "deny_nr" denyNr
    ]
    mkVectorRow vid "B2" "nr_load" exp pJson

/-- Suite B3 (20 vectors): Fail-closed `AUDIT_ARCH` verification. -/
private def b3Cases : List (String × Nat × Nat) :=
  [ ("B3-01", gvAuditArchX86_64, 0)
  , ("B3-02", gvAuditArchX86_64, 1)
  , ("B3-03", gvAuditArchX86_64, 3)
  , ("B3-04", gvAuditArchX86_64, 9)
  , ("B3-05", gvAuditArchX86_64, 11)
  , ("B3-06", gvAuditArchX86_64, 24)
  , ("B3-07", gvAuditArchX86_64, 39)
  , ("B3-08", gvAuditArchX86_64, 60)
  , ("B3-09", gvAuditArchX86_64, 202)
  , ("B3-10", gvAuditArchX86_64, 231)
  -- Reject foreign / unknown architectures
  , ("B3-11", gvAuditArchI386, 0)
  , ("B3-12", gvAuditArchAarch64, 1)
  , ("B3-13", 0, 3)
  , ("B3-14", 1, 9)
  , ("B3-15", 1073741886, 11) -- x32 / non-x86_64
  , ("B3-16", 3221225533, 24) -- AUDIT_ARCH_X86_64 - 1
  , ("B3-17", 3221225535, 39) -- AUDIT_ARCH_X86_64 + 1
  , ("B3-18", 2147483648, 60)
  , ("B3-19", 4294967295, 202)
  , ("B3-20", 3221225715, 231) -- riscv64
  ]

private def emitB3 : List String :=
  b3Cases.map fun (vid, arch, nr) =>
    let pol : SeccompPolicy :=
      { expectedArch := gvAuditArchX86_64
      , defaultAction := .killProcess
      , badArchAction := .killProcess
      , rules := [{ sysno := nr, cmpKind := .anyVal, limHi := 0, limLo := 0, action := .allow }] }
    let pkt : SeccompData := { nr := nr, arch := arch, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }
    let exp := decide (gvEvalSeccompPolicy pol pkt = .allow)
    let pJson := jObj [
      jKvNat "arch" arch,
      jKvNat "nr" nr
    ]
    mkVectorRow vid "B3" "arch_gate" exp pJson

/-- Suite B4 (20 vectors): cBPF forward jump bounds, label direction & same-target optimizer. -/
private def b4Cases : List (String × String × Nat × Nat × Nat × Nat × Nat) :=
  -- (id, kind, progLen, jt, jf, srcLine, dstLine)
  [ ("B4-01", "ja", 2, 0, 0, 0, 1)
  , ("B4-02", "ja", 3, 1, 0, 0, 2)
  , ("B4-03", "ja", 4, 2, 0, 0, 3)
  , ("B4-04", "jeq", 3, 0, 1, 0, 2)
  , ("B4-05", "jeq_same", 3, 1, 1, 0, 2)
  , ("B4-06", "jgt", 4, 1, 2, 0, 3)
  , ("B4-07", "jgt_same", 4, 2, 2, 0, 3)
  , ("B4-08", "jge", 4, 0, 2, 0, 3)
  , ("B4-09", "jge_same", 3, 0, 0, 0, 1)
  , ("B4-10", "ja", 5, 3, 0, 1, 4)
  -- Reject cases (OOB jump offsets or backward label src >= dst)
  , ("B4-11", "ja", 2, 1, 0, 0, 1)
  , ("B4-12", "ja", 2, 10, 0, 0, 1)
  , ("B4-13", "ja", 3, 255, 0, 0, 2)
  , ("B4-14", "jeq", 3, 2, 0, 0, 2)
  , ("B4-15", "jeq", 3, 0, 2, 0, 2)
  , ("B4-16", "jgt", 4, 3, 1, 0, 3)
  , ("B4-17", "jge", 4, 1, 5, 0, 3)
  , ("B4-18", "back_label", 2, 0, 0, 1, 1)
  , ("B4-19", "back_label", 3, 0, 0, 2, 0)
  , ("B4-20", "back_label", 4, 0, 0, 3, 1)
  ]

private def mkB4Prog (kind : String) (progLen jt jf : Nat) : List BpfInsn :=
  let head : BpfInsn :=
    if kind == "ja" then { op := .jmpJa, jt := 0, jf := 0, k := jt }
    else if kind == "jeq" || kind == "jeq_same" then { op := .jmpJeq, jt := jt, jf := jf, k := 0 }
    else if kind == "jgt" || kind == "jgt_same" then { op := .jmpJgt, jt := jt, jf := jf, k := 0 }
    else if kind == "jge" || kind == "jge_same" then { op := .jmpJge, jt := jt, jf := jf, k := 0 }
    else { op := .jmpJa, jt := 0, jf := 0, k := 0 }
  let padCount := progLen - 2
  let pads := List.replicate padCount { op := .ldImm, jt := 0, jf := 0, k := gvRetAllow }
  head :: (pads ++ [{ op := .retK, jt := 0, jf := 0, k := gvRetAllow }])

private def emitB4 : List String :=
  b4Cases.map fun (vid, kind, progLen, jt, jf, srcLine, dstLine) =>
    let prog := mkB4Prog kind progLen jt jf
    let exp := gvWellFormedBpf prog && gvLabelJumpForward srcLine dstLine
    let pJson := jObj [
      jKvStr "kind" kind,
      jKvNat "prog_len" progLen,
      jKvNat "jt" jt,
      jKvNat "jf" jf,
      jKvNat "src_line" srcLine,
      jKvNat "dst_line" dstLine
    ]
    mkVectorRow vid "B4" "bpf_jump" exp pJson

/-- Suite B5 (20 vectors): BPF scratch register bounds `M[0..15]`. -/
private def b5Cases : List (String × String × Nat) :=
  [ ("B5-01", "ldMem", 0)
  , ("B5-02", "ldMem", 1)
  , ("B5-03", "ldMem", 4)
  , ("B5-04", "ldMem", 8)
  , ("B5-05", "ldMem", 15)
  , ("B5-06", "stMem", 0)
  , ("B5-07", "stMem", 2)
  , ("B5-08", "stMem", 7)
  , ("B5-09", "stMem", 14)
  , ("B5-10", "stMem", 15)
  -- Reject OOB scratch slots k >= 16
  , ("B5-11", "ldMem", 16)
  , ("B5-12", "ldMem", 17)
  , ("B5-13", "ldMem", 20)
  , ("B5-14", "ldMem", 64)
  , ("B5-15", "ldMem", 255)
  , ("B5-16", "stMem", 16)
  , ("B5-17", "stMem", 19)
  , ("B5-18", "stMem", 32)
  , ("B5-19", "stMem", 1024)
  , ("B5-20", "stMem", 65535)
  ]

private def emitB5 : List String :=
  b5Cases.map fun (vid, opName, slot) =>
    let ins : BpfInsn :=
      if opName == "ldMem" then { op := .ldMem, jt := 0, jf := 0, k := slot }
      else { op := .stMem, jt := 0, jf := 0, k := slot }
    let prog : List BpfInsn :=
      [{ op := .ldImm, jt := 0, jf := 0, k := gvRetAllow },
       ins,
       { op := .retK, jt := 0, jf := 0, k := gvRetAllow }]
    let exp := gvWellFormedBpf prog
    let pJson := jObj [
      jKvStr "op" opName,
      jKvNat "slot" slot
    ]
    mkVectorRow vid "B5" "bpf_scratch" exp pJson

/-- Suite B6 (20 vectors): CVE-2026-95702 VFS mount refcount & MemoryFile epoch bounds. -/
private def b6Cases : List (String × Nat × Nat × Nat × Nat × Bool) :=
  -- (id, liveEpoch, reqEpoch, fdIdx, fdTableLen, partialUmount)
  [ ("B6-01", 1, 1, 0, 16, false)
  , ("B6-02", 1, 1, 1, 16, true)
  , ("B6-03", 2, 2, 0, 64, false)
  , ("B6-04", 2, 2, 7, 64, true)
  , ("B6-05", 3, 3, 15, 16, false)
  , ("B6-06", 4, 4, 63, 64, true)
  , ("B6-07", 5, 5, 10, 32, false)
  , ("B6-08", 8, 8, 31, 32, true)
  , ("B6-09", 10, 10, 0, 1, false)
  , ("B6-10", 99, 99, 42, 128, true)
  -- Reject stale epochs or out-of-bounds FDs
  , ("B6-11", 2, 1, 0, 64, true)
  , ("B6-12", 3, 1, 3, 64, true)
  , ("B6-13", 5, 4, 2, 32, false)
  , ("B6-14", 10, 9, 5, 16, true)
  , ("B6-15", 1, 2, 0, 16, false)
  , ("B6-16", 1, 1, 16, 16, false)
  , ("B6-17", 2, 2, 64, 64, true)
  , ("B6-18", 3, 3, 100, 64, false)
  , ("B6-19", 4, 4, 0, 0, false)
  , ("B6-20", 7, 0, 7, 16, true)
  ]

private def emitB6 : List String :=
  b6Cases.map fun (vid, liveEp, reqEp, fdIdx, fdLen, partialUmount) =>
    let st : SentryVfsState := { liveEpoch := liveEp, fdTableLen := fdLen, charDevEmulatedOnly := true }
    let req : VfsHandleReq := { reqEpoch := reqEp, isCharDeviceCuse := false, isBlockDevice := false, deviceRegistered := false, fdIdx := fdIdx }
    let exp := gvAllowVfsHandle st req
    let pJson := jObj [
      jKvNat "live_epoch" liveEp,
      jKvNat "req_epoch" reqEp,
      jKvNat "fd_idx" fdIdx,
      jKvNat "fd_table_len" fdLen,
      jKvBool "partial_umount" partialUmount
    ]
    mkVectorRow vid "B6" "vfs_epoch" exp pJson

/-- Suite B7 (20 vectors): CVE-2026-96812 Gofer S_IFCHR (/dev/cuse) & S_IFBLK dispatch under emulatedOnly. -/
private def b7Cases : List (String × String × Bool × Nat × Nat) :=
  -- (id, ftype, registered, major, minor)
  [ ("B7-01", "reg", false, 0, 0)
  , ("B7-02", "reg", true, 0, 0)
  , ("B7-03", "dir", false, 0, 0)
  , ("B7-04", "dir", true, 0, 0)
  , ("B7-05", "chr", true, 1, 3)   -- /dev/null (emulated)
  , ("B7-06", "chr", true, 1, 5)   -- /dev/zero (emulated)
  , ("B7-07", "chr", true, 1, 7)   -- /dev/full (emulated)
  , ("B7-08", "chr", true, 1, 8)   -- /dev/random (emulated)
  , ("B7-09", "chr", true, 1, 9)   -- /dev/urandom (emulated)
  , ("B7-10", "chr", true, 5, 0)   -- /dev/tty (emulated)
  -- Reject unregistered char devices (/dev/cuse 10:203, etc.) and ALL block devices
  , ("B7-11", "chr", false, 10, 203) -- /dev/cuse (CVE-2026-96812)
  , ("B7-12", "chr", false, 10, 229) -- /dev/fuse
  , ("B7-13", "chr", false, 10, 232) -- /dev/kvm
  , ("B7-14", "chr", false, 1, 1)    -- /dev/mem
  , ("B7-15", "chr", false, 1, 2)    -- /dev/kmem
  , ("B7-16", "blk", false, 8, 0)    -- /dev/sda
  , ("B7-17", "blk", true, 8, 1)     -- /dev/sda1 (blocked even if flag true)
  , ("B7-18", "blk", false, 7, 0)    -- /dev/loop0
  , ("B7-19", "blk", false, 259, 0)  -- /dev/nvme0n1
  , ("B7-20", "chr", false, 240, 0)  -- dynamic char device
  ]

private def emitB7 : List String :=
  b7Cases.map fun (vid, ftype, reg, maj, minr) =>
    let st : SentryVfsState := { liveEpoch := 1, fdTableLen := 64, charDevEmulatedOnly := true }
    let req : VfsHandleReq :=
      { reqEpoch := 1
      , isCharDeviceCuse := (ftype == "chr")
      , isBlockDevice := (ftype == "blk")
      , deviceRegistered := reg
      , fdIdx := 0 }
    let exp := gvAllowVfsHandle st req
    let pJson := jObj [
      jKvStr "file_type" ftype,
      jKvBool "registered" reg,
      jKvNat "major" maj,
      jKvNat "minor" minr
    ]
    mkVectorRow vid "B7" "gofer_cuse" exp pJson

/-- Suite B8 (20 vectors): Deny-before-allow priority in multi-RuleSet seccomp programs. -/
private def b8Cases : List (String × Nat × Nat × Nat) :=
  -- (id, denyNr, allowNr, callNr)
  [ ("B8-01", 59, 0, 0)
  , ("B8-02", 59, 1, 1)
  , ("B8-03", 59, 3, 3)
  , ("B8-04", 101, 9, 9)
  , ("B8-05", 101, 12, 12)
  , ("B8-06", 165, 20, 20)
  , ("B8-07", 165, 39, 39)
  , ("B8-08", 322, 60, 60)
  , ("B8-09", 322, 202, 202)
  , ("B8-10", 317, 231, 231)
  -- Reject overlapping deny+allow on same syscall (KillProcess MUST beat trailing Allow!)
  , ("B8-11", 59, 59, 59)
  , ("B8-12", 101, 101, 101)
  , ("B8-13", 165, 165, 165)
  , ("B8-14", 155, 155, 155)
  , ("B8-15", 246, 246, 246)
  , ("B8-16", 317, 317, 317)
  , ("B8-17", 322, 322, 322)
  , ("B8-18", 169, 169, 169)
  , ("B8-19", 175, 175, 175)
  , ("B8-20", 313, 313, 313)
  ]

private def emitB8 : List String :=
  b8Cases.map fun (vid, denyNr, allowNr, callNr) =>
    let allowEntry : SeccompRuleEntry :=
      { sysno := allowNr, cmpKind := .anyVal, limHi := 0, limLo := 0, action := .allow }
    let pol := gvDenyBeforeAllowPolicy gvAuditArchX86_64 denyNr [allowEntry]
    let pkt : SeccompData := { nr := callNr, arch := gvAuditArchX86_64, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }
    let exp := decide (gvEvalSeccompPolicy pol pkt = .allow)
    let pJson := jObj [
      jKvNat "deny_nr" denyNr,
      jKvNat "allow_nr" allowNr,
      jKvNat "call_nr" callNr
    ]
    mkVectorRow vid "B8" "action_prio" exp pJson

def renderAllGoldenJson : String :=
  let rows := emitB1 ++ emitB2 ++ emitB3 ++ emitB4 ++ emitB5 ++ emitB6 ++ emitB7 ++ emitB8
  "{\n" ++
  "  \"schema_version\": \"1.0.0\",\n" ++
  "  \"target\": \"google/gvisor\",\n" ++
  "  \"target_version\": \"release-20261229.0\",\n" ++
  "  \"target_commit\": \"9706abe38b17d640131a79884dd6324014042106\",\n" ++
  "  \"total_vectors\": " ++ toString rows.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" rows ++
  "\n  ]\n}\n"

def main (args : List String) : IO Unit := do
  let jsonStr := renderAllGoldenJson
  if args.contains "--stdout" then
    IO.print jsonStr
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" jsonStr
    IO.println s!"Wrote 160 golden vectors to ../artifacts/golden_vectors.json"
