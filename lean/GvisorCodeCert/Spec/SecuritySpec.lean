/-
  GvisorCodeCert.Spec.SecuritySpec — Tier-1 Human-Audited Security Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
  All definitions here form Stratum 1 of the Anti-Goodhart Dual-TCB (<= 5.0% owned LOC).
-/

namespace GvisorCodeCert.Spec

/-- Seccomp-BPF return action lattice ordered from most restrictive (0) to least restrictive (6). -/
inductive SeccompAction : Type where
  | killProcess
  | killThread
  | trap
  | errno (code : Nat)
  | trace
  | log
  | allow
  deriving DecidableEq

/-- Restrictiveness rank of a seccomp action (0 = KillProcess bottom, 6 = Allow top). -/
def actionRank : SeccompAction → Nat
  | .killProcess => 0
  | .killThread  => 1
  | .trap        => 2
  | .errno _     => 3
  | .trace       => 4
  | .log         => 5
  | .allow       => 6

/-- Action lattice meet: returns the more restrictive of two seccomp actions. -/
def actionMin (a b : SeccompAction) : SeccompAction :=
  if Nat.ble (actionRank a) (actionRank b) then a else b

/-- Classic BPF instruction opcode class modeled for seccomp filters. -/
inductive BpfOp : Type where
  | ldImm
  | ldAbs
  | ldMem
  | stMem
  | jmpJa
  | jmpJeq
  | jmpJgt
  | jmpJge
  | retK
  | retA
  deriving DecidableEq

/-- A single classic BPF instruction (opcode, jt, jf, k). -/
structure BpfInsn where
  op : BpfOp
  jt : Nat
  jf : Nat
  k  : Nat
  deriving DecidableEq

/-- Kernel `struct seccomp_data` split into 32-bit words matching cBPF loads. -/
structure SeccompData where
  nr     : Nat
  arch   : Nat
  ipHi   : Nat
  ipLo   : Nat
  arg0Hi : Nat
  arg0Lo : Nat
  deriving DecidableEq

/-- Sentry VFS & Gofer confinement state for handle/device admission checks. -/
structure SentryVfsState where
  liveEpoch           : Nat
  fdTableLen          : Nat
  charDevEmulatedOnly : Bool
  deriving DecidableEq

/-- Request to access a backing MemoryFile handle or Gofer special device node. -/
structure VfsHandleReq where
  reqEpoch         : Nat
  isCharDeviceCuse : Bool
  isBlockDevice    : Bool
  deviceRegistered : Bool
  fdIdx            : Nat
  deriving DecidableEq

/-- Tier-1 S1: Well-formed cBPF programs terminate deterministically within bounded fuel. -/
def CbpfTerminatesSafe
    (evalFn : List BpfInsn → SeccompData → Option SeccompAction)
    (wf : List BpfInsn → Bool) (prog : List BpfInsn) : Prop :=
  wf prog = true → ∀ pkt : SeccompData, ∃ res : SeccompAction, evalFn prog pkt = some res

/-- Tier-1 S2: BPF optimizer passes preserve exact return action on all valid programs and packets. -/
def OptimizerPreservesAction
    (evalFn : List BpfInsn → SeccompData → Option SeccompAction)
    (opt : List BpfInsn → List BpfInsn) (wf : List BpfInsn → Bool) : Prop :=
  ∀ prog pkt, wf prog = true → evalFn (opt prog) pkt = evalFn prog pkt

/-- Tier-1 S3: Split 32-bit `(hi, lo)` unsigned comparison matches exact 64-bit arithmetic relation. -/
def Split64RelExact (cmpFn : Nat → Nat → Nat → Nat → Bool) (rel : Nat → Nat → Prop) : Prop :=
  ∀ aHi aLo cHi cLo, aLo < 4294967296 → cLo < 4294967296 →
    (cmpFn aHi aLo cHi cLo = true ↔ rel (aHi * 4294967296 + aLo) (cHi * 4294967296 + cLo))

/-- Tier-1 S4: Unknown `AUDIT_ARCH` unconditionally fails closed to `KillProcess`. -/
def ArchFailClosedSpec (expectedArch : Nat) (evalPol : SeccompData → SeccompAction) : Prop :=
  ∀ pkt : SeccompData, pkt.arch ≠ expectedArch → evalPol pkt = SeccompAction.killProcess

/-- Tier-1 S5: Priority deny rule for `denyNr` on `expectedArch` is never overridden to Allow. -/
def ActionPrioritySafe (evalPol : SeccompData → SeccompAction) (denyNr expectedArch : Nat) : Prop :=
  ∀ pkt : SeccompData, pkt.arch = expectedArch → pkt.nr = denyNr →
    evalPol pkt = SeccompAction.killProcess

/-- Tier-1 S6: VFS/Gofer handle admission requires live epoch, non-block, non-CUSE passthrough, in-bounds FD. -/
def VfsHandleConfinedSpec (gate : SentryVfsState → VfsHandleReq → Bool) : Prop :=
  ∀ st req, st.charDevEmulatedOnly = true → gate st req = true →
    req.reqEpoch = st.liveEpoch ∧
    req.isBlockDevice = false ∧
    (req.isCharDeviceCuse = false ∨ req.deviceRegistered = true) ∧
    req.fdIdx < st.fdTableLen

end GvisorCodeCert.Spec
