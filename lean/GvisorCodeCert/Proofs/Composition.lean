/-
  GvisorCodeCert.Proofs.Composition — End-to-End Universal Composition (Theorems ONLY)
  Kernel #6 clean: imports ONLY Vendor, Spec.*, and Proofs.* (0 BugInjection imports, 0 defs).
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.BpfModel
import GvisorCodeCert.Spec.SeccompModel
import GvisorCodeCert.Spec.SystrapVfsModel
import GvisorCodeCert.Proofs.BpfSafety
import GvisorCodeCert.Proofs.SeccompOpt
import GvisorCodeCert.Proofs.ArchLattice
import GvisorCodeCert.Proofs.SystrapVfs

namespace GvisorCodeCert.Proofs

open GvisorCodeCert.Spec
open ConstellationCore.Protocol
open ConstellationCore.OSKernel

/--
  Master Composition Theorem for gVisor `release-20261229.0` (`9706abe38b`):
  Universally conjoins all 6 Tier-1 security invariants (cBPF bounded termination,
  optimizer semantic preservation, exact 64-bit split-word `<`/`<=`/`>`/`>=`/`==` equivalence,
  fail-closed `AUDIT_ARCH`, deny-before-allow priority, and VFS/Gofer confinement), plus
  CVE-2026-95702 VFS mount refcounting reachability, CVE-2026-96812 Gofer `S_IFCHR`/`S_IFBLK`
  isolation, and `ConstellationCore.OSKernel` capability attenuation.
-/
theorem master_gvisor_sandbox_boundary_safe
    (prog : List BpfInsn) (expectedArch denyNr : Nat)
    (allowRules : List SeccompRuleEntry) (m1 m2 : RightsMask)
    (s : VfsMountState) (hReach : Reachable gvVfsMountSys s)
    (registered : Bool) (pol : GoferCharDevPolicy) :
    CbpfTerminatesSafe gvEvalBpf gvWellFormedBpf prog ∧
    OptimizerPreservesAction gvEvalBpf gvOptSameTargetProg gvWellFormedBpf ∧
    Split64RelExact gvSplitLt64 (fun x y => x < y) ∧
    Split64RelExact gvSplitLe64 (fun x y => x ≤ y) ∧
    Split64RelExact gvSplitGt64 (fun x y => y < x) ∧
    Split64RelExact gvSplitGe64 (fun x y => y ≤ x) ∧
    Split64RelExact gvSplitEq64 (fun x y => x = y) ∧
    ArchFailClosedSpec expectedArch
      (gvEvalSeccompPolicy (gvDenyBeforeAllowPolicy expectedArch denyNr allowRules)) ∧
    ActionPrioritySafe
      (gvEvalSeccompPolicy (gvDenyBeforeAllowPolicy expectedArch denyNr allowRules))
      denyNr expectedArch ∧
    VfsHandleConfinedSpec gvAllowVfsHandle ∧
    gvVfsMountInv s ∧
    gvGoferOpenDispatch .charDev .emulatedOnly registered ≠ .hostPassthrough ∧
    gvGoferOpenDispatch .blockDev pol registered = .rejectEnxio ∧
    rightsSubset (gvAttenuateSyscallMask m1 m2) m1 :=
  ⟨cbpf_well_formed_terminates prog,
   cbpf_opt_same_target_sound,
   splitLt64_exact,
   splitLe64_exact,
   splitGt64_exact,
   splitGe64_exact,
   splitEq64_exact,
   seccomp_deny_before_allow_arch_fail_closed expectedArch denyNr allowRules,
   seccomp_deny_before_allow_priority expectedArch denyNr allowRules,
   vfs_handle_gate_confined,
   vfs_mount_all_reachable_no_double_free s hReach,
   gofer_chardev_emulatedOnly_no_host_passthrough registered,
   gofer_blockdev_always_reject_enxio pol registered,
   (seccomp_mask_attenuation_sound m1 m2).1⟩

end GvisorCodeCert.Proofs
