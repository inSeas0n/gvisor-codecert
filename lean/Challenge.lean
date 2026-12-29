/-
  Challenge.lean — Palomar Multi-Kernel Challenge Harness (46 Axiom-Pinned Headlines)
  Re-checks headline proof statements and verifies exact axiom ceilings (<= {propext}).
-/
import GvisorCodeCert

open GvisorCodeCert.Spec
open GvisorCodeCert.Proofs
open ConstellationCore.Protocol
open ConstellationCore.OSKernel

-- Statement-level re-verification examples (6 Tier-1 pillars + CVE-2026-95702/96812 + master crown)
example (prog : List BpfInsn) : CbpfTerminatesSafe gvEvalBpf gvWellFormedBpf prog :=
  cbpf_well_formed_terminates prog

example : OptimizerPreservesAction gvEvalBpf gvOptSameTargetProg gvWellFormedBpf :=
  cbpf_opt_same_target_sound

example : Split64RelExact gvSplitLt64 (fun x y => x < y) :=
  splitLt64_exact

example (pol : SeccompPolicy) (h : pol.badArchAction = .killProcess) :
    ArchFailClosedSpec pol.expectedArch (gvEvalSeccompPolicy pol) :=
  seccomp_arch_fail_closed pol h

example (expectedArch denyNr : Nat) (allowRules : List SeccompRuleEntry) :
    ActionPrioritySafe (gvEvalSeccompPolicy (gvDenyBeforeAllowPolicy expectedArch denyNr allowRules))
      denyNr expectedArch :=
  seccomp_deny_before_allow_priority expectedArch denyNr allowRules

example : VfsHandleConfinedSpec gvAllowVfsHandle :=
  vfs_handle_gate_confined

example (s : VfsMountState) (h : Reachable gvVfsMountSys s) : gvVfsMountInv s :=
  vfs_mount_all_reachable_no_double_free s h

example (registered : Bool) :
    gvGoferOpenDispatch .charDev .emulatedOnly registered ≠ .hostPassthrough :=
  gofer_chardev_emulatedOnly_no_host_passthrough registered

/--
info: 'GvisorCodeCert.Proofs.actionMin_rank_eq' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_rank_eq

/--
info: 'GvisorCodeCert.Proofs.actionMin_idem' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_idem

/--
info: 'GvisorCodeCert.Proofs.actionMin_rank_comm' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_rank_comm

/--
info: 'GvisorCodeCert.Proofs.actionMin_rank_le_left' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_rank_le_left

/--
info: 'GvisorCodeCert.Proofs.actionMin_rank_le_right' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_rank_le_right

/--
info: 'GvisorCodeCert.Proofs.actionMin_rank_assoc' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_rank_assoc

/--
info: 'GvisorCodeCert.Proofs.actionMin_killProcess_left' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_killProcess_left

/--
info: 'GvisorCodeCert.Proofs.actionMin_killProcess_right_rank' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.actionMin_killProcess_right_rank

/--
info: 'GvisorCodeCert.Proofs.seccomp_arch_fail_closed' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.seccomp_arch_fail_closed

/--
info: 'GvisorCodeCert.Proofs.seccomp_deny_before_allow_priority' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.seccomp_deny_before_allow_priority

/--
info: 'GvisorCodeCert.Proofs.seccomp_deny_before_allow_arch_fail_closed' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.seccomp_deny_before_allow_arch_fail_closed

/--
info: 'GvisorCodeCert.Proofs.seccomp_mask_attenuation_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.seccomp_mask_attenuation_sound

/--
info: 'GvisorCodeCert.Proofs.bpf_all_scratch_in_bounds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.bpf_all_scratch_in_bounds

/--
info: 'GvisorCodeCert.Proofs.bpf_valid_insn_scratch_bounds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.bpf_valid_insn_scratch_bounds

/--
info: 'GvisorCodeCert.Proofs.bpf_valid_ldAbs_in_bounds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.bpf_valid_ldAbs_in_bounds

/--
info: 'GvisorCodeCert.Proofs.bpf_valid_step_strict_forward' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.bpf_valid_step_strict_forward

/--
info: 'GvisorCodeCert.Proofs.bpf_label_jump_forward_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.bpf_label_jump_forward_sound

/--
info: 'GvisorCodeCert.Proofs.cbpf_well_formed_terminates' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.cbpf_well_formed_terminates

/--
info: 'GvisorCodeCert.Proofs.cbpf_opt_same_target_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.cbpf_opt_same_target_sound

/--
info: 'GvisorCodeCert.Proofs.master_gvisor_sandbox_boundary_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.master_gvisor_sandbox_boundary_safe

/--
info: 'GvisorCodeCert.Proofs.splitLt64_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.splitLt64_exact

/--
info: 'GvisorCodeCert.Proofs.splitLe64_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.splitLe64_exact

/--
info: 'GvisorCodeCert.Proofs.splitGt64_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.splitGt64_exact

/--
info: 'GvisorCodeCert.Proofs.splitGe64_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.splitGe64_exact

/--
info: 'GvisorCodeCert.Proofs.splitEq64_exact' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.splitEq64_exact

/--
info: 'GvisorCodeCert.Proofs.arch_then_nr_blocks_deny_syscall' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.arch_then_nr_blocks_deny_syscall

/--
info: 'GvisorCodeCert.Proofs.arch_then_nr_fails_closed' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.arch_then_nr_fails_closed

/--
info: 'GvisorCodeCert.Proofs.vfs_handle_gate_confined' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.vfs_handle_gate_confined

/--
info: 'GvisorCodeCert.Proofs.vfs_mount_inv_preserved' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.vfs_mount_inv_preserved

/--
info: 'GvisorCodeCert.Proofs.vfs_mount_all_reachable_no_double_free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.vfs_mount_all_reachable_no_double_free

/--
info: 'GvisorCodeCert.Proofs.vfs_mount_epoch_mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.vfs_mount_epoch_mono

/--
info: 'GvisorCodeCert.Proofs.gofer_chardev_emulatedOnly_no_host_passthrough' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.gofer_chardev_emulatedOnly_no_host_passthrough

/--
info: 'GvisorCodeCert.Proofs.gofer_unregistered_cuse_returns_enxio' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.gofer_unregistered_cuse_returns_enxio

/--
info: 'GvisorCodeCert.Proofs.gofer_blockdev_always_reject_enxio' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.Proofs.gofer_blockdev_always_reject_enxio

/--
info: 'GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_violates_epoch_clause' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_violates_epoch_clause

/--
info: 'GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_violates_gate_clause' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_violates_gate_clause

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_violates_forward_label_clause' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_violates_forward_label_clause

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_violates_store_clause' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_violates_store_clause

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_violates_spec
