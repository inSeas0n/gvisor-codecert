/-
  VerifyAxioms.lean — Machine-Checked Axiom Pin for All 70 Public GvisorCodeCert Theorems
  Split: 49 zero-axiom [] + 21 [propext] (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/
import GvisorCodeCert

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
info: 'GvisorCodeCert.BugInjection.Historical.B6.b6_clean_rejects_stale_epoch' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B6.b6_clean_rejects_stale_epoch

/--
info: 'GvisorCodeCert.BugInjection.Historical.B6.b6_mutated_accepts_stale_epoch' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B6.b6_mutated_accepts_stale_epoch

/--
info: 'GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_reaches_double_free' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B6.b6_reverted_reaches_double_free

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
info: 'GvisorCodeCert.BugInjection.Historical.B7.b7_clean_rejects_cuse' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B7.b7_clean_rejects_cuse

/--
info: 'GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_passthrough_cuse' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B7.b7_reverted_passthrough_cuse

/--
info: 'GvisorCodeCert.BugInjection.Historical.B7.b7_clean_gate_rejects_cuse' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B7.b7_clean_gate_rejects_cuse

/--
info: 'GvisorCodeCert.BugInjection.Historical.B7.b7_mutated_gate_accepts_cuse' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Historical.B7.b7_mutated_gate_accepts_cuse

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B1.b1_clean_rejects_witness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B1.b1_clean_rejects_witness

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_accepts_witness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_accepts_witness

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B2.b2_clean_kills_witness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B2.b2_clean_kills_witness

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_allows_witness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_allows_witness

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B3.b3_clean_kills_foreign_arch' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B3.b3_clean_kills_foreign_arch

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_allows_foreign_arch' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_allows_foreign_arch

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
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_clean_rejects_oob_jump' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_clean_rejects_oob_jump

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_accepts_oob_jump' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_accepts_oob_jump

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_oob_jump_returns_none' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_oob_jump_returns_none

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_clean_rejects_back_edge_label' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_clean_rejects_back_edge_label

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_accepts_back_edge_label' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_accepts_back_edge_label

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
info: 'GvisorCodeCert.BugInjection.Mutants.B5.b5_clean_rejects_oob_load' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B5.b5_clean_rejects_oob_load

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_accepts_oob_load' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_accepts_oob_load

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B5.b5_clean_rejects_oob_store' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B5.b5_clean_rejects_oob_store

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_accepts_oob_store' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_accepts_oob_store

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_violates_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_violates_spec

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B8.b8_clean_enforces_kill' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B8.b8_clean_enforces_kill

/--
info: 'GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_overrides_to_allow' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_overrides_to_allow
