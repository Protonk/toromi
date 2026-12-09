import Toromi
import Toromi.Client.Review
import Toromi.Client.ShearReview
import Lean.Util.CollectAxioms

#check Toromi.Records.attained_iff
#print axioms Toromi.Records.attained_iff
#check Toromi.Records.lookup_iff
#print axioms Toromi.Records.lookup_iff
#check Toromi.Records.unattained_iff
#print axioms Toromi.Records.unattained_iff
#check Toromi.Records.decoder_iff_same_answers
#print axioms Toromi.Records.decoder_iff_same_answers
#check Toromi.Records.update_iff
#print axioms Toromi.Records.update_iff
#check Toromi.leray_transverse
#print axioms Toromi.leray_transverse
#check Toromi.leray_fixes
#print axioms Toromi.leray_fixes
#check Toromi.leray_idempotent
#print axioms Toromi.leray_idempotent
#check Toromi.leray_linear
#print axioms Toromi.leray_linear
#check Toromi.paired_leray
#print axioms Toromi.paired_leray
#check Toromi.paired_advect
#print axioms Toromi.paired_advect
#check Toromi.pressure_work
#print axioms Toromi.pressure_work
#check Toromi.coeff_compact
#print axioms Toromi.coeff_compact
#check Toromi.nonlinear_work_zero
#print axioms Toromi.nonlinear_work_zero
#check Toromi.nonlinear_energy_cancel
#print axioms Toromi.nonlinear_energy_cancel
#check Toromi.energy_identity
#print axioms Toromi.energy_identity
#check Toromi.PhasePair.rhs_eq
#print axioms Toromi.PhasePair.rhs_eq
#check Toromi.PhasePair.spectrum_eq
#print axioms Toromi.PhasePair.spectrum_eq
#check Toromi.PhasePair.energyAt_eq
#print axioms Toromi.PhasePair.energyAt_eq
#check Toromi.PhasePair.initial
#print axioms Toromi.PhasePair.initial
#check Toromi.PhasePair.rates
#print axioms Toromi.PhasePair.rates
#check Toromi.PhasePair.no_spectrum_decoder
#print axioms Toromi.PhasePair.no_spectrum_decoder
#check Toromi.PhasePair.sign_bit
#print axioms Toromi.PhasePair.sign_bit
#check Toromi.Client.certificate_ok
#print axioms Toromi.Client.certificate_ok
#check Toromi.Client.lookup_trial
#print axioms Toromi.Client.lookup_trial
#check Toromi.Client.update_trial
#print axioms Toromi.Client.update_trial
#check Toromi.Client.projection_trial
#print axioms Toromi.Client.projection_trial
#check Toromi.Interpretation.input_synthesis
#print axioms Toromi.Interpretation.input_synthesis
#check Toromi.Interpretation.rhs_synthesis
#print axioms Toromi.Interpretation.rhs_synthesis
#check Toromi.Interpretation.vertical_rhs
#print axioms Toromi.Interpretation.vertical_rhs
#check Toromi.Interpretation.gradient_synthesis
#print axioms Toromi.Interpretation.gradient_synthesis
#check Toromi.Interpretation.triangular_initial_acceleration
#print axioms Toromi.Interpretation.triangular_initial_acceleration
#check Toromi.Interpretation.fourierCoeff_synth
#print axioms Toromi.Interpretation.fourierCoeff_synth
#check Toromi.Interpretation.vertical_acceleration_coefficient
#print axioms Toromi.Interpretation.vertical_acceleration_coefficient
#check Toromi.Interpretation.acceleration_amplitudes
#print axioms Toromi.Interpretation.acceleration_amplitudes
#check Toromi.Interpretation.physical_totals
#print axioms Toromi.Interpretation.physical_totals

#check Toromi.real_iff
#print axioms Toromi.real_iff
#check Toromi.compact_solenoidal
#print axioms Toromi.compact_solenoidal
#check Toromi.checked_energy_identity
#print axioms Toromi.checked_energy_identity
#check Toromi.coeff_project
#print axioms Toromi.coeff_project
#check Toromi.rhs_transverse
#print axioms Toromi.rhs_transverse
#check Toromi.rhs_mean_zero
#print axioms Toromi.rhs_mean_zero
#check Toromi.rhs_real
#print axioms Toromi.rhs_real
#check Toromi.PhasePair.split_rate
#print axioms Toromi.PhasePair.split_rate
#check Toromi.PhasePair.no_pointwise_decoder
#print axioms Toromi.PhasePair.no_pointwise_decoder

#check Toromi.solenoidal_iff
#print axioms Toromi.solenoidal_iff
#check Toromi.checked_rhs
#print axioms Toromi.checked_rhs
#check Toromi.coeff_add
#print axioms Toromi.coeff_add
#check Toromi.coeff_laplacian
#print axioms Toromi.coeff_laplacian
#check Toromi.energyRate_eq_meanWork
#print axioms Toromi.energyRate_eq_meanWork
#check Toromi.Interpretation.shear_laplacian
#print axioms Toromi.Interpretation.shear_laplacian

#check Toromi.Sparse.at_merge
#print axioms Toromi.Sparse.at_merge
#check Toromi.Sparse.at_raw
#print axioms Toromi.Sparse.at_raw
#check Toromi.Sparse.at_B
#print axioms Toromi.Sparse.at_B
#check Toromi.ThreeShear.first_coeff
#print axioms Toromi.ThreeShear.first_coeff
#check Toromi.ThreeShear.receiver_budget
#print axioms Toromi.ThreeShear.receiver_budget
#check Toromi.Cyclic.dot_rotate
#print axioms Toromi.Cyclic.dot_rotate
#check Toromi.Cyclic.advect_rotate
#print axioms Toromi.Cyclic.advect_rotate
#check Toromi.Cyclic.leray_rotate
#print axioms Toromi.Cyclic.leray_rotate
#check Toromi.Cyclic.coeff_rotate
#print axioms Toromi.Cyclic.coeff_rotate
#check Toromi.Cyclic.lap_rotate
#print axioms Toromi.Cyclic.lap_rotate
#check Toromi.Cyclic.raw_rotate
#print axioms Toromi.Cyclic.raw_rotate
#check Toromi.Cyclic.project_rotate
#print axioms Toromi.Cyclic.project_rotate
#check Toromi.Cyclic.bilinear_rotate
#print axioms Toromi.Cyclic.bilinear_rotate
#check Toromi.Cyclic.rhs_rotate
#print axioms Toromi.Cyclic.rhs_rotate
#check Toromi.Cyclic.diagonal_zero
#print axioms Toromi.Cyclic.diagonal_zero
#check Toromi.Cyclic.diagonal_field
#print axioms Toromi.Cyclic.diagonal_field
#check Toromi.Cyclic.equal_input
#print axioms Toromi.Cyclic.equal_input
#check Toromi.ShearReview.control_jets
#print axioms Toromi.ShearReview.control_jets
#check Toromi.ShearReview.doubled_jets
#print axioms Toromi.ShearReview.doubled_jets
#check Toromi.ShearReview.control_receiver
#print axioms Toromi.ShearReview.control_receiver
#check Toromi.ShearReview.doubled_receiver
#print axioms Toromi.ShearReview.doubled_receiver
#check Toromi.ShearReview.residual_zero
#print axioms Toromi.ShearReview.residual_zero
#check Toromi.ShearReview.residual_two
#print axioms Toromi.ShearReview.residual_two
#check Toromi.ShearReview.residual_three
#print axioms Toromi.ShearReview.residual_three
#check Toromi.ShearReview.residual_four
#print axioms Toromi.ShearReview.residual_four
#check Toromi.ShearReview.norm_sums
#print axioms Toromi.ShearReview.norm_sums
#check Toromi.ShearReview.lifespan_budget
#print axioms Toromi.ShearReview.lifespan_budget
#check Toromi.ShearReview.interval_budget
#print axioms Toromi.ShearReview.interval_budget
#check Toromi.ShearReview.interval_values
#print axioms Toromi.ShearReview.interval_values
#check Toromi.ShearStability.heat_multiplier
#print axioms Toromi.ShearStability.heat_multiplier
#check Toromi.ShearStability.lifespan_budget
#print axioms Toromi.ShearStability.lifespan_budget
#check Toromi.ShearStability.cubic_error
#print axioms Toromi.ShearStability.cubic_error
#check Toromi.ShearStability.coefficient_error_budget
#print axioms Toromi.ShearStability.coefficient_error_budget
#check Toromi.ShearStability.receiver_lower
#print axioms Toromi.ShearStability.receiver_lower

#check Toromi.Sparse.at_scale
#print axioms Toromi.Sparse.at_scale
#check Toromi.ThreeShear.polynomial_read
#print axioms Toromi.ThreeShear.polynomial_read
#check Toromi.ShearReview.trial_admissible
#print axioms Toromi.ShearReview.trial_admissible
#check Toromi.ShearReview.polynomial_receiver
#print axioms Toromi.ShearReview.polynomial_receiver
#check Toromi.ThreeShear.input_absent
#print axioms Toromi.ThreeShear.input_absent
#check Toromi.ThreeShear.first_absent
#print axioms Toromi.ThreeShear.first_absent
#check Toromi.ThreeShear.raw_left
#print axioms Toromi.ThreeShear.raw_left
#check Toromi.ThreeShear.raw_right
#print axioms Toromi.ThreeShear.raw_right
#check Toromi.ThreeShear.family_projection
#print axioms Toromi.ThreeShear.family_projection
#check Toromi.ThreeShear.family_derivative
#print axioms Toromi.ThreeShear.family_derivative

#check Toromi.ShearStability.receiver_from_cubic
#print axioms Toromi.ShearStability.receiver_from_cubic

#check Toromi.ShearReview.receiver_margin
#print axioms Toromi.ShearReview.receiver_margin

open Lean in
run_cmd
  let env ← getEnv
  let modules := env.header.moduleNames
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := modules[idx.toNat]!
      if (`Toromi).isPrefixOf mod then
        if ci.isUnsafe then throwError "unsafe declaration {n} in {mod}"
        let deps ← collectAxioms n
        for dep in deps do
          unless allowed.contains dep do throwError "unapproved axiom {dep} in {mod}.{n}"
        counts := counts.insert mod (counts.getD mod 0 + 1)
  for (m, count) in counts.toList do
    logInfo m!"assumption audit {m} ({count} declarations)"
