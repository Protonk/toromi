From Toromi Require Import Records Fourier Algebra Energy Admissible PhasePair.
From Toromi.Client Require Import Review ShearReview.
From Toromi Require Import Sparse ThreeShear Cyclic ShearFamily Receiver ObservableRows.
Print Assumptions Toromi.Receiver.cubic_rate_real.
Print Assumptions Toromi.ObservableRows.rows.
Print Assumptions Toromi.ObservableRows.verticalB_spec.
Print Assumptions Toromi.ObservableRows.vertical_rows.
Print Assumptions Toromi.ObservableRows.quadratic_split.
Print Assumptions Toromi.ObservableRows.polynomial.
Print Assumptions Toromi.ObservableRows.reference_data.
Print Assumptions Toromi.ObservableRows.thirdB_spec.
Print Assumptions Toromi.ObservableRows.third_reference.
Print Assumptions Toromi.ObservableRows.third_routes.
Print Assumptions Toromi.ObservableRows.third_opposed.
Print Assumptions Toromi.ObservableRows.witness_bounds.

Check Toromi.Records.attained_iff.
Print Assumptions Toromi.Records.attained_iff.
Check Toromi.Records.lookup_iff.
Print Assumptions Toromi.Records.lookup_iff.
Check Toromi.Records.unattained_iff.
Print Assumptions Toromi.Records.unattained_iff.
Check Toromi.Records.decoder_iff_same_answers.
Print Assumptions Toromi.Records.decoder_iff_same_answers.
Check Toromi.Records.update_iff.
Print Assumptions Toromi.Records.update_iff.
Check Toromi.Algebra.leray_transverse.
Print Assumptions Toromi.Algebra.leray_transverse.
Check Toromi.Algebra.leray_fixes.
Print Assumptions Toromi.Algebra.leray_fixes.
Check Toromi.Algebra.leray_idempotent.
Print Assumptions Toromi.Algebra.leray_idempotent.
Check Toromi.Algebra.leray_linear.
Print Assumptions Toromi.Algebra.leray_linear.
Check Toromi.Algebra.paired_leray.
Print Assumptions Toromi.Algebra.paired_leray.
Check Toromi.Algebra.paired_advect.
Print Assumptions Toromi.Algebra.paired_advect.
Check Toromi.Algebra.pressure_work.
Print Assumptions Toromi.Algebra.pressure_work.
Check Toromi.Energy.coeff_compact.
Print Assumptions Toromi.Energy.coeff_compact.
Check Toromi.Energy.nonlinear_work_zero.
Print Assumptions Toromi.Energy.nonlinear_work_zero.
Check Toromi.Energy.nonlinear_energy_cancel.
Print Assumptions Toromi.Energy.nonlinear_energy_cancel.
Check Toromi.Energy.energy_identity.
Print Assumptions Toromi.Energy.energy_identity.
Check Toromi.PhasePair.rhs_eq.
Print Assumptions Toromi.PhasePair.rhs_eq.
Check Toromi.PhasePair.spectrum_eq.
Print Assumptions Toromi.PhasePair.spectrum_eq.
Check Toromi.PhasePair.energyAt_eq.
Print Assumptions Toromi.PhasePair.energyAt_eq.
Check Toromi.PhasePair.initial.
Print Assumptions Toromi.PhasePair.initial.
Check Toromi.PhasePair.rates.
Print Assumptions Toromi.PhasePair.rates.
Check Toromi.PhasePair.no_spectrum_decoder.
Print Assumptions Toromi.PhasePair.no_spectrum_decoder.
Check Toromi.PhasePair.sign_bit.
Print Assumptions Toromi.PhasePair.sign_bit.
Check Toromi.Client.Review.certificate_ok.
Print Assumptions Toromi.Client.Review.certificate_ok.
Check Toromi.Client.Review.lookup_trial.
Print Assumptions Toromi.Client.Review.lookup_trial.
Check Toromi.Client.Review.update_trial.
Print Assumptions Toromi.Client.Review.update_trial.
Check Toromi.Client.Review.projection_trial.
Print Assumptions Toromi.Client.Review.projection_trial.
Check Toromi.Admissible.real_iff.
Print Assumptions Toromi.Admissible.real_iff.
Check Toromi.Admissible.compact_solenoidal.
Print Assumptions Toromi.Admissible.compact_solenoidal.
Check Toromi.Admissible.checked_energy_identity.
Print Assumptions Toromi.Admissible.checked_energy_identity.
Check Toromi.Admissible.coeff_project.
Print Assumptions Toromi.Admissible.coeff_project.
Check Toromi.Admissible.rhs_transverse.
Print Assumptions Toromi.Admissible.rhs_transverse.
Check Toromi.Admissible.rhs_mean_zero.
Print Assumptions Toromi.Admissible.rhs_mean_zero.
Check Toromi.Admissible.rhs_real.
Print Assumptions Toromi.Admissible.rhs_real.
Check Toromi.PhasePair.split_rate.
Print Assumptions Toromi.PhasePair.split_rate.
Check Toromi.PhasePair.no_extensional_decoder.
Print Assumptions Toromi.PhasePair.no_extensional_decoder.
Check Toromi.Admissible.solenoidal_iff.
Print Assumptions Toromi.Admissible.solenoidal_iff.
Check Toromi.Admissible.checked_rhs.
Print Assumptions Toromi.Admissible.checked_rhs.
Check Toromi.Energy.coeff_add.
Print Assumptions Toromi.Energy.coeff_add.
Check Toromi.Energy.coeff_laplacian.
Print Assumptions Toromi.Energy.coeff_laplacian.
Check Toromi.Energy.energyRate_eq_meanWork.
Print Assumptions Toromi.Energy.energyRate_eq_meanWork.
Check Toromi.Sparse.at_merge.
Print Assumptions Toromi.Sparse.at_merge.
Check Toromi.Sparse.at_raw.
Print Assumptions Toromi.Sparse.at_raw.
Check Toromi.Sparse.at_B.
Print Assumptions Toromi.Sparse.at_B.
Check Toromi.ThreeShear.first_coeff.
Print Assumptions Toromi.ThreeShear.first_coeff.
Check Toromi.ThreeShear.receiver_budget.
Print Assumptions Toromi.ThreeShear.receiver_budget.
Check Toromi.Cyclic.dot_rotate.
Print Assumptions Toromi.Cyclic.dot_rotate.
Check Toromi.Cyclic.advect_rotate.
Print Assumptions Toromi.Cyclic.advect_rotate.
Check Toromi.Cyclic.leray_rotate.
Print Assumptions Toromi.Cyclic.leray_rotate.
Check Toromi.Cyclic.coeff_rotate.
Print Assumptions Toromi.Cyclic.coeff_rotate.
Check Toromi.Cyclic.lap_rotate.
Print Assumptions Toromi.Cyclic.lap_rotate.
Check Toromi.Cyclic.raw_rotate.
Print Assumptions Toromi.Cyclic.raw_rotate.
Check Toromi.Cyclic.project_rotate.
Print Assumptions Toromi.Cyclic.project_rotate.
Check Toromi.Cyclic.bilinear_rotate.
Print Assumptions Toromi.Cyclic.bilinear_rotate.
Check Toromi.Cyclic.rhs_rotate.
Print Assumptions Toromi.Cyclic.rhs_rotate.
Check Toromi.Cyclic.diagonal_zero.
Print Assumptions Toromi.Cyclic.diagonal_zero.
Check Toromi.Cyclic.diagonal_field.
Print Assumptions Toromi.Cyclic.diagonal_field.
Check Toromi.Cyclic.equal_input.
Print Assumptions Toromi.Cyclic.equal_input.
Check Toromi.Client.ShearReview.control_jets.
Print Assumptions Toromi.Client.ShearReview.control_jets.
Check Toromi.Client.ShearReview.doubled_jets.
Print Assumptions Toromi.Client.ShearReview.doubled_jets.
Check Toromi.Client.ShearReview.control_receiver.
Print Assumptions Toromi.Client.ShearReview.control_receiver.
Check Toromi.Client.ShearReview.doubled_receiver.
Print Assumptions Toromi.Client.ShearReview.doubled_receiver.
Check Toromi.Client.ShearReview.residual_zero.
Print Assumptions Toromi.Client.ShearReview.residual_zero.
Check Toromi.Client.ShearReview.residual_two.
Print Assumptions Toromi.Client.ShearReview.residual_two.
Check Toromi.Client.ShearReview.residual_three.
Print Assumptions Toromi.Client.ShearReview.residual_three.
Check Toromi.Client.ShearReview.residual_four.
Print Assumptions Toromi.Client.ShearReview.residual_four.
Check Toromi.Client.ShearReview.norm_sums.
Print Assumptions Toromi.Client.ShearReview.norm_sums.
Check Toromi.Client.ShearReview.lifespan_budget.
Print Assumptions Toromi.Client.ShearReview.lifespan_budget.
Check Toromi.Client.ShearReview.interval_budget.
Print Assumptions Toromi.Client.ShearReview.interval_budget.
Check Toromi.Client.ShearReview.interval_values.
Print Assumptions Toromi.Client.ShearReview.interval_values.
Check Toromi.Sparse.at_scale.
Print Assumptions Toromi.Sparse.at_scale.
Check Toromi.ThreeShear.polynomial_read.
Print Assumptions Toromi.ThreeShear.polynomial_read.
Check Toromi.Client.ShearReview.trial_admissible.
Print Assumptions Toromi.Client.ShearReview.trial_admissible.
Check Toromi.Client.ShearReview.polynomial_receiver.
Print Assumptions Toromi.Client.ShearReview.polynomial_receiver.
Check Toromi.ShearFamily.input_absent.
Print Assumptions Toromi.ShearFamily.input_absent.
Check Toromi.ShearFamily.first_absent.
Print Assumptions Toromi.ShearFamily.first_absent.
Check Toromi.ShearFamily.raw_left.
Print Assumptions Toromi.ShearFamily.raw_left.
Check Toromi.ShearFamily.raw_right.
Print Assumptions Toromi.ShearFamily.raw_right.
Check Toromi.ShearFamily.family_projection.
Print Assumptions Toromi.ShearFamily.family_projection.
Check Toromi.ShearFamily.family_derivative.
Print Assumptions Toromi.ShearFamily.family_derivative.
Check Toromi.Receiver.receiver_real.
Print Assumptions Toromi.Receiver.receiver_real.
Check Toromi.Receiver.positive_reading.
Print Assumptions Toromi.Receiver.positive_reading.
Check Toromi.Client.ShearReview.real_receiver_from_certificate.
Print Assumptions Toromi.Client.ShearReview.real_receiver_from_certificate.
Check Toromi.Client.ShearReview.receiver_margin.
Print Assumptions Toromi.Client.ShearReview.receiver_margin.

From Toromi Require Import Continuation Collision Handoff.
Check Toromi.Continuation.descent.
Print Assumptions Toromi.Continuation.descent.
Check Toromi.Continuation.partial_descent.
Print Assumptions Toromi.Continuation.partial_descent.
Check Toromi.Continuation.two_steps.
Print Assumptions Toromi.Continuation.two_steps.
Check Toromi.Continuation.same_solution.
Print Assumptions Toromi.Continuation.same_solution.
Check Toromi.Continuation.descent_with_section.
Print Assumptions Toromi.Continuation.descent_with_section.
Check Toromi.Collision.pressure_and_output.
Print Assumptions Toromi.Collision.pressure_and_output.
Check Toromi.Collision.full_rhs.
Print Assumptions Toromi.Collision.full_rhs.
Check Toromi.Collision.admissible.
Print Assumptions Toromi.Collision.admissible.
Check Toromi.Collision.records_equal.
Print Assumptions Toromi.Collision.records_equal.
Check Toromi.Collision.low_lap.
Print Assumptions Toromi.Collision.low_lap.
Check Toromi.Collision.low_nonlinear.
Print Assumptions Toromi.Collision.low_nonlinear.
Check Toromi.Collision.no_decoder.
Print Assumptions Toromi.Collision.no_decoder.
Check Toromi.Collision.collision_size.
Print Assumptions Toromi.Collision.collision_size.
Check Toromi.Collision.center_data.
Print Assumptions Toromi.Collision.center_data.
Check Toromi.Handoff.first_budget.
Print Assumptions Toromi.Handoff.first_budget.
Check Toromi.Handoff.second_budget.
Print Assumptions Toromi.Handoff.second_budget.
Check Toromi.Handoff.common_budget.
Print Assumptions Toromi.Handoff.common_budget.
Check Toromi.Handoff.switch_values.
Print Assumptions Toromi.Handoff.switch_values.
Check Toromi.Handoff.physical_clock.
Print Assumptions Toromi.Handoff.physical_clock.
Check Toromi.Handoff.clock_prefix.
Print Assumptions Toromi.Handoff.clock_prefix.
Check Toromi.Collision.low_rhs.
Print Assumptions Toromi.Collision.low_rhs.
Check Toromi.Collision.stretching_witness.
Print Assumptions Toromi.Collision.stretching_witness.

From Toromi.Client Require Import ContinueReview.
Check Toromi.Client.ContinueReview.switch_review.
Print Assumptions Toromi.Client.ContinueReview.switch_review.
Print Assumptions Toromi.Client.ContinueReview.pays_iff.
Print Assumptions Toromi.Client.ContinueReview.mixed_mode.
Print Assumptions Toromi.Client.ContinueReview.low_second.
From Toromi Require Import HandoffBudget.
Print Assumptions Toromi.HandoffBudget.clock.
Print Assumptions Toromi.HandoffBudget.majorant.
Print Assumptions Toromi.HandoffBudget.switch.
Print Assumptions Toromi.HandoffBudget.values.

From Toromi Require Import ProducedMode.
From Toromi.Client Require Import SuccessorReview.
Print Assumptions Toromi.ProducedMode.reference_support.
Print Assumptions Toromi.ProducedMode.flip_legal.
Print Assumptions Toromi.ProducedMode.flip_coeff.
Print Assumptions Toromi.ProducedMode.flip_energy.
Print Assumptions Toromi.ProducedMode.flip_readings.
Print Assumptions Toromi.ProducedMode.flip_distance.
Print Assumptions Toromi.ProducedMode.reference_estimators.
Print Assumptions Toromi.ProducedMode.background_coefficients.
Print Assumptions Toromi.ProducedMode.readB_spec.
Print Assumptions Toromi.ProducedMode.successor_readings.
Print Assumptions Toromi.ProducedMode.flip_rate_margin.
Print Assumptions Toromi.ProducedMode.residual_coeff.
Print Assumptions Toromi.ProducedMode.post_margin.
Print Assumptions Toromi.Client.SuccessorReview.accepted.
Print Assumptions Toromi.Client.SuccessorReview.fields.
Print Assumptions Toromi.Client.SuccessorReview.budgets.
Print Assumptions Toromi.Client.SuccessorReview.residual_at.
Print Assumptions Toromi.Client.SuccessorReview.rows.
Print Assumptions Toromi.Client.SuccessorReview.clock_and_readings.

From Toromi Require Import CubicData.
From Toromi.Client Require Import CubicAccept CubicReview.
Print Assumptions Toromi.CubicData.rate_rows.
Print Assumptions Toromi.CubicData.rate_polynomial.
Print Assumptions Toromi.CubicData.cubic_routes.
Print Assumptions Toromi.CubicData.residual_counts.
Print Assumptions Toromi.CubicData.residual_bounds.
Print Assumptions Toromi.CubicData.axis_rows.
Print Assumptions Toromi.Client.CubicAccept.accepted.
Print Assumptions Toromi.Client.CubicReview.jets.
Print Assumptions Toromi.Client.CubicReview.low.
Print Assumptions Toromi.Client.CubicReview.three.
Print Assumptions Toromi.Client.CubicReview.four.
Print Assumptions Toromi.Client.CubicReview.five.
Print Assumptions Toromi.Client.CubicReview.six.
Print Assumptions Toromi.Client.CubicReview.rows.
Print Assumptions Toromi.Client.CubicReview.rates.
Print Assumptions Toromi.Client.CubicReview.bounds.
Print Assumptions Toromi.Client.CubicReview.reference_assembly.
Print Assumptions Toromi.Client.CubicReview.cubic_rate_at_finish.
From Toromi Require Import LifetimeCertificate.
From Toromi.Client Require Import LifetimeReview.
Print Assumptions Toromi.LifetimeCertificate.segment_join.
Print Assumptions Toromi.Client.LifetimeReview.centre_review.
Print Assumptions Toromi.Client.LifetimeReview.signed_review.
