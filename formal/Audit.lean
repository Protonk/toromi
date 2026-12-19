import Toromi
import Toromi.Client.Review
import Toromi.Client.ShearReview
import Toromi.Client.ContinueReview
import Toromi.Client.SuccessorReview
import Toromi.Client.CubicReview
import Toromi.Client.ControlRefusals
import Toromi.Client.LifetimeReview
import Toromi.Client.LifetimeOblique
import Toromi.Client.LifetimeMeasured
import Toromi.Client.Thread
import Lean.Util.CollectAxioms

#print axioms Toromi.ObservableRows.rows
#print axioms Toromi.ObservableRows.quadratic_split
#print axioms Toromi.ObservableRows.reference_data
#print axioms Toromi.ObservableRows.third_routes
#print axioms Toromi.ObservableRows.third_opposed
#print axioms Toromi.ObservableRows.witness_bounds
#print axioms Toromi.SignedObservable.projected_work
#print axioms Toromi.SignedObservable.duhamel_lower
#print axioms Toromi.SignedObservable.reference_lower
#print axioms Toromi.NativeObservable.equation
#print axioms Toromi.NativeObservable.lower
#print axioms Toromi.NativeObservable.eigenfunction_lower
#print axioms Toromi.NativeObservable.endpoint_enclosure
#print axioms Toromi.NativeObservable.geometry
#print axioms Toromi.NativeObservable.original_opening
#print axioms Toromi.NativeObservable.original_gain
#print axioms Toromi.NativeObservable.same_test
#print axioms Toromi.NativeObservable.test_equations
#print axioms Toromi.ObservablePairing.spatial_pair
#print axioms Toromi.ObservablePairing.sine_test
#print axioms Toromi.ObservablePairing.weak_work
#print axioms Toromi.OpeningObservable.reference_polynomial
#print axioms Toromi.OpeningObservable.reference_blind
#print axioms Toromi.OpeningObservable.reference_size
#print axioms Toromi.OpeningObservable.rate
#print axioms Toromi.OpeningObservable.opening
#print axioms Toromi.OpeningObservable.original_refined
#print axioms Toromi.OpeningObservable.fresh
#print axioms Toromi.OpeningObservable.combined
#print axioms Toromi.ThirdInput.tagged_background
#print axioms Toromi.ThirdInput.receives
#print axioms Toromi.ThirdInput.receipt_rates
#print axioms Toromi.ThirdInput.motion
#print axioms Toromi.ThirdInput.opposed
#print axioms Toromi.ThirdInput.incompatible_at_end
#print axioms Toromi.ObservableRows.verticalB_spec
#print axioms Toromi.ObservableRows.vertical_rows
#print axioms Toromi.ProducedPolarization.vertical_read
#print axioms Toromi.ProducedPolarization.reference_vertical
#print axioms Toromi.ProducedPolarization.opening_vertical
#print axioms Toromi.ProducedPolarization.original_packet
#print axioms Toromi.ProducedPolarization.persists
#print axioms Toromi.ProducedPolarization.partition
#print axioms Toromi.ProducedPolarization.fresh_tagged
#print axioms Toromi.ProducedPolarization.original_tagged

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

#check Toromi.Continuation.descent
#print axioms Toromi.Continuation.descent
#check Toromi.Continuation.partial_descent
#print axioms Toromi.Continuation.partial_descent
#check Toromi.Continuation.two_steps
#print axioms Toromi.Continuation.two_steps
#check Toromi.Continuation.same_solution
#print axioms Toromi.Continuation.same_solution
#check Toromi.Collision.pressure_and_output
#print axioms Toromi.Collision.pressure_and_output
#check Toromi.Collision.full_rhs
#print axioms Toromi.Collision.full_rhs
#check Toromi.Collision.admissible
#print axioms Toromi.Collision.admissible
#check Toromi.Collision.records_equal
#print axioms Toromi.Collision.records_equal
#check Toromi.Collision.low_lap
#print axioms Toromi.Collision.low_lap
#check Toromi.Collision.low_nonlinear
#print axioms Toromi.Collision.low_nonlinear
#check Toromi.Collision.no_decoder
#print axioms Toromi.Collision.no_decoder
#check Toromi.Collision.collision_size
#print axioms Toromi.Collision.collision_size
#check Toromi.Collision.center_data
#print axioms Toromi.Collision.center_data
#check Toromi.Handoff.first_budget
#print axioms Toromi.Handoff.first_budget
#check Toromi.Handoff.second_budget
#print axioms Toromi.Handoff.second_budget
#check Toromi.Handoff.common_budget
#print axioms Toromi.Handoff.common_budget
#check Toromi.Handoff.switch_values
#print axioms Toromi.Handoff.switch_values
#check Toromi.Handoff.physical_clock
#print axioms Toromi.Handoff.physical_clock
#check Toromi.Handoff.comparison
#print axioms Toromi.Handoff.comparison
#check Toromi.Handoff.change_center
#print axioms Toromi.Handoff.change_center
#check Toromi.Handoff.clock_sum
#print axioms Toromi.Handoff.clock_sum
#check Toromi.Handoff.planar_stretching
#print axioms Toromi.Handoff.planar_stretching
#check Toromi.CollisionBridge.two_physical
#print axioms Toromi.CollisionBridge.two_physical
#check Toromi.CollisionBridge.three_physical
#print axioms Toromi.CollisionBridge.three_physical
#check Toromi.CollisionBridge.lap_cos
#print axioms Toromi.CollisionBridge.lap_cos
#check Toromi.CollisionBridge.energy_limit
#print axioms Toromi.CollisionBridge.energy_limit
#check Toromi.HeatHandoff.wave_heat
#print axioms Toromi.HeatHandoff.wave_heat
#check Toromi.HeatHandoff.heat_append
#print axioms Toromi.HeatHandoff.heat_append
#check Toromi.HeatHandoff.heat_handoff
#print axioms Toromi.HeatHandoff.heat_handoff
#check Toromi.HeatHandoff.advance_sound
#print axioms Toromi.HeatHandoff.advance_sound
#check Toromi.HeatHandoff.procedure
#print axioms Toromi.HeatHandoff.procedure
#check Toromi.Sobolev.lattice_bound
#print axioms Toromi.Sobolev.lattice_bound
#check Toromi.Sobolev.embed_l1
#print axioms Toromi.Sobolev.embed_l1
#check Toromi.Sobolev.young
#print axioms Toromi.Sobolev.young
#check Toromi.Sobolev.constants
#print axioms Toromi.Sobolev.constants

#check Toromi.Collision.low_rhs
#print axioms Toromi.Collision.low_rhs
#check Toromi.Collision.stretching_witness
#print axioms Toromi.Collision.stretching_witness
#check Toromi.CollisionBridge.physical_coefficient
#print axioms Toromi.CollisionBridge.physical_coefficient
#check Toromi.HeatHandoff.durationQ
#print axioms Toromi.HeatHandoff.durationQ
#check Toromi.HeatHandoff.advance
#print axioms Toromi.HeatHandoff.advance
#check Toromi.HeatHandoff.unpaid_fails
#print axioms Toromi.HeatHandoff.unpaid_fails
#check Toromi.Scaling.first
#print axioms Toromi.Scaling.first
#check Toromi.Scaling.second
#print axioms Toromi.Scaling.second
#check Toromi.Scaling.equation
#print axioms Toromi.Scaling.equation
#check Toromi.Scaling.divergence
#print axioms Toromi.Scaling.divergence
#check Toromi.Scaling.period
#print axioms Toromi.Scaling.period
#check Toromi.Scaling.feedback
#print axioms Toromi.Scaling.feedback
#check Toromi.Sobolev.transport_cancels
#print axioms Toromi.Sobolev.transport_cancels
#check Toromi.Sobolev.work_estimates
#print axioms Toromi.Sobolev.work_estimates
#check Toromi.Sobolev.pressure_pair
#print axioms Toromi.Sobolev.pressure_pair
#check Toromi.Sobolev.kato
#print axioms Toromi.Sobolev.kato
#check Toromi.Sobolev.product_series
#print axioms Toromi.Sobolev.product_series
#check Toromi.Sobolev.commutator_series
#print axioms Toromi.Sobolev.commutator_series

#check Toromi.HeatHandoff.schedule
#print axioms Toromi.HeatHandoff.schedule
-- Run the rational updater as a program as well as checking its schedule theorem.
#eval Toromi.HeatHandoff.advance (Toromi.HeatHandoff.advance Toromi.HeatHandoff.opening) |>.radius

#check Toromi.ContinueReview.switch_review
#print axioms Toromi.ContinueReview.switch_review

#print axioms Toromi.ContinueReview.pays_iff
#print axioms Toromi.ContinueReview.mixed_mode
#print axioms Toromi.ContinueReview.low_second
#print axioms Toromi.ContinueReview.phase_energy
#print axioms Toromi.HandoffBudget.clock
#print axioms Toromi.HandoffBudget.majorant
#print axioms Toromi.HandoffBudget.switch
#print axioms Toromi.HandoffBudget.comparison
#print axioms Toromi.HandoffBudget.two_handoffs
#print axioms Toromi.HandoffBudget.profiles
#print axioms Toromi.HandoffBudget.fresh
#print axioms Toromi.HandoffBudget.values
#print axioms Toromi.ShearBall.difference
#print axioms Toromi.ShearBall.enclose
#print axioms Toromi.ShearBall.procedure
#print axioms Toromi.ShearBall.refines
#print axioms Toromi.ShearBall.two_handoffs
#print axioms Toromi.ShearBall.snapshot
#print axioms Toromi.ShearBall.schedule

#print axioms Toromi.ProducedMode.reference_support
#print axioms Toromi.ProducedMode.flip_legal
#print axioms Toromi.ProducedMode.flip_energy
#print axioms Toromi.ProducedMode.flip_readings
#print axioms Toromi.ProducedMode.flip_distance
#print axioms Toromi.ProducedMode.reference_estimators
#print axioms Toromi.ProducedMode.flip_rate_margin
#print axioms Toromi.ProducedMode.successor_readings
#print axioms Toromi.ProducedMode.residual_coeff
#print axioms Toromi.ProducedMode.post_margin
#print axioms Toromi.SuccessorReview.accepted
#print axioms Toromi.SuccessorReview.fields
#print axioms Toromi.SuccessorReview.clock_and_readings
#print axioms Toromi.FlipDiagnostic.opposite_rates
#print axioms Toromi.FlipDiagnostic.along_path
#print axioms Toromi.SuccessorReview.budgets
#print axioms Toromi.SuccessorReview.residual_at
#print axioms Toromi.SuccessorReview.rows
#print axioms Toromi.EndpointConversion.convert_norm
#print axioms Toromi.EndpointConversion.decreasing_tail
#print axioms Toromi.EndpointConversion.endpoint
#print axioms Toromi.EndpointConversion.signed_endpoint
#print axioms Toromi.EndpointConversion.coefficients_are_fourier
#print axioms Toromi.EndpointConversion.flip_h3
#print axioms Toromi.EndpointConversion.reference_gradient
#print axioms Toromi.EndpointConversion.reference_estimates
#print axioms Toromi.FiniteEvolution.bilinear
#print axioms Toromi.FiniteEvolution.rhs
#print axioms Toromi.FiniteEvolution.residual
#print axioms Toromi.FixedReceiver.absolute
#print axioms Toromi.FixedReceiver.centered_difference
#print axioms Toromi.FixedReceiver.pair_sum
#print axioms Toromi.FixedReceiver.pair_difference
#print axioms Toromi.FiniteReceiver.center_margins
#print axioms Toromi.PeriodicStability.norm_slope
#print axioms Toromi.PeriodicStability.derivative_at_zero
#print axioms Toromi.PeriodicStability.strong_norm_slope
#print axioms Toromi.PeriodicStability.strong_certified_interval
#print axioms Toromi.PeriodicStability.strong_restart_unique
#print axioms Toromi.PeriodicL2.transport_zero
#print axioms Toromi.PeriodicL2.gradient_work
#print axioms Toromi.PeriodicL2.strong_energy_at
#print axioms Toromi.SuccessorStrong.constantStrongPair
#print axioms Toromi.SuccessorStrong.prefix_bound
#print axioms Toromi.SuccessorStrong.finite_lifespan
#print axioms Toromi.SuccessorBudget.heat_gain
#print axioms Toromi.SuccessorBudget.weighted_restart_budget
#eval Toromi.SuccessorProcedure.stepQ Toromi.SuccessorProcedure.opening
#print axioms Toromi.SuccessorBudget.l2_comparison_from
#print axioms Toromi.SuccessorBudget.h3_majorant
#print axioms Toromi.SuccessorBudget.nonlinear_gain
#print axioms Toromi.JoinedInteraction.receive
#print axioms Toromi.JoinedInteraction.incoming_rate
#print axioms Toromi.JoinedInteraction.instant
#print axioms Toromi.PhysicalInteraction.strong_interval
#print axioms Toromi.SuccessorProcedure.through_horizon
#print axioms Toromi.SameSolution.realized
#print axioms Toromi.SameSolution.procedure
#print axioms Toromi.SameSolution.record_uniform
#print axioms Toromi.SameSolution.original_solution
#print axioms Toromi.AbsoluteReading.distances
#print axioms Toromi.AbsoluteReading.incoming_signs
#print axioms Toromi.AbsoluteReading.rate_bound
#print axioms Toromi.AbsoluteReading.opposite_absolute
#print axioms Toromi.MildRestart.local_solution
#print axioms Toromi.MildEquation.differential
#print axioms Toromi.StrongRestart.unforced_alternative
#print axioms Toromi.MaximalFourier.ivp
#print axioms Toromi.MildStrongTime.uniform_local
#print axioms Toromi.H5Translation.persistence
#print axioms Toromi.EndpointConversion.all_orders
#print axioms Toromi.PeriodicIVP.successor
#print axioms Toromi.PeriodicIVP.procedure
#print axioms Toromi.PeriodicIVP.opposite_absolute
#print axioms Toromi.MaximalFourier.restart_agrees
#print axioms Toromi.OpeningWeight.sobolev_fourier
#print axioms Toromi.OpeningWeight.original_interval
#print axioms Toromi.OpeningPolynomial.residue_equation
#print axioms Toromi.OpeningError.prefix_l2
#print axioms Toromi.OpeningError.original_l2
#print axioms Toromi.TorusSeries.multiply
#print axioms Toromi.TorusExtraction.extract_velocity
#print axioms Toromi.TorusCalculus.transport
#print axioms Toromi.TorusPressure.physical_gradient
#print axioms Toromi.TorusTime.physical_derivative
#print axioms Toromi.TorusSmooth.velocity
#print axioms Toromi.DoubledShear.original_velocity
#print axioms Toromi.DoubledShear.momentum
#print axioms Toromi.DoubledShear.physical_conditions
#print axioms Toromi.DoubledShear.handoff
#print axioms Toromi.TorusParseval.parseval
#print axioms Toromi.TorusParseval.difference
#print axioms Toromi.DoubledShear.spatial_error
#print axioms Toromi.DoubledShear.first_receiver
#print axioms Toromi.DoubledShear.signed_rates
#print axioms Toromi.DoubledShear.interval
#print axioms Toromi.OpeningWeight.incoming_interval
#print axioms Toromi.DoubledShear.exponential
#print axioms Toromi.DoubledShear.spatial_smooth
#check Toromi.DoubledShear.receiver
#print axioms Toromi.DoubledShear.receiver

#print axioms Toromi.CubicData.rate_rows
#print axioms Toromi.CubicData.cubic_routes
#print axioms Toromi.CubicData.rate_polynomial
#print axioms Toromi.CubicData.residual_counts
#print axioms Toromi.CubicData.residual_bounds
#print axioms Toromi.CubicReview.jets
#print axioms Toromi.CubicReview.six
#print axioms Toromi.CubicReview.legal_duration
#print axioms Toromi.CubicReference.residue_equation
#print axioms Toromi.CubicReference.residue_bound
#print axioms Toromi.CubicReference.reference_rate
#print axioms Toromi.CubicComparison.squared
#print axioms Toromi.CubicFlow.original_l2_exp
#print axioms Toromi.CubicFlow.rate_error
#print axioms Toromi.CubicFlow.original
#print axioms Toromi.OpeningWeight.restart_budget
#print axioms Toromi.CubicClock.propagate
#print axioms Toromi.CubicStep.concrete
#print axioms Toromi.CubicHandoff.advance
#print axioms Toromi.CubicHandoff.step
#print axioms Toromi.CubicHandoff.attained
#print axioms Toromi.CubicHandoff.realizes
#print axioms Toromi.CubicHandoff.same_history
#print axioms Toromi.CubicHandoff.three_receipts
#print axioms Toromi.CubicHandoff.consecutive_agree
#print axioms Toromi.CubicHandoff.diffusion
#print axioms Toromi.CubicScale.new_amplitude
#print axioms Toromi.CubicScale.doubled_gap

#print axioms Toromi.CubicReview.next_original
#print axioms Toromi.CubicReview.next_increment
#print axioms Toromi.CubicReview.next_split
#print axioms Toromi.NextWitness.no_sign_rule
#print axioms Toromi.NextWitness.window_rates
#print axioms Toromi.NextWitness.window_readings
#print axioms Toromi.NextReceiver.Old.trends
#print axioms Toromi.NextReceiver.Old.energy_right
#print axioms Toromi.NextReceiver.directional_derivative
#print axioms Toromi.NextReceiver.advance_comparison
#print axioms Toromi.NextHandoff.on_lifespan
#print axioms Toromi.NextHandoff.advance
#print axioms Toromi.NextHandoff.original
#print axioms Toromi.NextHandoff.restart_original

#print axioms Toromi.CubicSpatial.cosine_reading
#print axioms Toromi.CubicSpatial.sine_reading
#print axioms Toromi.CubicSpatial.cosine_stress
#print axioms Toromi.CubicSpatial.sine_stress
#print axioms Toromi.CubicSpatial.sine_linear
#print axioms Toromi.CubicSpatial.pressure_pairing
#print axioms Toromi.NextWitness.Shifted.residual_bound
#print axioms Toromi.NextWitness.Shifted.spatial_motion
#print axioms Toromi.NextWitness.Shifted.physical_gradient
#print axioms Toromi.NextWitness.Shifted.window_rates
#print axioms Toromi.NextWitness.Shifted.window_readings
#print axioms Toromi.CubicHandoff.one_call

#print axioms Toromi.HalfPeriod.original
#print axioms Toromi.HalfPeriod.propagates
#print axioms Toromi.FlowEnergy.balance
#print axioms Toromi.FlowEnergy.original_dissipation
#print axioms Toromi.GlobalControl.lattice_sum
#print axioms Toromi.GlobalControl.shifted_sum
#print axioms Toromi.GlobalControl.trace_cube_sq
#print axioms Toromi.GlobalControl.betchov_polynomial
#print axioms Toromi.GlobalControl.enstrophy_decay
#print axioms Toromi.GlobalControl.receipt
#print axioms Toromi.GlobalControl.witness_receipt
#print axioms Toromi.CollectiveShell.source_bound
#print axioms Toromi.CollectiveShell.direct_on_flow
#print axioms Toromi.CollectiveShell.account
#print axioms Toromi.CollectiveTrial.receiving_rows
#print axioms Toromi.CollectiveTrial.motion
#print axioms Toromi.CollectiveTrial.threshold_refused

#print axioms Toromi.ControlRefusals.wrong_lattice
#print axioms Toromi.ControlRefusals.low_low_reaches
#print axioms Toromi.ControlRefusals.parity_refused
#print axioms Toromi.ControlRefusals.no_receiving_clock

#print axioms Toromi.GlobalControl.original_of_strain
#print axioms Toromi.GlobalControl.global_of_wiener
#print axioms Toromi.GlobalControl.integrated_wiener
#print axioms Toromi.GlobalControl.path_masses
#print axioms Toromi.GlobalControl.wiener_difference
#print axioms Toromi.GlobalControl.HeatTest.residual_bound
#print axioms Toromi.GlobalControl.HeatTest.heat_prefix
#print axioms Toromi.GlobalControl.HeatTest.after_handoff
#print axioms Toromi.CollectiveShell.no_two_low_closed
#print axioms Toromi.CollectiveTrial.complete
#print axioms Toromi.CollectiveTrial.opposite
#print axioms Toromi.CollectiveTrial.direct_increment
#print axioms Toromi.CollectiveTrial.rest_increment
#print axioms Toromi.CollectiveTrial.uniform_refusal

#print axioms Toromi.GlobalControl.heat_basin_global
#print axioms Toromi.GlobalControl.original_global
#print axioms Toromi.GlobalControl.fresh_global
#print axioms Toromi.GlobalControl.both_witnesses_global
#print axioms Toromi.GlobalControl.perturbation_prefix

#print axioms Toromi.PeriodMean.triple_sum
#print axioms Toromi.StrainField.row_norm_sq
#print axioms Toromi.StrainField.row_l2
#print axioms Toromi.StrainField.row_h1
#print axioms Toromi.GlobalControl.matrix_l2
#print axioms Toromi.GlobalControl.matrix_l4
#print axioms Toromi.GlobalControl.mean_stretch
#print axioms Toromi.GlobalControl.enstrophy_stretch
#print axioms Toromi.GlobalControl.fresh_relative_of_strain

#print axioms Toromi.StrainField.mean_det_zero
#print axioms Toromi.GlobalControl.half_period_stretch
#print axioms Toromi.GlobalControl.original_strain
#print axioms Toromi.GlobalControl.doubled_shear_decay
#print axioms Toromi.GlobalControl.fresh_relative_control

#print axioms MeasuredShear.global_from_readings
#print axioms MeasuredShear.free_join_rejected
#print axioms Toromi.Client.LifetimeReview.smooth_lifetime_reduction
#print axioms Toromi.Client.LifetimeReview.named_input
#print axioms Toromi.Client.LifetimeReview.minimum_interval
#print axioms LifetimeClient.observable_exact
#print axioms OneThread.observable_exact
#print axioms OneThread.after_shutter
#print axioms Toromi.Lifetime.observable_pos_iff_global
#print axioms Toromi.Lifetime.observable_restart
#print axioms Toromi.Lifetime.observable_lipschitz
#print axioms Toromi.Lifetime.observable_residual
#print axioms Toromi.Lifetime.global_of_strict_entry
#print axioms Toromi.Lifetime.smooth_breakdown_iff_bounded_trials
#print axioms Toromi.Lifetime.LatticeBound.lattice_sum
#print axioms Toromi.Lifetime.finite_endpoint_lattice
#print axioms Toromi.Lifetime.Certificate.centre_masses
#print axioms Toromi.Lifetime.Certificate.centre_ball_above_two
#print axioms Toromi.Lifetime.Certificate.centre_actual
#print axioms Toromi.Lifetime.Certificate.centre_comparison
#print axioms Toromi.Lifetime.Certificate.second_comparison
#print axioms Toromi.Lifetime.Certificate.shear_observable
#print axioms Toromi.Lifetime.Certificate.shear_size
#print axioms Toromi.Lifetime.ballMinimum_shear_bound
#print axioms Toromi.Lifetime.ballMinimum_tendsto_zero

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
