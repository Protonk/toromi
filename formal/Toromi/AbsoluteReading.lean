import Toromi.SameSolution

namespace Toromi.AbsoluteReading

open Sobolev FixedReceiver JoinedInteraction SuccessorBudget SuccessorProcedure
open EndpointConversion Filter
open Set (Icc Ico Ici)
open scoped Topology
noncomputable section

private def quadrature (x : ℚ) : Vec := ⟨⟨0,0⟩,⟨0,x⟩,⟨0,-x⟩⟩

/-- The two signed rows are conjugates and their velocity polarization is transverse to ℓ. -/
def perturbation (positive : Bool) : Poly :=
  let x := if positive then ProducedMode.epsilon/2 else -(ProducedMode.epsilon/2)
  [⟨ProducedMode.outputKey,quadrature x⟩, ⟨ProducedMode.outputKey.neg,quadrature (-x)⟩]

def candidate (positive : Bool) : Poly := Sparse.merge (perturbation positive) ProducedMode.reference

private theorem candidate_at (b : Bool) (k : Lattice) :
    coefficients (candidate b) k = coefficients (perturbation b) k + center k := by
  change packed (coeff (candidate b) (wave k)) = _
  rw [candidate, Sparse.at_merge, packed_add]
  rfl

private theorem candidate_error (b : Bool) : coefficients (candidate b) - center = coefficients (perturbation b) := by
  funext k
  simp [candidate_at, Pi.sub_apply]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem legal (b : Bool) : PeriodicStability.admissible (coefficients (candidate b)) := by
  have checks : isReal (candidate b) = true ∧ isSolenoidal (candidate b) = true ∧
      meanZero (candidate b) = true := by cases b <;> decide +kernel
  exact FiniteEvolution.admissible _ checks.1 checks.2.1 checks.2.2

def state (positive : Bool) : State :=
  ⟨coefficients (candidate positive), legal positive, finite_square_summable 5 _⟩

private theorem error_square (b : Bool) :
    Collision.hsq 0 (perturbation b) = ProducedMode.epsilon^2 ∧
    Collision.hsq 3 (perturbation b) = (27*ProducedMode.epsilon)^2 := by
  cases b <;> decide +kernel

/-- The L² budget is attained and the homogeneous H³ cost has multiplier |ℓ|³ = 27. -/
theorem distances (b : Bool) : distance2 (state b).val = epsilon ∧
    distance3 (state b).val = 27*epsilon := by
  have cost : (ProducedMode.epsilon : ℝ) = epsilon := by
    norm_num [ProducedMode.epsilon,ProducedMode.tau,epsilon,tau]
  have h0 := finite_norm_sq 0 (perturbation b)
  have h3 := finite_norm_sq 3 (perturbation b)
  rw [(error_square b).1] at h0
  rw [(error_square b).2] at h3
  push_cast at h0 h3
  rw [cost] at h0 h3
  change l2 (coefficients (candidate b) - center) = epsilon ∧
    totalSize (profile 3 (coefficients (candidate b) - center)) = _
  rw [candidate_error]
  have nonneg : 0 ≤ epsilon := by norm_num [epsilon,tau]
  constructor
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) nonneg).mp
    rw [show profile 0 (coefficients (perturbation b)) = fun k => ‖coefficients (perturbation b) k‖
      from funext (fun k => by simp [profile])] at h0
    exact h0
  · exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) nonneg)).mp h3

private theorem pair_weight (b : Bool) :
    Summable (EndpointConversion.weighted (coefficients (perturbation b))) ∧
      (∑' k, EndpointConversion.weighted (coefficients (perturbation b)) k) ≤ 1 := by
  let S : Finset Lattice := {key,-key}
  have off (k : Lattice) (hk : k ∉ S) : coefficients (perturbation b) k = 0 := by
    have hp : k ≠ key := fun h => hk (by simp [S,h])
    have hn : k ≠ -key := fun h => hk (by simp [S,h])
    change coefficients (_ :: _ :: []) k = 0
    rw [coefficients_cons, coefficients_cons]
    change (if k = key then _ else if k = -key then _ else coefficients [] k) = 0
    rw [if_neg hp,if_neg hn]
    exact coefficients_zero _ _ rfl
  have h : HasSum (EndpointConversion.weighted (coefficients (perturbation b)))
      (∑ k ∈ S, EndpointConversion.weighted (coefficients (perturbation b)) k) :=
    hasSum_sum_of_ne_finset_zero (s := S) (fun k hk => by
      simp [EndpointConversion.weighted,off k hk])
  let massAt (k : Lattice) : ℚ := 2^(l1Length k) * ThreeShear.mass (coeff (perturbation b) (wave k))
  have limit : (∑ k ∈ S, massAt k) ≤ 1 := by cases b <;> decide +kernel
  have point (k : Lattice) : EndpointConversion.weighted (coefficients (perturbation b)) k ≤
      (massAt k : ℝ) := by
    dsimp only [massAt,EndpointConversion.weighted]
    push_cast
    exact mul_le_mul_of_nonneg_left (packed_mass _) (by positivity)
  refine ⟨h.summable,h.tsum_eq.trans_le ((Finset.sum_le_sum (fun k _ => point k)).trans ?_)⟩
  exact_mod_cast limit

/-- Both velocities satisfy the complete incoming record for the original clock and center. -/
theorem incoming (b : Bool) : Incoming tau (state b).val := by
  have p := pair_weight b
  have c := SameSolution.center_weight
  let w := EndpointConversion.weighted (coefficients (candidate b))
  have pos k : 0 ≤ w k := mul_nonneg (by positivity) (norm_nonneg _)
  have each k : w k ≤ EndpointConversion.weighted (coefficients (perturbation b)) k +
      EndpointConversion.weighted center k := by
    dsimp only [w,EndpointConversion.weighted]
    rw [candidate_at,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)
  have sum := Summable.of_nonneg_of_le pos each (p.1.add c.1)
  have bound := sum.tsum_le_tsum each (p.1.add c.1)
  rw [p.1.tsum_add c.1] at bound
  exact receive _ (legal b) sum (bound.trans (by linarith [p.2,c.2])) (distances b).1.le

private theorem read_coeff (a : Poly) : read (coefficients a key) =
    (ProducedMode.read (coeff a ProducedMode.outputKey) : ℝ) := by
  simp [FixedReceiver.read,coefficients,Interpretation.component,Interpretation.embed,ProducedMode.read,
    ProducedMode.outputKey,wave,key]

theorem reading_at_receipt (b : Bool) : read ((state b).val key) = if b then epsilon else -epsilon := by
  change read (coefficients (candidate b) key) = _
  rw [read_coeff]
  have h : ProducedMode.read (coeff (candidate b) ProducedMode.outputKey) =
      if b then ProducedMode.epsilon else -ProducedMode.epsilon := by cases b <;> decide +kernel
  cases b <;> rw [h] <;> norm_num [ProducedMode.epsilon,ProducedMode.tau,epsilon,tau]

theorem incoming_signs : Incoming tau (state false).val ∧ Incoming tau (state true).val ∧
    read ((state false).val key) = -epsilon ∧ read ((state true).val key) = epsilon :=
  ⟨incoming false,incoming true,reading_at_receipt false,reading_at_receipt true⟩

private theorem reference_rate : |reading center center| ≤ 1/2 := by
  let U := ProducedMode.reference
  have conv := (FiniteEvolution.ordered_sum U U key).summable
  have link := read_bilinear center center FiniteEvolution.reference_admissible.2.2 conv
  rw [←link]
  change |FixedReceiver.read (PeriodicStability.bilinear (coefficients U) (coefficients U) key)| ≤ 1/2
  rw [← FiniteEvolution.bilinear,read_coeff,← ProducedMode.readB_spec]
  have rational : |ProducedMode.readB U U| ≤ 1/2 := by decide +kernel
  have cast := (Rat.cast_le (K := ℝ)).2 rational
  push_cast at cast
  exact cast

/-- A uniform upper bound on the full nonlinear receiver along the short interval. -/
theorem rate_bound (v : State) (close : distance2 v.val ≤ tau^2/75) :
    |read (PeriodicStability.bilinear v.val v.val key)| ≤ 1 := by
  have regular0 := PeriodicStability.lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have regular1 := PeriodicStability.lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2
  have conv := PeriodicStability.convolution_converges regular0 regular1 key
  rw [read_bilinear _ _ v.property.1.2.2 conv]
  have vel : squareSummable v.val := by
    simpa [squareSummable,PeriodicStability.regular,profile] using regular0
  have sub3 := SuccessorStrong.regular_sub regular0 (finite_square_summable 0 ProducedMode.reference)
  have delta : squareSummable (v.val - center) := by
    simpa only [squareSummable,PeriodicStability.regular,profile,pow_zero,one_mul,center] using sub3
  have diff := centered_difference v.val center vel reference_summable delta
  change |reading v.val v.val - reading center center| ≤
    (9/2)*(2*l2 center + distance2 v.val)*distance2 v.val at diff
  have tiny : distance2 v.val ≤ 1/100 := close.trans (by norm_num [tau])
  have size : l2 center ≤ 123/100 := reference_l2
  have scale : 2*l2 center + distance2 v.val ≤ 5/2 := by linarith
  have pos : 0 ≤ distance2 v.val := Real.sqrt_nonneg _
  have allowance : (9/2)*(2*l2 center + distance2 v.val)*distance2 v.val ≤
      (9/2)*(5/2)*(1/100) := by
    gcongr
  linarith [abs_sub_abs_le_abs_sub (reading v.val v.val) (reading center center),reference_rate]

private theorem receiver_path (M : SameSolution.MaximalIVP) (v : State) :
    (fun t => read ((M.value v t).val key)) = fun t =>
      PhysicalInteraction.receiver (PeriodicL2.unweight (hilbert3 (M.value v t))) := by
  funext t
  rw [PhysicalInteraction.receiver_apply,PeriodicL2.unweight_modes (M.value v t).property.1.1
    (show ∀ k, hilbert3 (M.value v t) k = PeriodicStability.weighted 3 (M.value v t).val k from fun _ => rfl)]

private theorem stays_negative (M : SameSolution.MaximalIVP) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    read ((M.value (state false) s).val key) < 0 := by
  let v := state false
  let q (x : ℝ) := read ((M.value v x).val key)
  let f (x : ℝ) := read (PeriodicStability.bilinear (M.value v x).val (M.value v x).val key)
  let P := SameSolution.laws M
  have budget := incoming false
  have far := (SameSolution.record_uniform M v budget).1
  have alive {x : ℝ} (hx : x ≤ duration) : before (M.limit v) x := by
    intro n hn
    exact (hx.trans (show duration ≤ 2*tau by norm_num [duration,tau])).trans_lt (far n hn)
  have cont : ContinuousOn q (Icc 0 duration) := by
    dsimp only [q]
    rw [receiver_path M v]
    exact PhysicalInteraction.receiver.continuous.comp_continuousOn
      (PeriodicL2.unweight.continuous.comp_continuousOn (M.continuous3 v duration clock.1.le (alive le_rfl)))
  have derivative (x : ℝ) (hx : x ∈ Ico 0 duration) : HasDerivWithinAt q (-9*q x+f x) (Ici x) x := by
    have strong := M.equation v x hx.1 (alive hx.2.le)
    have d := (PhysicalInteraction.receiver.comp PeriodicL2.unweight).hasFDerivAt.comp_hasDerivWithinAt x strong.right
    change HasDerivWithinAt (fun y => PhysicalInteraction.receiver (PeriodicL2.unweight (hilbert3 (M.value v y))))
      (PhysicalInteraction.receiver (PeriodicL2.unweight strong.du)) (Ici x) x at d
    rwa [←receiver_path M v,PhysicalInteraction.receiver_rate strong] at d
  have speed (x : ℝ) (hx : x ∈ Ico 0 duration) : f x ≤ 1 := by
    have time : 0+x ≤ 2*tau := by linarith [hx.2,clock.2.1,clock.1]
    have spend := prefix2 P v (a := 0) le_rfl hx.1 time (alive hx.2.le)
      (by simpa [l2Radius] using budget.l2Bound)
    have dist : distance2 (M.value v x).val ≤ tau^2/75 :=
      spend.trans (l2_margin (by simpa using hx.2.le : 0+x ≤ duration))
    exact (le_abs_self _).trans (rate_bound _ dist)
  have start : q 0 = -epsilon := by simpa [q,v,M.initial] using reading_at_receipt false
  have line (x : ℝ) : HasDerivAt (fun t : ℝ => -epsilon + 2*t) 2 x := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul 2).const_add (-epsilon))
  have upper := image_le_of_deriv_right_lt_deriv_boundary cont derivative
    (B := fun x => -epsilon+2*x) (by simpa using start.le) line (fun x hx contact => by
      rw [contact]
      have small : 9*epsilon < 1 := by norm_num [epsilon,tau]
      linarith [speed x hx,hx.1]) hs
  have clock_gap : 2*duration < epsilon := by norm_num [duration,epsilon,tau]
  have short : 2*s < epsilon := by linarith [hs.2]
  exact upper.trans_lt (by linarith)

/-- The two compatible IVPs keep opposite absolute readings even as both acquire
the certified positive gain above their own inherited heat traces. -/
theorem opposite_absolute (M : SameSolution.MaximalIVP) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    read ((M.value (state false) s).val key) < 0 ∧ 0 < read ((M.value (state true) s).val key) := by
  have gain := ((SameSolution.record_uniform M (state true) (incoming true)).2 s hs).1
  rw [reading_at_receipt true] at gain
  have inherited : 0 < Real.exp (-9*s)*epsilon :=
    mul_pos (Real.exp_pos _) (by norm_num [epsilon,tau])
  have nonneg : 0 ≤ s*tau^2/64 := div_nonneg (mul_nonneg hs.1 (sq_nonneg _)) (by norm_num)
  refine ⟨stays_negative M hs,?_⟩
  simp only [if_true] at gain
  linarith

end
end Toromi.AbsoluteReading
