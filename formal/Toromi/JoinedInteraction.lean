import Toromi.FiniteReceiver
import Toromi.EndpointConversion
import Toromi.SuccessorBudget
import Toromi.PeriodicStability

namespace Toromi.JoinedInteraction
open Sobolev FixedReceiver SuccessorBudget Set
open scoped InnerProductSpace
noncomputable section

def center := EndpointConversion.coefficients ProducedMode.reference
def distance2 (v : Field) := l2 (v-center)
def distance3 (v : Field) := totalSize (profile 3 (v-center))

/-- The incoming record at its absolute physical time. Compatibility quantifies
over Fourier fields and carries the anchor for each of its comparisons. -/
structure Incoming (clock : ℝ) (v : Field) : Prop where
  time : clock = tau
  legal : PeriodicStability.admissible v
  weightSummable : Summable (EndpointConversion.weighted v)
  analyticBound : (∑' k, EndpointConversion.weighted v k) ≤ 16
  l2Bound : distance2 v ≤ epsilon
  h3Bound : distance3 v ≤ SuccessorBudget.radius
  vectorBound : ‖v produced-center produced‖ ≤ epsilon
  signedBound : |(v produced 2).re - tau^2/8| ≤ epsilon

/-- These are exactly the source facts used at τ. The original interval
supplies the three physical hypotheses on paper. All additional entries follow. -/
theorem receive (v : Field) (legal : PeriodicStability.admissible v)
    (sum : Summable (EndpointConversion.weighted v))
    (weight : (∑' k, EndpointConversion.weighted v k) ≤ 16)
    (close : distance2 v ≤ epsilon) : Incoming tau v := by
  have budget : (ProducedMode.epsilon : ℝ) = epsilon := by
    norm_num [ProducedMode.epsilon,ProducedMode.tau,epsilon,tau]
  have hc : totalSize (fun k => ‖v k-center k‖) ≤ (ProducedMode.epsilon : ℝ) := budget ▸ close
  have h3 := EndpointConversion.endpoint v sum weight hc
  have hK := EndpointConversion.endpoint_coefficient v sum hc produced
  rw [budget] at hK
  have entry : (center produced 2).re = tau^2/8 := by
    change ((Interpretation.embed (Interpretation.component 2 (coeff ProducedMode.reference ProducedMode.produced))).re) = _
    rw [ProducedMode.flip_readings.1]
    norm_num [Interpretation.embed,Interpretation.component,ThreeShear.realVec,ProducedMode.tau,tau]
  refine ⟨rfl,legal,sum,weight,close,h3.2,hK,?_⟩
  rw [← entry]
  apply (Complex.abs_re_le_norm (v produced 2-center produced 2)).trans
  exact (PiLp.norm_apply_le (v produced-center produced) 2).trans hK

/-- The scalar work is the reading of the actual full projected Fourier operator. -/
theorem read_bilinear (u v : Field) (div : ∀ p, inner ℂ (freq p) (u p) = 0)
    (conv : Summable (PeriodicStability.advectTerm u v key)) :
    read (PeriodicStability.bilinear u v key) = reading u v := by
  rw [PeriodicStability.bilinear,pressure,←read_inner]
  have inn := (innerSL ℂ test).map_tsum conv
  have hs := (innerSL ℂ test).summable conv
  simp only [innerSL_apply_apply] at inn hs
  rw [inn,Complex.re_tsum hs]
  apply tsum_congr
  intro p
  change (inner ℂ test ((-Complex.I * inner ℂ (freq (key-p)) (u p)) • v (key-p))).re = _
  rw [inner_smul_right]
  exact on_fiber p _ _ (div p)

theorem instant {v : Field} (hv : squareSummable v) (he : squareSummable (v-center))
    (close : distance2 v ≤ tau^2/75) :
    tau^2/32 ≤ reading v v ∧ tau^2/10 ≤ pairReading v := by
  have base := FiniteReceiver.center_margins
  have tcast : (ProducedMode.tau : ℝ) = tau := by norm_num [ProducedMode.tau,tau]
  change _ ≤ reading center center ∧ _ ≤ pairReading center at base
  rw [tcast] at base
  have hb := EndpointConversion.reference_background
  dsimp only at hb
  rw [tcast] at hb
  have size : l2 center ≤ 123/100 := EndpointConversion.reference_l2
  have fit : 2*l2 center + distance2 v ≤ 5/2 := by
    have h := close
    norm_num [tau] at h
    linarith
  have Epos : 0 ≤ distance2 v := Real.sqrt_nonneg _
  have all := centered_difference v center hv EndpointConversion.reference_summable he
  have tag := pair_difference v center (E := distance2 v) (h := tau^2)
    (fun k => coefficient_le _ he k) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have part : 9*(1/2+2*tau^2+2*distance2 v) ≤ 5 := by
    norm_num [tau] at close ⊢
    linarith
  apply margins close base.1 base.2
  · apply all.trans
    exact mul_le_mul_of_nonneg_right (by linarith : (9/2)*(2*l2 center+distance2 v) ≤ 45/4) Epos
  · exact tag.trans (mul_le_mul_of_nonneg_right part Epos)

theorem incoming_rate {v : Field} (packet : Incoming tau v) :
    tau^2/32 ≤ reading v v ∧ tau^2/10 ≤ pairReading v := by
  have square := EndpointConversion.square_summable
  have hv : squareSummable v := by
    simpa [squareSummable] using square v (fun _ => 0) 0 (fun _ _ => rfl) packet.weightSummable
  have he := square v center 5 EndpointConversion.reference_support packet.weightSummable
  apply instant hv he
  exact packet.l2Bound.trans (by norm_num [epsilon,tau])

/-- The physical hypotheses here are the L² error balance on an existing
prefix and the exact projected mode equation. The anchored error and all
signed lower bounds are conclusions. The same trajectory occurs throughout. -/
theorem second_interval (v : ℝ → Field) {T : ℝ} (window : T ≤ duration)
    (packet : Incoming tau (v 0))
    (sq : ∀ x ∈ Icc 0 T, squareSummable (v x) ∧ squareSummable (v x-center))
    (contE : ContinuousOn (fun x => distance2 (v x)^2) (Icc 0 T))
    (energy : ∀ x ∈ Ico 0 T, ∃ D : ℝ,
      HasDerivWithinAt (fun y => distance2 (v y)^2) D (Ioi x) x ∧
      D ≤ 10*distance2 (v x)^2 + 20*distance2 (v x))
    (contQ : ContinuousOn (fun x => read (v x key)) (Icc 0 T))
    (ode : ∀ x ∈ Ico 0 T, HasDerivWithinAt (fun y => read (v y key))
      (-9*read (v x key)+read (PeriodicStability.bilinear (v x) (v x) key)) (Ici x) x)
    (solenoidal : ∀ x ∈ Ico 0 T, ∀ p, inner ℂ (freq p) (v x p) = 0)
    (conv : ∀ x ∈ Ico 0 T, Summable (PeriodicStability.advectTerm (v x) (v x) key)) :
    ∀ s ∈ Icc 0 T, s*tau^2/64 ≤ read (v s key) - Real.exp (-9*s)*read (v 0 key) ∧
      tau^2/10 ≤ pairReading (v s) := by
  classical
  choose D hd hb using energy
  let deriv x := if h : x ∈ Ico 0 T then D x h else 0
  have nonneg x : 0 ≤ distance2 (v x) := Real.sqrt_nonneg _
  have cost (s : ℝ) (hs : s ∈ Icc 0 T) : distance2 (v s) ≤ tau^2/75 := by
    have h := l2_comparison (energy := fun y => distance2 (v y)^2) (deriv := deriv)
      (window.trans (by norm_num [duration,tau])) contE
      (pow_le_pow_left₀ (nonneg 0) packet.l2Bound 2)
      (fun x hx => by simpa only [deriv,dif_pos hx] using hd x hx)
      (fun x hx => by simpa only [deriv,dif_pos hx,Real.sqrt_sq (nonneg x)] using hb x hx) s hs
    rw [Real.sqrt_sq (nonneg s)] at h
    exact h.trans (l2_margin (hs.2.trans window))
  have rates (x : ℝ) (hx : x ∈ Icc 0 T) := instant (sq x hx).1 (sq x hx).2 (cost x hx)
  intro s hs
  refine ⟨nonlinear_gain (f := fun x => reading (v x) (v x)) window contQ ?_ ?_ hs,(rates s hs).2⟩
  · intro x hx
    simpa only [read_bilinear _ _ (solenoidal x hx) (conv x hx)] using ode x hx
  · intro x hx
    exact (rates x ⟨hx.1,hx.2.le⟩).1

end
end Toromi.JoinedInteraction
