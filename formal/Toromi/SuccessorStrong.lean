import Toromi.FiniteEvolution
import Toromi.SuccessorBudget
import Toromi.StrongFourier

namespace Toromi.SuccessorStrong
open Sobolev PeriodicStability SuccessorBudget Set
open scoped Topology InnerProductSpace
noncomputable section

def center := EndpointConversion.coefficients ProducedMode.reference
def residual := EndpointConversion.coefficients (ProducedMode.constantResidual ProducedMode.reference)
def centerH := pack 3 center (EndpointConversion.finite_square_summable 3 _)
def residualH := pack 3 residual (EndpointConversion.finite_square_summable 3 _)
theorem center_mode (k : Lattice) : centerH k = weighted 3 center k := rfl
theorem residual_mode (k : Lattice) : residualH k = weighted 3 residual k := rfl

/-- One actual Fourier trajectory in H³. The differential equation is imposed at
every frequency, and its higher spatial regularity is asserted at this time only. -/
structure ExactAt (u : ℝ → Coeffs) (U : ℝ → Hilbert) (t : ℝ) where
  legal : admissible (u t)
  spatial : regular 5 (u t)
  mode : ∀ k, U t k = weighted 3 (u t) k
  du : Hilbert
  right : HasDerivWithinAt U du (Ici t) t
  equation : ∀ k, du k = weighted 3 (vectorField 1 (u t)) k

theorem admissible_sub {a b : Coeffs} (ha : admissible a) (hb : admissible b) :
    admissible (a-b) := by
  refine ⟨by simp [ha.1,hb.1],?_,?_⟩
  · intro k
    simp only [Pi.sub_apply,ha.2.1,hb.2.1]
    ext j
    simp [conjVec]
  · intro k
    simp [inner_sub_right,ha.2.2,hb.2.2]

theorem regular_sub {s : ℕ} {a b : Coeffs} (ha : regular s a) (hb : regular s b) :
    regular s (a-b) := by
  let X := pack s a ha
  let Y := pack s b hb
  have m (k : Lattice) : (X-Y) k = weighted s (a-b) k := by
    change weighted s a k - weighted s b k = _
    simp [weighted,smul_sub]
  have h := (lp.memℓp (X-Y)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,m,norm_weighted,regular] using h

theorem residual_zero : residual 0 = 0 := by
  have legal : admissible center := FiniteEvolution.reference_admissible
  have ad (p : Lattice) : advectTerm center center 0 p = 0 := by
    have neg : freq (-p) = -freq p := by ext j; fin_cases j <;> simp [freq]
    simp only [advectTerm,zero_sub,neg,inner_neg_left,legal.2.2 p]
    simp
  rw [show residual 0 = -vectorField 1 center 0 from FiniteEvolution.residual _ _]
  simp [vectorField,PeriodicStability.laplacian,bilinear,projection,ad,legal.1]

theorem error_mode {u : ℝ → Coeffs} {U : ℝ → Hilbert} {t : ℝ}
    (s : ExactAt u U t) (k : Lattice) : (U t - centerH) k = weighted 3 (u t - center) k := by
  change U t k-centerH k = _
  rw [s.mode,center_mode]
  simp [weighted,smul_sub]

theorem error_norm {u : ℝ → Coeffs} {U : ℝ → Hilbert} {t : ℝ}
    (s : ExactAt u U t) : ‖U t-centerH‖ = sizeAt 3 (u t-center) :=
  weighted_norm _ (error_mode s)

def constantStrongPair {u : ℝ → Coeffs} {U : ℝ → Hilbert} {t : ℝ} (s : ExactAt u U t) :
    StrongPairAt U (fun _ => centerH) t 1 where
  ref := center
  err := u t - center
  ref_admissible := FiniteEvolution.reference_admissible
  err_admissible := admissible_sub s.legal FiniteEvolution.reference_admissible
  ref5 := EndpointConversion.finite_square_summable 5 _
  err5 := regular_sub s.spatial (EndpointConversion.finite_square_summable 5 _)
  exact_mode k := by rw [add_sub_cancel]; exact s.mode k
  reference_mode := center_mode
  du := s.du
  dv := 0
  residual := residualH
  du_right := s.right
  dv_right := (hasDerivAt_const t centerH).hasDerivWithinAt
  exact_equation k := by rw [add_sub_cancel]; exact s.equation k
  reference_equation k := by
    have h : residual k = -vectorField 1 center k := FiniteEvolution.residual _ _
    simp [residual_mode,weighted,h]

theorem estimates :
    sizeAt 3 center ≤ 11 ∧ sizeAt 4 center ≤ 19 ∧ ‖residualH‖ ≤ 124 := by
  obtain ⟨_,_,v3,v4,res⟩ := EndpointConversion.reference_estimates
  exact ⟨v3,v4,(weighted_norm residualH residual_mode).trans_le res⟩

private theorem budget {a T x : ℝ} (start : 0 ≤ a) (window : a+T ≤ 2*tau) (ht : x ∈ Ico 0 T) :
    Handoff.growth 11 19 124 (h3Radius a + 512*(x-0)) < 512 := by
  have h := h3_majorant (s := a+x) ⟨add_nonneg start ht.1,by linarith [ht.2]⟩
  rwa [show h3Radius a + 512*(x-0) = h3Radius (a+x) by unfold h3Radius; ring]

/-- The specified paid radius propagates on a prefix of the same exact trajectory.
The offset a accounts for any already-spent part of the budget. -/
theorem prefix_bound {u : ℝ → Coeffs} {U : ℝ → Hilbert} {a T : ℝ}
    (start : 0 ≤ a) (window : a+T ≤ 2*tau) (cont : ContinuousOn U (Icc 0 T))
    (init : ‖U 0-centerH‖ ≤ h3Radius a) (s : ∀ t ∈ Ico 0 T, ExactAt u U t) :
    ∀ t ∈ Icc 0 T, ‖U t-centerH‖ ≤ h3Radius (a+t) := by
  have hx := strong_prefix (U := U) (V := fun _ => centerH) (D3 := 11) (D4 := 19) (η := 124)
    ((cont.sub continuousOn_const).norm) init (fun t ht => constantStrongPair (s t ht))
    (fun _ _ => estimates) (fun _ ht => budget start window ht)
  intro t ht
  exact (hx t ht).trans_eq (by unfold h3Radius; ring)

/-- A finite maximal solution cannot stop before the claimed closed endpoint.
The only domain hypothesis concerns the usual blow-up alternative for that maximal solution. -/
theorem finite_lifespan {u : ℝ → Coeffs} {U : ℝ → Hilbert} {a T Tmax : ℝ}
    (start : 0 ≤ a) (window : a+T ≤ 2*tau) (cont : ContinuousOn U (Ico 0 Tmax))
    (init : ‖U 0-centerH‖ ≤ h3Radius a)
    (s : ∀ t ∈ Ico 0 Tmax, t < T → ExactAt u U t)
    (alternative : ∀ C : ℝ, ∃ t ∈ Ico 0 Tmax, C < ‖U t‖) :
    T < Tmax ∧ ∀ t ∈ Icc 0 T, ‖U t-centerH‖ ≤ h3Radius (a+t) := by
  have hx := strong_certified_interval (U := U) (V := fun _ => centerH)
    (speed := 512) (D3 := 11) (D4 := 19) (η := 124) (by norm_num)
    ((cont.sub continuousOn_const).norm) init (fun t ht hT => constantStrongPair (s t ht hT))
    (fun _ _ _ => estimates) (fun _ ht => budget start window ht) alternative
  exact ⟨hx.1,fun t ht => (hx.2 t ht).trans_eq (by unfold h3Radius; ring)⟩

end
end Toromi.SuccessorStrong
