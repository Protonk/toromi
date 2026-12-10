import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

namespace Toromi.Lifetime.Approximation
open Polynomial Set
noncomputable section

def realPoly (p : Polynomial ℚ) : Polynomial ℝ := p.map (algebraMap ℚ ℝ)

private theorem near_rat (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ q : ℚ, |(q:ℝ)-x| < δ := by
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (show x-δ < x+δ by linarith)
  exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

private theorem rationalize (H : ℝ) (p : Polynomial ℝ) :
    ∀ ε > 0, ∃ q : Polynomial ℚ, ∀ t ∈ Icc 0 H, |(realPoly q).eval t - p.eval t| < ε := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    intro ε hε
    obtain ⟨a,ha⟩ := hp (ε/2) (by positivity)
    obtain ⟨b,hb⟩ := hr (ε/2) (by positivity)
    refine ⟨a+b,fun t ht => ?_⟩
    rw [realPoly,Polynomial.map_add,eval_add,eval_add,add_sub_add_comm]
    exact (abs_add_le ..).trans_lt ((add_lt_add (ha t ht) (hb t ht)).trans_eq (by ring))
  | monomial n c =>
    intro ε hε
    let M := |H|^n + 1
    have pos : 0 < M := by dsimp [M]; positivity
    obtain ⟨a,ha⟩ := near_rat c (div_pos hε pos)
    refine ⟨monomial n a,fun t ht => ?_⟩
    simp only [realPoly,map_monomial,eval_monomial,←sub_mul,abs_mul,abs_pow]
    have bound : |t|^n ≤ M := by
      dsimp [M]; rw [abs_of_nonneg ht.1,abs_of_nonneg (ht.1.trans ht.2)]
      linarith [pow_le_pow_left₀ ht.1 ht.2 n]
    exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_lt ((lt_div_iff₀ pos).mp ha)

theorem rational_weierstrass {f : ℝ → ℝ} {H ε : ℝ} (hf : ContinuousOn f (Icc 0 H)) (hε : 0 < ε) :
    ∃ p : Polynomial ℚ, ∀ t ∈ Icc 0 H, |(realPoly p).eval t - f t| < ε := by
  obtain ⟨a,ha⟩ := exists_polynomial_near_of_continuousOn 0 H f hf (ε/2) (by positivity)
  obtain ⟨p,hp⟩ := rationalize H a (ε/2) (by positivity)
  refine ⟨p,fun t ht => ?_⟩
  exact (abs_sub_le _ (a.eval t) _).trans_lt (by linarith [ha t ht,hp t ht])

private theorem primitive (p : Polynomial ℚ) : ∃ q : Polynomial ℚ, q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨a,ha,a0⟩ := hp
    obtain ⟨b,hb,b0⟩ := hr
    exact ⟨a+b,by simp [ha,hb],by simp [a0,b0]⟩
  | monomial n c =>
    refine ⟨monomial (n+1) (c / (n+1)),?_,by simp⟩
    rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]

/-- Simultaneous uniform rational approximation of a function and its supplied
right derivative on a compact prefix. The polynomial uses physical time. -/
theorem rational_c1 {f d : ℝ → ℝ} {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε)
    (cf : ContinuousOn f (Icc 0 H)) (cd : ContinuousOn d (Icc 0 H))
    (diff : ∀ t ∈ Ico 0 H, HasDerivWithinAt f (d t) (Ici t) t) :
    ∃ p : Polynomial ℚ, ∀ t ∈ Icc 0 H,
      |(realPoly p).eval t - f t| < ε ∧ |(realPoly p.derivative).eval t - d t| < ε := by
  let δ := ε/(2*(H+1))
  have scale : 0 < 2*(H+1) := by linarith
  have pos : 0 < δ := div_pos hε scale
  have price : δ * (2*(H+1)) = ε := div_mul_cancel₀ _ scale.ne'
  obtain ⟨a,ha⟩ := rational_weierstrass cd pos
  obtain ⟨q,hq,q0⟩ := primitive a
  obtain ⟨z,hz⟩ := near_rat (f 0) (show 0 < ε/2 by positivity)
  let p := q+C z
  have dp : p.derivative = a := by simp [p,hq]
  have p0 : (realPoly p).eval 0 = z := by
    have c0 : q.coeff 0 = 0 := (q.coeff_zero_eq_eval_zero).trans q0
    simp only [realPoly,p,Polynomial.map_add,eval_add,←coeff_zero_eq_eval_zero,coeff_map,coeff_C_zero,c0,map_zero,zero_add]
    rfl
  let F := fun t => (realPoly p).eval t - f t
  have dd (t : ℝ) (ht : t ∈ Ico 0 H) :
      HasDerivWithinAt F ((realPoly a).eval t - d t) (Ici t) t := by
    apply HasDerivWithinAt.sub _ (diff t ht)
    have der := ((realPoly p).hasDerivAt t).hasDerivWithinAt (s := Ici t)
    simpa [realPoly,derivative_map,dp] using der
  refine ⟨p,fun t ht => ?_⟩
  have est := norm_image_sub_le_of_norm_deriv_right_le_segment
    ((realPoly p).continuous.continuousOn.sub cf) dd
    (fun r hr => (ha r ⟨hr.1,hr.2.le⟩).le) t ht
  change |F t - F 0| ≤ δ * (t-0) at est
  have hzero : |F 0| < ε/2 := by simpa only [F,p0] using hz
  have hval := abs_sub_le (F t) (F 0) 0
  simp only [sub_zero] at hval est
  refine ⟨?_,?_⟩
  · change |F t| < ε
    nlinarith only [price,pos,hval,hzero,est,mul_le_mul_of_nonneg_left ht.2 pos.le]
  · rw [dp]
    exact (ha t ht).trans_le (by nlinarith only [price,pos,mul_nonneg pos.le hH])
end
end Toromi.Lifetime.Approximation
