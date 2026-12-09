import Toromi.PeriodicWork
import Toromi.Handoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

namespace Toromi.PeriodicStability
open Toromi.Sobolev Complex Filter Set
open scoped Topology InnerProductSpace
noncomputable section

def advectTerm (a b : Coeffs) (k p : Lattice) : CVec :=
  (-I * inner ℂ (freq (k-p)) (a p)) • b (k-p)

def bilinear (a b : Coeffs) (k : Lattice) :=
  projection k (∑' p, advectTerm a b k p)

def converges (a b : Coeffs) := ∀ k, Summable (advectTerm a b k)

private def keySource : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- Testing the full pressure-projected convolution against the H³ error gives the signed
series of ordered input pairs. Both indices range over the whole Fourier lattice. -/
theorem coefficient_work (a b e : Coeffs) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (transverse : ∀ k, inner ℂ (freq k) (e k) = 0)
    (a3 : regular 3 a) (b4 : regular 4 b) (e3 : regular 3 e) (conv : converges a b) :
    (∑' k, (inner ℂ (weighted 3 e k) (weighted 3 (bilinear a b) k)).re) = workSum a b e := by
  have rawSum := (product_work a b e ha0 hb0 a3 b4 e3).1
  have absolute : Summable (fun x : Lattice × Lattice => term a b e (keySource x)) :=
    keySource.summable_iff.mpr rawSum
  have perKey (k : Lattice) :
      (inner ℂ (weighted 3 e k) (weighted 3 (bilinear a b) k)).re = ∑' p, term a b e (p,k-p) := by
    have ht : inner ℂ (e k) (freq k) = 0 := by
      rw [← inner_conj_symm,transverse]
      simp
    change (inner ℂ (((length k^3 : ℝ) : ℂ) • e k)
      (((length k^3 : ℝ) : ℂ) • projection k (∑' p, advectTerm a b k p))).re = _
    rw [inner_smul_left,inner_smul_right,pressure_pair k _ _ ht]
    have inn := (innerSL ℂ (e k)).map_tsum (conv k)
    simp only [innerSL_apply_apply] at inn
    rw [inn]
    have hs := (innerSL ℂ (e k)).summable (conv k)
    simp only [innerSL_apply_apply] at hs
    rw [Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_tsum hs,
      ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro p
    have key : p+(k-p) = k := by abel
    simp only [term, key, advectTerm, inner_smul_right, work]
    ring
  simp_rw [perKey]
  exact absolute.tsum_prod.symm.trans (keySource.tsum_eq (term a b e))

theorem projected_work (a b e : Coeffs) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (transverse : ∀ k, inner ℂ (freq k) (e k) = 0)
    (a3 : regular 3 a) (b4 : regular 4 b) (e3 : regular 3 e) (conv : converges a b)
    (E B : Hilbert) (hE : ∀ k, E k = weighted 3 e k)
    (hB : ∀ k, B k = weighted 3 (bilinear a b) k) :
    (inner ℂ E B).re = workSum a b e := by
  change (∑' k, inner ℂ (E k) (B k)).re = _
  rw [Complex.re_tsum (lp.summable_inner E B)]
  simpa only [hE,hB] using
    coefficient_work a b e ha0 hb0 transverse a3 b4 e3 conv

theorem frequency_gap {p : Lattice} (hp : p ≠ 0) : 1 ≤ length p := by
  have at_coord (i : Fin 3) := PiLp.norm_apply_le (vector p) i
  obtain ⟨x,y,z⟩ := p
  have nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra! h
    exact hp (by simp [h.1,h.2.1,h.2.2])
  have step (i : ℤ) (h : i ≠ 0) : (1:ℝ) ≤ ‖(i:ℝ)‖ := by
    rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |i| by have := abs_pos.mpr h; omega)
  rcases nz with h|h|h
  · exact (step x h).trans (at_coord 0)
  · exact (step y h).trans (at_coord 1)
  · exact (step z h).trans (at_coord 2)

/-- The shortest nonzero wave has Euclidean length one. -/
theorem diffusion_work (E D : Hilbert) (h0 : E 0 = 0)
    (mode : ∀ k, D k = (-(length k)^2 : ℝ) • E k) :
    (inner ℂ E D).re ≤ -‖E‖^2 := by
  have sq : ‖E‖^2 = ∑' k, ‖E k‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) E
  change (∑' k, inner ℂ (E k) (D k)).re ≤ _
  rw [sq, Complex.re_tsum (lp.summable_inner E D), ←tsum_neg]
  apply Summable.tsum_le_tsum _ ((Complex.reCLM : ℂ →L[ℝ] ℝ).summable (lp.summable_inner E D))
    (by simpa using ((lp.memℓp E).summable (by norm_num : 0 < (2 : ENNReal).toReal)).neg)
  intro k
  by_cases hk : k = 0
  · simp [hk,h0]
  · have hg := frequency_gap hk
    rw [mode]
    change (inner ℂ (E k) (((-(length k)^2 : ℝ) : ℂ) • E k)).re ≤ _
    rw [inner_smul_right, Complex.re_ofReal_mul]
    have self : (inner ℂ (E k) (E k)).re = ‖E k‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (E k)
    rw [self]
    nlinarith [mul_nonneg (show 0 ≤ length k ^ 2 - 1 by nlinarith) (sq_nonneg ‖E k‖)]

private theorem project_add (k : Lattice) (x y : CVec) :
    projection k (x+y) = projection k x + projection k y := by
  simp only [projection, inner_add_right, add_div, add_smul]
  abel

/-- Exact difference of full nonlinear vector fields. The four pointwise series must
converge so the two input slots can be expanded under the sum. -/
theorem subtract_vector_fields (v e : Coeffs) (vv : converges v v) (ve : converges v e)
    (ev : converges e v) (ee : converges e e) (k : Lattice) :
    bilinear (v+e) (v+e) k - bilinear v v k =
      bilinear v e k + bilinear e v k + bilinear e e k := by
  have expand (p : Lattice) : advectTerm (v+e) (v+e) k p =
      advectTerm v v k p + advectTerm v e k p +
      advectTerm e v k p + advectTerm e e k p := by
    simp only [advectTerm, Pi.add_apply, inner_add_right, mul_add, add_smul, smul_add]
    abel
  simp only [bilinear, expand, ((vv k).add (ve k) |>.add (ev k)).tsum_add (ee k),
    ((vv k).add (ve k)).tsum_add (ev k), (vv k).tsum_add (ve k), project_add]
  abel

/-- At one time, the actual Fourier error equation in H³. All five summands have
their coefficients specified. R is the weighted residual of the chosen reference. -/
structure ErrorEquation (v e : Coeffs) (E derivative R : Hilbert) (ν : ℝ) where
  reference_admissible : admissible v
  error_admissible : admissible e
  reference3 : regular 3 v
  reference4 : regular 4 v
  error3 : regular 3 e
  error4 : regular 4 e
  ve_converges : converges v e
  ev_converges : converges e v
  ee_converges : converges e e
  error_mode : ∀ k, E k = weighted 3 e k
  lap : Hilbert
  ve : Hilbert
  ev : Hilbert
  ee : Hilbert
  lap_mode : ∀ k, lap k = (-(length k)^2 : ℝ) • E k
  ve_mode : ∀ k, ve k = weighted 3 (bilinear v e) k
  ev_mode : ∀ k, ev k = weighted 3 (bilinear e v) k
  ee_mode : ∀ k, ee k = weighted 3 (bilinear e e) k
  equation : derivative = ν • lap + ve + ev + ee - R

def rhsBound (ν d3 d4 η x : ℝ) := -ν*x + (96*d3 + 64*d4)*x + 96*x^2 + η

theorem energy_work {v e : Coeffs} {E derivative R : Hilbert} {ν d3 d4 η : ℝ}
    (eqn : ErrorEquation v e E derivative R ν) (hν : 0 ≤ ν)
    (h3 : sizeAt 3 v ≤ d3) (h4 : sizeAt 4 v ≤ d4) (hη : ‖R‖ ≤ η) :
    (inner ℂ E derivative).re ≤ rhsBound ν d3 d4 η ‖E‖ * ‖E‖ := by
  have hE := weighted_norm E eqn.error_mode
  have h0 : E 0 = 0 := by simp [eqn.error_mode,weighted,eqn.error_admissible.1]
  have lap := mul_le_mul_of_nonneg_left (diffusion_work E eqn.lap h0 eqn.lap_mode) hν
  have ve := (le_abs_self _).trans (kato_work v e eqn.reference_admissible
    eqn.error_admissible.1 eqn.reference3 eqn.error3 eqn.error4)
  have ev := (le_abs_self _).trans (product_work e v e eqn.error_admissible.1
    eqn.reference_admissible.1 eqn.error3 eqn.reference4 eqn.error3).2
  have ee := (le_abs_self _).trans (kato_work e e eqn.error_admissible
    eqn.error_admissible.1 eqn.error3 eqn.error3 eqn.error4)
  have work_of (a b : Coeffs) (a0 : a 0 = 0) (b0 : b 0 = 0) (a3 : regular 3 a)
      (b4 : regular 4 b) (conv : converges a b) (B : Hilbert)
      (m : ∀ k, B k = weighted 3 (bilinear a b) k) :=
    projected_work a b e a0 b0 eqn.error_admissible.2.2 a3 b4 eqn.error3 conv E B eqn.error_mode m
  rw [← work_of v e eqn.reference_admissible.1 eqn.error_admissible.1 eqn.reference3 eqn.error4
      eqn.ve_converges eqn.ve eqn.ve_mode, ← hE] at ve
  rw [← work_of e v eqn.error_admissible.1 eqn.reference_admissible.1 eqn.error3 eqn.reference4
      eqn.ev_converges eqn.ev eqn.ev_mode, ← hE] at ev
  rw [← work_of e e eqn.error_admissible.1 eqn.error_admissible.1 eqn.error3 eqn.error4
      eqn.ee_converges eqn.ee eqn.ee_mode, ← hE] at ee
  have res := (neg_le_abs (inner ℂ E R).re).trans
    (((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hη (norm_nonneg _)))
  have ve' : (inner ℂ E eqn.ve).re ≤ 96*d3*‖E‖*‖E‖ := ve.trans (by gcongr)
  have ev' : (inner ℂ E eqn.ev).re ≤ 64*‖E‖*d4*‖E‖ := ev.trans (by gcongr)
  rw [eqn.equation]
  simp only [inner_sub_right,inner_add_right,inner_smul_right_eq_smul,Complex.sub_re,
    Complex.add_re,Complex.smul_re,smul_eq_mul]
  unfold rhsBound
  linarith only [lap,ve',ev',ee,res]

/-- At zero error the differential equation supplies the whole derivative. -/
theorem derivative_at_zero {v e : Coeffs} {E derivative R : Hilbert} {ν : ℝ}
    (eqn : ErrorEquation v e E derivative R ν) (hE : E = 0) : derivative = -R := by
  have e0 : e = 0 := by
    funext k
    by_cases hk : k = 0
    · simpa [hk] using eqn.error_admissible.1
    · have h := congrArg norm (eqn.error_mode k)
      rw [norm_weighted] at h
      simp only [hE, lp.coeFn_zero,Pi.zero_apply,norm_zero,profile] at h
      have hlen : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
      exact norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hlen.ne'))
  have lap : eqn.lap = 0 := by apply lp.ext; funext k; simp [eqn.lap_mode,hE]
  have ve : eqn.ve = 0 := by apply lp.ext; funext k; simp [eqn.ve_mode,e0,weighted,bilinear,projection,advectTerm]
  have ev : eqn.ev = 0 := by apply lp.ext; funext k; simp [eqn.ev_mode,e0,weighted,bilinear,projection,advectTerm]
  have ee : eqn.ee = 0 := by apply lp.ext; funext k; simp [eqn.ee_mode,e0,weighted,bilinear,projection,advectTerm]
  simp [eqn.equation,lap,ve,ev,ee]

/-- One-sided differentiability is sufficient, including at the physical starting time.
At a zero the right derivative of the norm is exactly the norm of the vector derivative. -/
theorem right_slope_at_zero {F : ℝ → Hilbert} {x : ℝ} {d : Hilbert}
    (hd : HasDerivWithinAt F d (Ici x) x) (h0 : F x = 0) :
    Tendsto (slope (fun t => ‖F t‖) x) (𝓝[>] x) (𝓝 ‖d‖) := by
  have vec := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hd.Ioi_of_Ici
  apply vec.norm.congr'
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  simp [slope_def_module, h0, norm_smul, abs_of_pos (sub_pos.mpr hy)]

/-- Dini norm slope obtained from the modewise strong error equation. At a nonzero
error the Hermitian work contributes. At equality the residual vector controls the slope. -/
theorem norm_slope {F : ℝ → Hilbert} {x : ℝ} {d R : Hilbert} {v e : Coeffs}
    {ν D3 D4 η : ℝ} (hd : HasDerivWithinAt F d (Ici x) x)
    (eqn : ErrorEquation v e (F x) d R ν) (hν : 0 ≤ ν)
    (h3 : sizeAt 3 v ≤ D3) (h4 : sizeAt 4 v ≤ D4) (hη : ‖R‖ ≤ η) :
    ∀ z > rhsBound ν D3 D4 η ‖F x‖, ∀ᶠ y in 𝓝[>] x, slope (fun t => ‖F t‖) x y < z := by
  intro z hz
  by_cases h : F x = 0
  · have lim := right_slope_at_zero hd h
    have hr := derivative_at_zero eqn h
    rw [hr,norm_neg] at lim
    apply lim.eventually_lt_const
    simp [h,rhsBound] at hz
    exact hη.trans_lt hz
  · let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
    have nh := norm_pos_iff.mpr h
    have deriv := hd.norm_sq.sqrt (pow_ne_zero 2 nh.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at deriv
    have ds : HasDerivWithinAt (fun y => ‖F y‖) ((inner ℂ (F x) d).re / ‖F x‖) (Ici x) x := by
      convert deriv using 1
      change (inner ℂ (F x) d).re / ‖F x‖ =
        2 * (inner ℂ (F x) d).re / (2 * ‖F x‖)
      ring
    have slopeLimit := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp ds.Ioi_of_Ici
    apply slopeLimit.eventually_lt_const
    exact ((div_le_iff₀ nh).mpr (energy_work eqn hν h3 h4 hη)).trans_lt hz

/-- Prefix comparison and the finite maximal-time alternative give the closed certified
interval. The alternative is a hypothesis about the *same* maximal solution, and is only
used after the error on every shorter interval has been bounded. -/
theorem beyond_finite_maximum {U V : ℝ → Hilbert} {a T Tmax D3 D4 η initial speed : ℝ}
    (nonneg_speed : 0 ≤ speed)
    (cont : ContinuousOn (fun t => ‖U t - V t‖) (Ico a Tmax))
    (init : ‖U a - V a‖ ≤ initial)
    (slopeOn : ∀ x ∈ Ico a Tmax, x < T → ∀ z > Toromi.Handoff.growth D3 D4 η ‖U x - V x‖,
      ∀ᶠ y in 𝓝[>] x, slope (fun t => ‖U t - V t‖) x y < z)
    (budget : ∀ x ∈ Ico a T, Toromi.Handoff.growth D3 D4 η (initial+speed*(x-a)) < speed)
    (refBound : ∀ t ∈ Ico a Tmax, t < T → ‖V t‖ ≤ D3)
    (alternative : ∀ C : ℝ, ∃ t ∈ Ico a Tmax, C < ‖U t‖) :
    T < Tmax ∧ ∀ t ∈ Icc a T, ‖U t - V t‖ ≤ initial+speed*(t-a) := by
  have prefixBound (t : ℝ) (ht : t ∈ Icc a T) (hmax : t < Tmax) :
      ‖U t - V t‖ ≤ initial+speed*(t-a) := by
    apply Toromi.Handoff.comparison (a := a) (b := t) (d3 := D3) (d4 := D4) (eta := η) _ init _ _
      t ⟨ht.1,le_rfl⟩
    · exact cont.mono (fun z hz => ⟨hz.1,hz.2.trans_lt hmax⟩)
    · intro x hx z hz
      exact (slopeOn x ⟨hx.1,hx.2.trans hmax⟩ (hx.2.trans_le ht.2) z hz).frequently
    · intro x hx
      exact budget x ⟨hx.1,hx.2.trans_le ht.2⟩
  have lasts : T < Tmax := by
    by_contra! early
    obtain ⟨t,ht,large⟩ := alternative (D3 + initial + speed*(T-a))
    have time := ht.2.le.trans early
    have error := prefixBound t ⟨ht.1,time⟩ ht.2
    have ref := refBound t ht (ht.2.trans_le early)
    have tri := norm_add_le (U t - V t) (V t)
    rw [sub_add_cancel] at tri
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right time a) nonneg_speed]
  exact ⟨lasts,fun t ht => prefixBound t ht (ht.2.trans_lt lasts)⟩

/-- On a common compact prefix the zero-residual estimate identifies two solutions
with the same incoming value. M bounds their continuous difference on the prefix. -/
theorem restart_agrees {U V : ℝ → Hilbert} {a b D3 D4 M : ℝ}
    (cont : ContinuousOn (fun t => ‖U t - V t‖) (Icc a b)) (init : U a = V a)
    (bound : ∀ t ∈ Ico a b, ‖U t - V t‖ ≤ M)
    (right : ∀ t ∈ Ico a b, ∀ z > rhsBound 1 D3 D4 0 ‖U t - V t‖,
      ∀ᶠ y in 𝓝[>] t, slope (fun s => ‖U s - V s‖) t y < z) :
    ∀ t ∈ Icc a b, U t = V t := by
  have gr := le_gronwallBound_of_liminf_deriv_right_le
    (K := 96*D3+64*D4+96*M) (δ := 0) (ε := 0) cont
    (f' := fun t => rhsBound 1 D3 D4 0 ‖U t - V t‖)
    (fun t ht z hz => (right t ht z hz).frequently) (by simp [init]) (by
      intro t ht
      have h := mul_le_mul_of_nonneg_right (bound t ht) (norm_nonneg (U t-V t))
      unfold rhsBound
      linarith [norm_nonneg (U t-V t)])
  intro t ht
  have zero := gr t ht
  rw [gronwallBound_ε0_δ0] at zero
  exact sub_eq_zero.mp (norm_le_zero_iff.mp zero)

end
end Toromi.PeriodicStability
