import Toromi.PeriodicStability

namespace Toromi.PeriodicStability
open Toromi.Sobolev Complex Set
open scoped Topology InnerProductSpace
noncomputable section

private theorem freq_size (k : Lattice) : ‖freq k‖ = length k := by
  simp [length,EuclideanSpace.norm_eq,vector,freq,Fin.sum_univ_three,Complex.norm_intCast]

theorem lower_order {a : Coeffs} (a0 : a 0 = 0) {s n : ℕ} (sn : s ≤ n) (hn : regular n a) :
    regular s a := by
  apply Summable.of_nonneg_of_le (fun k => sq_nonneg _) _ hn
  intro k
  by_cases hk : k=0
  · simp [hk,profile,a0]
  · have h : length k ^ s ≤ length k ^ n := pow_le_pow_right₀ (frequency_gap hk) sn
    unfold profile
    gcongr
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

/-- Convergence of each complete vector convolution follows from square summability
of the advector and one derivative of the transported field. -/
theorem convolution_converges {a b : Coeffs} (a0 : regular 0 a) (b1 : regular 1 b) :
    converges a b := by
  intro k
  have a2 : Summable (fun p => ‖a p‖^2) := by simpa [regular,profile] using a0
  have b2 : Summable (fun p => (length (k-p)*‖b (k-p)‖)^2) := by
    simpa only [Function.comp_def,Equiv.subLeft_apply,profile,pow_one] using
      (Equiv.subLeft k).summable_iff.mpr b1
  apply Summable.of_norm_bounded (a2.add b2)
  intro p
  simp only [advectTerm,norm_smul,norm_mul,norm_neg,norm_I,one_mul]
  have h := norm_inner_le_norm (𝕜 := ℂ) (freq (k-p)) (a p)
  rw [freq_size] at h
  have d := mul_le_mul_of_nonneg_right h (norm_nonneg (b (k-p)))
  nlinarith [sq_nonneg (‖a p‖-length (k-p)*‖b (k-p)‖),sq_nonneg ‖a p‖,
    sq_nonneg (length (k-p)*‖b (k-p)‖)]

theorem projected_transverse (k : Lattice) (w : CVec) : inner ℂ (freq k) (projection k w) = 0 := by
  by_cases hk : k=0
  · subst k
    have zero : freq 0 = 0 := by ext j; fin_cases j <;> simp [freq]
    simp [zero]
  · have hk' : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
    have freqSq : inner ℂ (freq k) (freq k) = (length k : ℂ)^2 := by
      rw [inner_self_eq_norm_sq_to_K,freq_size]
      rfl
    rw [projection, inner_sub_right,inner_smul_right,freqSq]
    have hn : (length k : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
    field_simp
    ring

/-- The product has H³ coefficients without positing square summability of its output.
Test on each finite output patch against its own projected Fourier coefficients. -/
theorem bilinear_regular {a b : Coeffs} (a0 : a 0 = 0) (b0 : b 0 = 0)
    (a3 : regular 3 a) (b4 : regular 4 b) : regular 3 (bilinear a b) := by
  classical
  have con := convolution_converges (lower_order a0 (by decide : 0 ≤ 3) a3)
    (lower_order b0 (by decide : 1 ≤ 4) b4)
  let C := 64*sizeAt 3 a*sizeAt 4 b
  apply summable_of_sum_le (c := C^2) (fun k => sq_nonneg _)
  intro S
  let e : Coeffs := fun k => if k ∈ S then bilinear a b k else 0
  have e0 : ∀ k ∉ S, profile 3 e k = 0 := fun k hk => by simp [profile,e,hk]
  have sizeSum : (∑' k, profile 3 e k ^ 2) = ∑ k ∈ S, profile 3 (bilinear a b) k ^ 2 := by
    rw [tsum_eq_sum (fun k hk => by rw [e0 k hk]; norm_num)]
    apply Finset.sum_congr rfl
    intro k hk
    simp [profile,e,hk]
  have tr (k : Lattice) : inner ℂ (freq k) (e k) = 0 := by
    by_cases hk : k ∈ S
    · simpa only [e,if_pos hk,bilinear] using projected_transverse k (∑' p, advectTerm a b k p)
    · simp [e,hk]
  have he : regular 3 e := summable_of_ne_finset_zero (s := S) (fun k hk => by
    simp [e0 k hk])
  have test := coefficient_work a b e a0 b0 tr a3 b4 he con
  have self (k : Lattice) :
      (inner ℂ (weighted 3 e k) (weighted 3 (bilinear a b) k)).re = profile 3 e k ^ 2 := by
    by_cases hk : k ∈ S
    · have v : weighted 3 (bilinear a b) k = weighted 3 e k := by simp [weighted,e,hk]
      rw [v, ← norm_weighted]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (weighted 3 e k)
    · simp [weighted,e,hk,profile]
  simp_rw [self] at test
  have h := (le_abs_self _).trans (product_work a b e a0 b0 a3 b4 he).2
  rw [← test, sizeSum] at h
  change _ ≤ C * Real.sqrt (∑' k, profile 3 e k ^ 2) at h
  rw [sizeSum] at h
  let A := ∑ k ∈ S, profile 3 (bilinear a b) k ^ 2
  have Apos : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change A ≤ C * Real.sqrt A at h
  have sqA := Real.sq_sqrt Apos
  by_cases hz : Real.sqrt A = 0
  · nlinarith [sq_nonneg C]
  · have pos := (Real.sqrt_nonneg A).lt_of_ne' hz
    have small : Real.sqrt A ≤ C := (mul_le_mul_iff_left₀ pos).mp (by nlinarith)
    exact (show A = (Real.sqrt A)^2 from sqA.symm).trans_le (by gcongr)

def pack (s : ℕ) (a : Coeffs) (h : regular s a) : Hilbert :=
  ⟨weighted s a, memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_weighted,regular]
    using h)⟩

def laplacian (a : Coeffs) (k : Lattice) := (-(length k)^2 : ℝ) • a k

private theorem laplacian_regular {a : Coeffs} (ha : regular 5 a) : regular 3 (laplacian a) := by
  apply ha.congr
  intro k
  have hlen : 0 ≤ length k := norm_nonneg _
  simp [profile,laplacian,norm_smul,abs_of_nonneg hlen]
  ring

/-- The full projected autonomous Fourier vector field at every key. -/
def vectorField (ν : ℝ) (a : Coeffs) (k : Lattice) :=
  ν • laplacian a k + bilinear a a k

/-- Strong periodic solution and reference, given in normalized Fourier coordinates at
one physical time. The derivative of the exact field has no forcing term. Time derivatives
live in homogeneous H³, represented isometrically by the weighted lattice Hilbert space. -/
structure StrongPairAt (U V : ℝ → Hilbert) (x ν : ℝ) where
  ref : Coeffs
  err : Coeffs
  ref_admissible : admissible ref
  err_admissible : admissible err
  ref5 : regular 5 ref
  err5 : regular 5 err
  exact_mode : ∀ k, U x k = weighted 3 (ref+err) k
  reference_mode : ∀ k, V x k = weighted 3 ref k
  du : Hilbert
  dv : Hilbert
  residual : Hilbert
  du_right : HasDerivWithinAt U du (Ici x) x
  dv_right : HasDerivWithinAt V dv (Ici x) x
  exact_equation : ∀ k, du k = weighted 3 (vectorField ν (ref+err)) k
  reference_equation : ∀ k, dv k = weighted 3 (vectorField ν ref) k + residual k

def StrongPairAt.errorEquation {U V : ℝ → Hilbert} {x ν : ℝ} (s : StrongPairAt U V x ν) :
    ErrorEquation s.ref s.err (U x - V x) (s.du - s.dv) s.residual ν := by
  have v3 := lower_order s.ref_admissible.1 (by decide : 3 ≤ 5) s.ref5
  have v4 := lower_order s.ref_admissible.1 (by decide : 4 ≤ 5) s.ref5
  have e3 := lower_order s.err_admissible.1 (by decide : 3 ≤ 5) s.err5
  have e4 := lower_order s.err_admissible.1 (by decide : 4 ≤ 5) s.err5
  have v0 := lower_order s.ref_admissible.1 (by decide : 0 ≤ 5) s.ref5
  have v1 := lower_order s.ref_admissible.1 (by decide : 1 ≤ 5) s.ref5
  have e0 := lower_order s.err_admissible.1 (by decide : 0 ≤ 5) s.err5
  have e1 := lower_order s.err_admissible.1 (by decide : 1 ≤ 5) s.err5
  have ve := convolution_converges v0 e1
  have ev := convolution_converges e0 v1
  have ee := convolution_converges e0 e1
  have err_mode (k : Lattice) : (U x - V x) k = weighted 3 s.err k := by
    change U x k - V x k = _
    simp [s.exact_mode,s.reference_mode,weighted,smul_add]
  refine {
    reference_admissible := s.ref_admissible, error_admissible := s.err_admissible
    reference3 := v3, reference4 := v4, error3 := e3, error4 := e4
    ve_converges := ve, ev_converges := ev, ee_converges := ee
    error_mode := err_mode
    lap := pack 3 _ (laplacian_regular s.err5)
    ve := pack 3 _ (bilinear_regular s.ref_admissible.1 s.err_admissible.1 v3 e4)
    ev := pack 3 _ (bilinear_regular s.err_admissible.1 s.ref_admissible.1 e3 v4)
    ee := pack 3 _ (bilinear_regular s.err_admissible.1 s.err_admissible.1 e3 e4)
    lap_mode := ?_
    ve_mode := fun _ => rfl, ev_mode := fun _ => rfl, ee_mode := fun _ => rfl
    equation := ?_ }
  · intro k
    rw [err_mode]
    change length k^3 • ((-(length k)^2 : ℝ) • s.err k) =
      (-(length k)^2 : ℝ) • (length k^3 • s.err k)
    rw [smul_comm]
  · apply lp.ext
    funext k
    change s.du k - s.dv k = ν • weighted 3 (laplacian s.err) k +
      weighted 3 (bilinear s.ref s.err) k + weighted 3 (bilinear s.err s.ref) k +
      weighted 3 (bilinear s.err s.err) k - s.residual k
    have split := sub_eq_iff_eq_add.mp
      (subtract_vector_fields s.ref s.err (convolution_converges v0 v1) ve ev ee k)
    rw [s.exact_equation,s.reference_equation]
    simp only [weighted,vectorField,laplacian,split,Pi.add_apply,smul_add]
    rw [smul_comm (length k^3) ν,smul_comm (length k^3) ν]
    abel

theorem strong_norm_slope {U V : ℝ → Hilbert} {x ν D3 D4 η : ℝ}
    (s : StrongPairAt U V x ν) (hν : 0 ≤ ν)
    (h3 : sizeAt 3 s.ref ≤ D3) (h4 : sizeAt 4 s.ref ≤ D4) (hη : ‖s.residual‖ ≤ η) :
    ∀ z > rhsBound ν D3 D4 η ‖U x - V x‖,
      ∀ᶠ y in 𝓝[>] x, slope (fun t => ‖U t - V t‖) x y < z :=
  norm_slope (F := fun t => U t - V t) (d := s.du - s.dv) (v := s.ref) (e := s.err)
    (R := s.residual) (ν := ν) (x := x) (s.du_right.fun_sub s.dv_right) s.errorEquation hν h3 h4 hη

/-- Control of one existing prefix from strong Fourier equations throughout it. -/
theorem strong_prefix {U V : ℝ → Hilbert} {a b D3 D4 η initial speed : ℝ}
    (cont : ContinuousOn (fun t => ‖U t - V t‖) (Icc a b))
    (init : ‖U a - V a‖ ≤ initial)
    (s : ∀ t ∈ Ico a b, StrongPairAt U V t 1)
    (estimators : ∀ t (ht : t ∈ Ico a b), sizeAt 3 (s t ht).ref ≤ D3 ∧
      sizeAt 4 (s t ht).ref ≤ D4 ∧ ‖(s t ht).residual‖ ≤ η)
    (budget : ∀ t ∈ Ico a b, Toromi.Handoff.growth D3 D4 η (initial+speed*(t-a)) < speed) :
    ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ initial+speed*(t-a) := by
  apply Toromi.Handoff.comparison cont init _ budget
  intro t ht z hz
  obtain ⟨v3,v4,r⟩ := estimators t ht
  have slope := strong_norm_slope (s t ht) (by norm_num) v3 v4 r z
  exact (slope (by simpa [rhsBound,Toromi.Handoff.growth] using hz)).frequently

/-- A finite maximal endpoint with the strong-IVP blow-up alternative lies strictly
beyond the certified end, including when the proposed endpoint equals it. -/
theorem strong_certified_interval {U V : ℝ → Hilbert} {a T Tmax D3 D4 η initial speed : ℝ}
    (nonneg_speed : 0 ≤ speed)
    (cont : ContinuousOn (fun t => ‖U t - V t‖) (Ico a Tmax))
    (init : ‖U a - V a‖ ≤ initial)
    (s : ∀ t ∈ Ico a Tmax, t < T → StrongPairAt U V t 1)
    (estimators : ∀ t (ht : t ∈ Ico a Tmax) (hT : t < T), sizeAt 3 (s t ht hT).ref ≤ D3 ∧
      sizeAt 4 (s t ht hT).ref ≤ D4 ∧ ‖(s t ht hT).residual‖ ≤ η)
    (budget : ∀ t ∈ Ico a T, Toromi.Handoff.growth D3 D4 η (initial+speed*(t-a)) < speed)
    (alternative : ∀ C : ℝ, ∃ t ∈ Ico a Tmax, C < ‖U t‖) :
    T < Tmax ∧ ∀ t ∈ Icc a T, ‖U t - V t‖ ≤ initial+speed*(t-a) := by
  apply beyond_finite_maximum nonneg_speed cont init _ budget _ alternative
  · intro t ht hT z hz
    obtain ⟨v3,v4,r⟩ := estimators t ht hT
    exact strong_norm_slope (s t ht hT) (by norm_num) v3 v4 r z
      (by simpa [rhsBound,Toromi.Handoff.growth] using hz)
  · intro t ht hT
    exact (weighted_norm (V t) (s t ht hT).reference_mode).trans_le (estimators t ht hT).1

/-- Two strong solutions through one incoming state agree on their overlap. D3, D4
and M are any uniform bounds for the reference and the error on this compact prefix. -/
theorem strong_restart_unique {U V : ℝ → Hilbert} {a b D3 D4 M : ℝ}
    (cont : ContinuousOn (fun t => ‖U t - V t‖) (Icc a b)) (init : U a = V a)
    (bound : ∀ t ∈ Ico a b, ‖U t - V t‖ ≤ M)
    (s : ∀ t ∈ Ico a b, StrongPairAt U V t 1)
    (bounds : ∀ t (ht : t ∈ Ico a b), sizeAt 3 (s t ht).ref ≤ D3 ∧
      sizeAt 4 (s t ht).ref ≤ D4 ∧ (s t ht).residual = 0) :
    ∀ t ∈ Icc a b, U t = V t := by
  apply restart_agrees cont init bound
  intro t ht
  obtain ⟨v3,v4,zero⟩ := bounds t ht
  exact strong_norm_slope (s t ht) (by norm_num) v3 v4 (by simp [zero])

end
end Toromi.PeriodicStability
