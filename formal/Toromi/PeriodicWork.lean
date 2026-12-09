import Toromi.SobolevSeries
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Toromi.PeriodicStability
open Toromi.Sobolev Complex
open scoped InnerProductSpace
noncomputable section

abbrev Coeffs := Lattice → CVec
abbrev Hilbert := lp (fun _ : Lattice => CVec) 2

def weighted (s : ℕ) (a : Coeffs) (k : Lattice) := (length k ^ s) • a k
def sizeAt (s : ℕ) (a : Coeffs) := totalSize (profile s a)
def regular (s : ℕ) (a : Coeffs) := Summable (fun k => profile s a k ^ 2)
def admissible (a : Coeffs) := a 0 = 0 ∧ (∀ p, a (-p) = conjVec (a p)) ∧
  ∀ p, inner ℂ (freq p) (a p) = 0

theorem norm_weighted (s : ℕ) (a : Coeffs) (k : Lattice) :
    ‖weighted s a k‖ = profile s a k := by
  have hk : 0 ≤ length k := norm_nonneg _
  simp [weighted, profile, norm_smul, abs_of_nonneg hk]

theorem weighted_norm {s : ℕ} {a : Coeffs} (A : Hilbert) (hA : ∀ k, A k = weighted s a k) :
    ‖A‖ = sizeAt s a := by
  have sq : ‖A‖ ^ 2 = ∑' k, ‖A k‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) A
  simpa [sizeAt, totalSize, hA, norm_weighted] using congrArg Real.sqrt sq

/-- Signed contribution of one ordered Fourier input pair in the H³ Hermitian work. -/
def term (a b e : Coeffs) (x : Lattice × Lattice) :=
  length (x.1+x.2)^6 * work x.2 (a x.1) (b x.2) (e (x.1+x.2))
def workSum (a b e : Coeffs) := ∑' x, term a b e x

private theorem work_scaled (p q : Lattice) (a b e : Coeffs) :
    length (p+q)^3 * work q (a p) (b q) (weighted 3 e (p+q)) = term a b e (p,q) := by
  change length (p+q)^3 * (-I * _ * inner ℂ (((length (p+q)^3 : ℝ) : ℂ) • e (p+q)) (b q)).re =
    length (p+q)^6 * (-I * inner ℂ (freq q) (a p) * inner ℂ (e (p+q)) (b q)).re
  have scale (r : ℝ) (x y : ℂ) :
      (x * ((starRingEnd ℂ) (r:ℂ) * y)).re = r * (x*y).re := by
    simp [mul_re, mul_im]
    ring
  rw [inner_smul_left, scale]
  ring

theorem product_work (a b e : Coeffs) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : regular 3 a) (hb : regular 4 b) (he : regular 3 e) :
    Summable (term a b e) ∧ |workSum a b e| ≤ 64 * sizeAt 3 a * sizeAt 4 b * sizeAt 3 e := by
  have ⟨h, est⟩ := product_series a b (weighted 3 e) ha0 hb0 ha hb
    (by simpa only [norm_weighted, regular] using he)
  simp only [productWork, work_scaled, Prod.mk.eta, norm_weighted] at h est
  have habs : Summable (fun x => ‖term a b e x‖) := h
  exact ⟨habs.of_norm, (norm_tsum_le_tsum_norm habs).trans est⟩

private def carry (a e : Coeffs) (x : Lattice × Lattice) :=
  length (x.1+x.2)^3 * length x.2^3 * work x.2 (a x.1) (e x.2) (e (x.1+x.2))
private def remainder (a e : Coeffs) (x : Lattice × Lattice) :=
  (length (x.1+x.2)^3 - length x.2^3) * length (x.1+x.2)^3 *
    work x.2 (a x.1) (e x.2) (e (x.1+x.2))

theorem work_swap (a e : Coeffs) (ha : admissible a) (p q : Lattice) :
    work (p+q) (a (-p)) (e (p+q)) (e q) = - work q (a p) (e q) (e (p+q)) := by
  have add : freq (p+q) = freq p + freq q := by
    ext j
    fin_cases j <;> simp [freq]
  have conj (k : Lattice) (z : CVec) :
      inner ℂ (freq k) (conjVec z) = star (inner ℂ (freq k) z) := by
    simp [PiLp.inner_apply, freq, conjVec, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]
  rw [ha.2.1 p,work,conj,add,inner_add_left,ha.2.2 p,zero_add,work]
  have flip (c d : ℂ) : (-I*star c*star d).re = -(-I*c*d).re := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have symm : inner ℂ (e q) (e (p+q)) = star (inner ℂ (e (p+q)) (e q)) :=
    (inner_conj_symm _ _).symm
  rw [symm]
  exact flip _ _

def reversePair : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun x := (-x.1, x.1+x.2)
  invFun x := (-x.1, x.1+x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

/-- The signed transport series cancels under the involution (p,q) ↦ (−p,p+q). -/
theorem transport_series (a e : Coeffs) (ha : admissible a) :
    (∑' x, carry a e x) = 0 := by
  have anti (x : Lattice × Lattice) : carry a e (reversePair x) = -carry a e x := by
    obtain ⟨p,q⟩ := x
    simp only [carry,reversePair,Equiv.coe_fn_mk,neg_add_cancel_left,work_swap a e ha]
    ring
  have h := reversePair.tsum_eq (carry a e)
  simp_rw [anti,tsum_neg] at h
  linarith

/-- Infinite Kato work of the projected advective term on a real solenoidal advector.
The extra H⁴ regularity of the transported field justifies summing the two signed pieces. -/
theorem kato_work (a e : Coeffs) (ha : admissible a) (he0 : e 0 = 0)
    (a3 : regular 3 a) (e3 : regular 3 e) (e4 : regular 4 e) :
    |workSum a e e| ≤ 96 * sizeAt 3 a * sizeAt 3 e * sizeAt 3 e := by
  have hterm := (product_work a e e ha.1 he0 a3 e4 e3).1
  obtain ⟨habs, bound⟩ := commutator_series a e e ha.1 he0 a3 e3 e3
  have rabs : Summable (fun x => ‖remainder a e x‖) := habs
  have sub (x : Lattice × Lattice) : carry a e x = term a e e x - remainder a e x := by
    unfold carry term remainder
    ring
  have hc : Summable (carry a e) := (hterm.sub rabs.of_norm).congr fun x => (sub x).symm
  have dec : term a e e = fun x => remainder a e x + carry a e x := by
    funext x
    rw [sub]
    ring
  rw [workSum, dec, rabs.of_norm.tsum_add hc, transport_series a e ha, add_zero]
  exact (norm_tsum_le_tsum_norm rabs).trans bound

end
end Toromi.PeriodicStability
