import Toromi.Sobolev
import Mathlib.Analysis.Complex.Norm

namespace Toromi.Sobolev
open Finset Complex
open scoped InnerProductSpace
noncomputable section

abbrev CVec := EuclideanSpace ℂ (Fin 3)
def freq (p : Lattice) : CVec := WithLp.toLp 2 ![(p.1:ℂ), (p.2.1:ℂ), (p.2.2:ℂ)]
def conjVec (z : CVec) : CVec := WithLp.toLp 2 (fun j => star (z j))

private theorem freq_norm (p : Lattice) : ‖freq p‖ = length p := by
  simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]

private theorem freq_add (p q : Lattice) : freq (p+q) = freq p + freq q := by
  ext i
  fin_cases i <;> simp [freq]

/-- Real trilinear work at one ordered pair, tested against a complex Fourier vector.
For transverse receivers the pressure term is orthogonal to the test. -/
def work (q : Lattice) (u v test : CVec) :=
  (-I * inner ℂ (freq q) u * inner ℂ test v).re

theorem work_bound (q : Lattice) (u v test : CVec) :
    |work q u v test| ≤ length q * ‖u‖ * ‖v‖ * ‖test‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, norm_neg,Complex.norm_I,one_mul]
  calc _ ≤ (‖freq q‖*‖u‖)*(‖test‖*‖v‖) :=
        mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
       _ = _ := by rw [freq_norm]; ring

private theorem real_freq (p : Lattice) (u : CVec) :
    inner ℂ (freq p) (conjVec u) = star (inner ℂ (freq p) u) := by
  simp [PiLp.inner_apply, freq, conjVec, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

private theorem swap_work (p q : Lattice) (u v w : CVec) (div : inner ℂ (freq p) u = 0) :
    work (p+q) (conjVec u) w v = - work q u v w := by
  rw [work,real_freq,freq_add,inner_add_left,div,zero_add,work]
  have e : inner ℂ v w = star (inner ℂ w v) := (inner_conj_symm _ _).symm
  rw [e]
  have flip (a b : ℂ) : (-I*star a*star b).re = -(-I*a*b).re := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  exact flip _ _

/-- Exact cancellation of transport for the H³-weighted test. The finite sum is over
both test wavevectors. The advector at their difference may have arbitrary support. -/
theorem transport_cancels (S : Finset Lattice) (u v : Lattice → CVec)
    (realU : ∀ p, u (-p) = conjVec (u p)) (div : ∀ p, inner ℂ (freq p) (u p) = 0) :
    (∑ q ∈ S, ∑ k ∈ S, length k^3 * length q^3 * work q (u (k-q)) (v q) (v k)) = 0 := by
  let term (q k : Lattice) := length k^3 * length q^3 * work q (u (k-q)) (v q) (v k)
  have anti q k : term k q = - term q k := by
    have h := swap_work (k-q) q (u (k-q)) (v q) (v k) (div _)
    rw [sub_add_cancel] at h
    dsimp [term]
    rw [show q-k = -(k-q) by abel,realU,h]
    ring
  change (∑ q ∈ S, ∑ k ∈ S, term q k) = 0
  have symmetry : (∑ q ∈ S, ∑ k ∈ S, term q k) = -(∑ q ∈ S, ∑ k ∈ S, term q k) := by
    calc _ = ∑ k ∈ S, ∑ q ∈ S, term q k := sum_comm
         _ = _ := by
           rw [← sum_neg_distrib]
           apply sum_congr rfl
           intro q _
           rw [← sum_neg_distrib]
           exact sum_congr rfl (fun k _ => anti q k)
  linarith

def profile (s : ℕ) (u : Lattice → CVec) (p : Lattice) := length p^s * ‖u p‖

/-- The unprojected pairing equals the Leray pairing on solenoidal dual tests.
These estimates bound signed NS work itself by the two dual majorants. -/
theorem ordered_bounds (p q : Lattice) (hp : p ≠ 0) (hq : q ≠ 0) (u v w : Lattice → CVec) :
    |length (p+q)^3 * work q (u p) (v q) (w (p+q))| ≤
      transfer p q * (profile 3 u p * profile 4 v q * ‖w (p+q)‖) ∧
    |(length (p+q)^3-length q^3)*length (p+q)^3 * work q (u p) (v q) (w (p+q))| ≤
      defect p q * (profile 3 u p * profile 3 v q * profile 3 w (p+q)) := by
  have plen (i : Lattice) (hi : i ≠ 0) : length i ≠ 0 := by
    intro l
    have e := norm_eq_zero.mp l
    apply hi
    obtain ⟨x,y,z⟩ := i
    have u0 (j : Fin 3) := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) e
    have hx := u0 0
    have hy := u0 1
    have hz := u0 2
    simp [vector] at hx hy hz
    simp [hx,hy,hz]
  have dp := plen p hp
  have dq := plen q hq
  have k0 : 0 ≤ length (p+q)^3 := pow_nonneg (norm_nonneg _) _
  obtain h := work_bound q (u p) (v q) (w (p+q))
  constructor
  · rw [abs_mul,abs_of_nonneg k0]
    apply le_trans (mul_le_mul_of_nonneg_left h k0)
    unfold transfer profile
    apply le_of_eq
    field_simp
  · rw [abs_mul,abs_mul,abs_of_nonneg k0]
    apply le_trans (mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) k0))
    unfold defect profile
    apply le_of_eq
    field_simp

def projection (k : Lattice) (z : CVec) :=
  z - (inner ℂ (freq k) z / (length k : ℂ)^2) • freq k

theorem pressure_pair (k : Lattice) (z test : CVec) (transverse : inner ℂ test (freq k) = 0) :
    inner ℂ test (projection k z) = inner ℂ test z := by
  simp [projection,inner_sub_right,inner_smul_right,transverse]

/-- Bounds for the actual Hermitian Fourier work and transport commutator, with arbitrary
finite inputs and test arrays; multiplying a test by |k|³ gives the H³ energy pairing. -/
theorem work_estimates (P Q K : Finset Lattice) (n : ℕ) (pbox : P ⊆ cube n) (qbox : Q ⊆ cube n)
    (p0 : 0 ∉ P) (q0 : 0 ∉ Q) (covers : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K)
    (u v test : Lattice → CVec) :
    (∑ p ∈ P, ∑ q ∈ Q, |length (p+q)^3 * work q (u p) (v q) (test (p+q))|) ≤
      64*size P (profile 3 u)*size Q (profile 4 v)*size K (fun k => ‖test k‖) ∧
    (∑ p ∈ P, ∑ q ∈ Q, |(length (p+q)^3-length q^3)*length (p+q)^3 *
      work q (u p) (v q) (test (p+q))|) ≤
      96*size P (profile 3 u)*size Q (profile 3 v)*size K (profile 3 test) := by
  have pro (s : ℕ) (a : Lattice → CVec) (k : Lattice) : 0 ≤ profile s a k :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have bounds p (hp : p ∈ P) q (hq : q ∈ Q) :=
    ordered_bounds p q (fun e => p0 (e ▸ hp)) (fun e => q0 (e ▸ hq)) u v test
  constructor
  · exact (sum_le_sum (fun p hp => sum_le_sum (fun q hq => (bounds p hp q hq).1))).trans
      (constants P Q K n pbox qbox p0 q0 covers _ _ _ (pro 3 u) (pro 4 v) (fun _ => norm_nonneg _)).1
  · exact (sum_le_sum (fun p hp => sum_le_sum (fun q hq => (bounds p hp q hq).2))).trans
      (constants P Q K n pbox qbox p0 q0 covers _ _ _ (pro 3 u) (pro 3 v) (pro 3 test)).2

private theorem regroup (P Q : Finset Lattice) (q : Lattice) (F : Lattice → Lattice → ℝ)
    (offP : ∀ p, p ∉ P → ∀ k, F p k = 0) (offQ : ∀ k, k ∉ Q → ∀ p, F p k = 0) :
    (∑ p ∈ P, F p (p+q)) = ∑ k ∈ Q, F (k-q) k := by
  calc _ = ∑ p ∈ P, ∑ k ∈ Q, if k = p+q then F p k else 0 := by
         apply sum_congr rfl
         intro p _
         by_cases hk : p+q ∈ Q
         · simp [hk]
         · simp [hk,offQ _ hk]
       _ = ∑ k ∈ Q, ∑ p ∈ P, if p = k-q then F p k else 0 := by
         rw [sum_comm]
         apply sum_congr rfl
         intro k _
         exact sum_congr rfl (fun p _ => if_congr (by rw [eq_sub_iff_add_eq]; exact eq_comm) rfl rfl)
       _ = _ := by
         apply sum_congr rfl
         intro k _
         by_cases hp : k-q ∈ P
         · simp [hp]
         · simp [hp,offP _ hp]

/-- Finite-polynomial H³ Kato inequality, after cancelling ordered transport in the actual
Hermitian energy pairing. The receiver has finite support Q. K may be any full sum patch. -/
theorem kato (P Q K : Finset Lattice) (n : ℕ) (pbox : P ⊆ cube n) (qbox : Q ⊆ cube n)
    (p0 : 0 ∉ P) (q0 : 0 ∉ Q) (covers : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K)
    (u v : Lattice → CVec) (up : ∀ p ∉ P, u p = 0) (vq : ∀ k ∉ Q, v k = 0)
    (reality : ∀ p, u (-p) = conjVec (u p)) (div : ∀ p, inner ℂ (freq p) (u p) = 0) :
    |∑ p ∈ P, ∑ q ∈ Q, length (p+q)^6 * work q (u p) (v q) (v (p+q))| ≤
      96*size P (profile 3 u)*size Q (profile 3 v)*size K (profile 3 v) := by
  let carry (p q k : Lattice) := length k^3 * length q^3 * work q (u p) (v q) (v k)
  have zero : (∑ p ∈ P, ∑ q ∈ Q, carry p q (p+q)) = 0 := by
    rw [sum_comm]
    have each (q : Lattice) :
        (∑ p ∈ P, carry p q (p+q)) = ∑ k ∈ Q, carry (k-q) q k :=
      regroup P Q q (fun p k => carry p q k)
        (fun p hp k => by simp [carry,work,up p hp])
        (fun k hk p => by simp [carry,work,vq k hk])
    simp_rw [each]
    exact transport_cancels Q u v reality div
  let rem (p q : Lattice) := (length (p+q)^3-length q^3)*length (p+q)^3 *
    work q (u p) (v q) (v (p+q))
  have point p q : length (p+q)^6 * work q (u p) (v q) (v (p+q)) =
      rem p q + carry p q (p+q) := by dsimp [rem,carry]; ring
  simp_rw [point,sum_add_distrib]
  rw [zero,add_zero]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun p (_ : p ∈ P) => Finset.abs_sum_le_sum_abs _ _))
  exact (work_estimates P Q K n pbox qbox p0 q0 covers u v v).2


end
end Toromi.Sobolev
