import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod

namespace Toromi.Sobolev
open Finset
noncomputable section

abbrev Lattice := ℤ × ℤ × ℤ
def radius (k : Lattice) := max k.1.natAbs (max k.2.1.natAbs k.2.2.natAbs)
def cube (n : ℕ) : Finset Lattice :=
  let s := Icc (-(n : ℤ)) n
  s ×ˢ (s ×ˢ s)

private theorem abs_mem (a : ℤ) (n : ℕ) :
    a ∈ Icc (-(n:ℤ)) n ↔ a.natAbs ≤ n := by
  rw [Finset.mem_Icc]
  cases a <;> simp
  omega

theorem mem_cube (k : Lattice) (n : ℕ) : k ∈ cube n ↔ radius k ≤ n := by
  simp only [cube, mem_product, abs_mem, radius, max_le_iff]

theorem card_cube (n : ℕ) : (cube n).card = (2*n+1)^3 := by
  have h : ((n : ℤ)+1 - (-n)).toNat = 2*n+1 := by omega
  simp only [cube,card_product,Int.card_Icc,h]
  ring

def weight (k : Lattice) : ℝ := 1 / (radius k : ℝ)^2

private theorem shell (n : ℕ) :
    (∑ k ∈ cube (n+1), (weight k)^2) =
    (∑ k ∈ cube n, (weight k)^2) + (24*((n:ℝ)+1)^2+2)/((n:ℝ)+1)^4 := by
  have sub : cube n ⊆ cube (n+1) := fun k hk =>
    (mem_cube k _).2 ((mem_cube k _).1 hk |>.trans (Nat.le_succ n))
  have size : ((cube (n+1) \ cube n).card : ℝ) = 24*((n:ℝ)+1)^2+2 := by
    have hc := Finset.card_le_card sub
    rw [card_sdiff_of_subset sub, Nat.cast_sub hc, card_cube, card_cube]
    push_cast
    ring
  rw [← sum_sdiff sub]
  have eq : ∀ k ∈ cube (n+1) \ cube n, (weight k)^2 = 1/((n:ℝ)+1)^4 := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hk
    rw [mem_cube] at h1 h2
    have hr : radius k = n+1 := by omega
    simp [weight, hr, ← pow_mul]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, size]
  ring

/-- Uniform for every cutoff, including the origin with zero weight. -/
theorem lattice_bound (n : ℕ) : (∑ k ∈ cube n, (weight k)^2) ≤ 52 := by
  have h (m : ℕ) : (∑ k ∈ cube (m+1), (weight k)^2) ≤ 52 - 26/((m:ℝ)+1) := by
    induction m with
    | zero =>
      rw [shell]
      norm_num [cube,weight,radius, Finset.Icc_self]
    | succ m ih =>
      rw [shell]
      push_cast
      have den : 0 < (m : ℝ)+1 := by positivity
      have den' : 0 < (m : ℝ)+1+1 := by positivity
      apply le_trans (add_le_add ih (le_refl _))
      field_simp
      nlinarith [sq_nonneg (m:ℝ), pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 3,
        pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 4]
  cases n with
  | zero => norm_num [cube,weight,radius,Finset.Icc_self]
  | succ n => exact (h n).trans (sub_le_self _ (by positivity))

def size {ι : Type*} (S : Finset ι) (a : ι → ℝ) := Real.sqrt (∑ i ∈ S, a i ^ 2)

theorem embed_l1 (n : ℕ) (S : Finset Lattice) (sub : S ⊆ cube n) (a : Lattice → ℝ) :
    (∑ k ∈ S, weight k * a k) ≤ 8 * size S a := by
  have bound := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (weight i))).trans
    (lattice_bound n)
  have root : Real.sqrt (∑ i ∈ S, weight i ^ 2) ≤ 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  exact (Real.sum_mul_le_sqrt_mul_sqrt S weight a).trans
    (mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _))

/-- Dual finite Young estimate; the output patch contains every translated input. -/
theorem young {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q K : Finset G)
    (contained : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K) (a b c : G → ℝ)
    (hb : ∀ q ∈ Q, 0 ≤ b q) :
    (∑ p ∈ P, ∑ q ∈ Q, a p*b q*c (p+q)) ≤ size P a * (∑ q ∈ Q, b q) * size K c := by
  rw [sum_comm]
  calc
    _ = ∑ q ∈ Q, b q * (∑ p ∈ P, a p*c (p+q)) := by
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ ∑ q ∈ Q, b q * (size P a * size K c) := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hb q hq)
      have sub : P.image (·+q) ⊆ K := by
        intro k hk
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
        exact contained p hp q hq
      have sqbound : (∑ p ∈ P, c (p+q)^2) ≤ ∑ k ∈ K, c k^2 := by
        have h := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => sq_nonneg (c k))
        rwa [sum_image (fun _ _ _ _ eq => add_right_cancel eq)] at h
      exact (Real.sum_mul_le_sqrt_mul_sqrt P a (fun p => c (p+q))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt sqbound) (Real.sqrt_nonneg _))
    _ = _ := by rw [← sum_mul]; ring

theorem product_weight {p q k : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (k0 : 0 ≤ k) (triangle : k ≤ p+q) :
    k^3 ≤ 4*(p^3+q^3) := by
  calc k^3 ≤ (p+q)^3 := by gcongr
       _ ≤ _ := by nlinarith [mul_nonneg (add_nonneg p0 q0) (sq_nonneg (p-q))]

theorem commutator_weight {p q k : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (k0 : 0 ≤ k)
    (forward : k ≤ p+q) (reverse : q ≤ p+k) :
    |k^3-q^3| ≤ 6*(p^3+p*q^2) := by
  have mult : 0 ≤ k^2+k*q+q^2 := by positivity
  have major : k^2+k*q+q^2 ≤ 6*(p^2+q^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr forward) (show 0 ≤ p+q+k by positivity),
      mul_le_mul_of_nonneg_right forward q0, sq_nonneg (p-q), sq_nonneg p, sq_nonneg q]
  rw [show k^3-q^3 = (k-q)*(k^2+k*q+q^2) by ring, abs_mul, abs_of_nonneg mult]
  have h := mul_le_mul (abs_le.mpr (by constructor <;> linarith) : |k-q| ≤ p) major mult p0
  linarith

def vector (p : Lattice) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(p.1:ℝ), (p.2.1:ℝ), (p.2.2:ℝ)]
def length (p : Lattice) := ‖vector p‖

private theorem vector_add (p q : Lattice) : vector (p+q) = vector p + vector q := by
  ext i
  fin_cases i <;> simp [vector]

private theorem length_triangle (p q : Lattice) : length (p+q) ≤ length p+length q := by
  simpa only [length,vector_add] using norm_add_le (vector p) (vector q)

private theorem length_reverse (p q : Lattice) : length q ≤ length p + length (p+q) := by
  have h := norm_sub_le (vector (p+q)) (vector p)
  rw [vector_add, add_sub_cancel_left] at h
  simpa only [length, vector_add, add_comm] using h

private theorem radius_le (p : Lattice) : (radius p : ℝ) ≤ length p := by
  have at_coord (i : Fin 3) := PiLp.norm_apply_le (vector p) i
  simp only [radius, Nat.cast_max, max_le_iff]
  exact ⟨by simpa [vector,length] using at_coord 0,
    by simpa [vector,length] using at_coord 1, by simpa [vector,length] using at_coord 2⟩

private theorem inverse_weight (p : Lattice) (hp : p ≠ 0) :
    1 ≤ length p ∧ 1/(length p)^2 ≤ weight p := by
  have hr : 0 < radius p := by
    by_contra! h
    apply hp
    obtain ⟨i,j,k⟩ := p
    simp [radius] at h
    obtain ⟨hi,hj,hk⟩ := h
    simp_all
  have h1 : (1:ℝ) ≤ radius p := by exact_mod_cast hr
  have h := radius_le p
  refine ⟨h1.trans h, ?_⟩
  dsimp [weight]
  gcongr

def transfer (p q : Lattice) :=
  length (p+q)^3 / (length p^3*length q^3)
def defect (p q : Lattice) :=
  |length (p+q)^3-length q^3| / (length p^3*length q^2)

private theorem kernels (p q : Lattice) (hp : p ≠ 0) (hq : q ≠ 0) :
    transfer p q ≤ 4*(weight p+weight q) ∧ defect p q ≤ 6*(weight p+weight q) := by
  obtain ⟨op,wp⟩ := inverse_weight p hp
  obtain ⟨oq,wq⟩ := inverse_weight q hq
  have pp : 0 < length p := by linarith
  have pq : 0 < length q := by linarith
  have pk := norm_nonneg (vector (p+q))
  have a := product_weight pp.le pq.le pk (length_triangle p q)
  have b := commutator_weight pp.le pq.le pk (length_triangle p q) (length_reverse p q)
  have inv3 (x : ℝ) (ox : 1 ≤ x) : 1/x^3 ≤ 1/x^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr ox)]
  constructor
  · calc transfer p q ≤ 4*(length p^3+length q^3)/(length p^3*length q^3) :=
          div_le_div_of_nonneg_right a (by positivity)
         _ = 4*(1/length p^3+1/length q^3) := by field_simp; ring
         _ ≤ _ := by gcongr <;> first | exact (inv3 _ op).trans wp | exact (inv3 _ oq).trans wq
  · calc defect p q ≤ 6*(length p^3+length p*length q^2)/(length p^3*length q^2) :=
          div_le_div_of_nonneg_right b (by positivity)
         _ = 6*(1/length p^2+1/length q^2) := by field_simp; ring
         _ ≤ _ := by gcongr

/-- The arrays a,b are Sobolev-weighted input magnitudes; c is a dual test array. -/
def trilinear (P Q : Finset Lattice) (μ : Lattice → Lattice → ℝ) (a b c : Lattice → ℝ) :=
  ∑ p ∈ P, ∑ q ∈ Q, μ p q * (a p * b q * c (p+q))

private theorem weighted_sum (P Q K : Finset Lattice) (n : ℕ) (pbox : P ⊆ cube n) (qbox : Q ⊆ cube n)
    (covers : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K) (a b c : Lattice → ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ q, 0 ≤ b q) (hc : ∀ k, 0 ≤ c k)
    (μ : Lattice → Lattice → ℝ) (M : ℝ) (M0 : 0 ≤ M)
    (hμ : ∀ p ∈ P, ∀ q ∈ Q, μ p q ≤ M*(weight p+weight q)) :
    trilinear P Q μ a b c ≤ (16*M)*size P a*size Q b*size K c := by
  let wp := fun p => weight p * a p
  let wq := fun q => weight q * b q
  have wpos (p : Lattice) : 0 ≤ weight p := by unfold weight; positivity
  have right := young P Q K covers a wq c (fun i _ => mul_nonneg (wpos i) (hb i))
  have left := young Q P K (fun q hq p hp => add_comm p q ▸ covers p hp q hq)
    b wp c (fun i _ => mul_nonneg (wpos i) (ha i))
  rw [sum_comm] at left
  have L := embed_l1 n P pbox a
  have R := embed_l1 n Q qbox b
  have A : 0 ≤ size P a := Real.sqrt_nonneg _
  have B : 0 ≤ size Q b := Real.sqrt_nonneg _
  have C : 0 ≤ size K c := Real.sqrt_nonneg _
  have L' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L B) C)
  have R' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R A) C)
  calc trilinear P Q μ a b c ≤
      M*((∑ p ∈ P, ∑ q ∈ Q, b q*wp p*c (q+p)) +
         (∑ p ∈ P, ∑ q ∈ Q, a p*wq q*c (p+q))) := by
        simp only [trilinear, ← sum_add_distrib, mul_sum]
        apply sum_le_sum
        intro p hp
        apply sum_le_sum
        intro q hq
        have h := mul_le_mul_of_nonneg_right (hμ p hp q hq)
          (mul_nonneg (mul_nonneg (ha p) (hb q)) (hc (p+q)))
        dsimp [wp,wq]
        rw [add_comm q p]
        linarith
    _ ≤ M*((size Q b*(8*size P a)*size K c)+(size P a*(8*size Q b)*size K c)) :=
        mul_le_mul_of_nonneg_left (add_le_add (left.trans L') (right.trans R')) M0
    _ = _ := by ring

/-- Both normalized finite Fourier operator majorants, uniformly over finite support.
P and Q exclude zero (mean-zero fields); K includes every ordered sum, including zero. -/
theorem constants (P Q K : Finset Lattice) (n : ℕ) (pbox : P ⊆ cube n) (qbox : Q ⊆ cube n)
    (p0 : 0 ∉ P) (q0 : 0 ∉ Q) (covers : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K)
    (a b c : Lattice → ℝ) (ha : ∀ p, 0 ≤ a p) (hb : ∀ q, 0 ≤ b q) (hc : ∀ k, 0 ≤ c k) :
    trilinear P Q transfer a b c ≤ 64*size P a*size Q b*size K c ∧
    trilinear P Q defect a b c ≤ 96*size P a*size Q b*size K c := by
  have both p (hp : p ∈ P) q (hq : q ∈ Q) := kernels p q (fun e => p0 (e ▸ hp)) (fun e => q0 (e ▸ hq))
  constructor
  · convert weighted_sum P Q K n pbox qbox covers a b c ha hb hc transfer 4 (by norm_num)
      (fun p hp q hq => (both p hp q hq).1) using 1; norm_num
  · convert weighted_sum P Q K n pbox qbox covers a b c ha hb hc defect 6 (by norm_num)
      (fun p hp q hq => (both p hp q hq).2) using 1; norm_num

end
end Toromi.Sobolev
