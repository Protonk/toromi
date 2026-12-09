import Toromi.SobolevPairing
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Toromi.Sobolev
open Finset
noncomputable section

def totalSize (a : Lattice → ℝ) := Real.sqrt (∑' k, a k^2)

private theorem patch_le (S : Finset Lattice) (a : Lattice → ℝ) (h : Summable (fun k => a k^2)) :
    size S a ≤ totalSize a := Real.sqrt_le_sqrt (h.sum_le_tsum S (fun k _ => sq_nonneg (a k)))

private theorem three_patches (N : ℝ) (pos : 0 ≤ N) (P Q K : Finset Lattice)
    (a b c : Lattice → ℝ) (ha : Summable (fun k => a k^2)) (hb : Summable (fun k => b k^2))
    (hc : Summable (fun k => c k^2)) :
    N*size P a*size Q b*size K c ≤ N*totalSize a*totalSize b*totalSize c :=
  mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (patch_le P a ha) pos) (patch_le Q b hb)
      (Real.sqrt_nonneg _) (mul_nonneg pos (Real.sqrt_nonneg _)))
    (patch_le K c hc) (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg pos (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

private theorem extend (f : Lattice → Lattice → ℝ) (f0 : ∀ p q, 0 ≤ f p q)
    (axes : ∀ k, f 0 k = 0 ∧ f k 0 = 0) (C : ℝ)
    (rect : ∀ P Q : Finset Lattice, 0 ∉ P → 0 ∉ Q → (∑ p ∈ P, ∑ q ∈ Q, f p q) ≤ C) :
    Summable (fun x : Lattice × Lattice => f x.1 x.2) ∧ (∑' x : Lattice × Lattice, f x.1 x.2) ≤ C := by
  have finite (S : Finset (Lattice × Lattice)) : (∑ x ∈ S, f x.1 x.2) ≤ C := by
    let P := (S.image Prod.fst).erase 0
    let Q := (S.image Prod.snd).erase 0
    let T := S.filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0)
    have sub : T ⊆ P ×ˢ Q := by
      intro x hx
      obtain ⟨hs,hp,hq⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_erase.mpr ⟨hp,mem_image_of_mem _ hs⟩,
        mem_erase.mpr ⟨hq,mem_image_of_mem _ hs⟩⟩
    have e : (∑ x ∈ T, f x.1 x.2) = ∑ x ∈ S, f x.1 x.2 := by
      apply sum_filter_of_ne
      intro x _ hn
      exact ⟨fun h => hn (h ▸ (axes _).1),fun h => hn (h ▸ (axes _).2)⟩
    rw [← e]
    apply (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => f0 _ _)).trans
    rw [sum_product]
    exact rect P Q (notMem_erase _ _) (notMem_erase _ _)
  exact ⟨summable_of_sum_le (fun x => f0 _ _) finite, Real.tsum_le_of_sum_le (fun x => f0 _ _) finite⟩

def productWork (u v z : Lattice → CVec) (p q : Lattice) :=
  |length (p+q)^3 * work q (u p) (v q) (z (p+q))|
def commutatorWork (u v z : Lattice → CVec) (p q : Lattice) :=
  |(length (p+q)^3-length q^3)*length (p+q)^3 * work q (u p) (v q) (z (p+q))|

private theorem patches (P Q : Finset Lattice) :
    ∃ (n : ℕ) (K : Finset Lattice), P ⊆ cube n ∧ Q ⊆ cube n ∧ ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K := by
  refine ⟨max (P.sup radius) (Q.sup radius), (P ×ˢ Q).image (fun x => x.1+x.2), ?_, ?_, ?_⟩
  · intro p hp
    exact (mem_cube _ _).2 ((le_sup (f := radius) hp).trans (le_max_left _ _))
  · intro q hq
    exact (mem_cube _ _).2 ((le_sup (f := radius) hq).trans (le_max_right _ _))
  · intro p hp q hq
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

/-- The order-three scalar product majorant before a spatial derivative is taken.
The two inputs carry their homogeneous Sobolev weights and the dual test is unweighted. -/
theorem transfer_series (a b c : Lattice → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (a2 : Summable (fun k => a k^2)) (b2 : Summable (fun k => b k^2))
    (c2 : Summable (fun k => c k^2)) :
    let f := fun x : Lattice × Lattice => transfer x.1 x.2 * (a x.1 * b x.2 * c (x.1+x.2))
    Summable f ∧ (∑' x, f x) ≤ 64*totalSize a*totalSize b*totalSize c := by
  have t0 (p q : Lattice) : 0 ≤ transfer p q := by unfold transfer length; positivity
  have z : length (0:Lattice) = 0 := by simp [length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  apply extend (fun p q => transfer p q * (a p*b q*c (p+q)))
    (fun p q => mul_nonneg (t0 p q) (mul_nonneg (mul_nonneg (ha p) (hb q)) (hc _)))
    (fun k => by simp [transfer,z])
  intro P Q p0 q0
  obtain ⟨n,K,hp,hq,covers⟩ := patches P Q
  exact ((constants P Q K n hp hq p0 q0 covers a b c ha hb hc).1).trans
    (three_patches 64 (by norm_num) P Q K _ _ _ a2 b2 c2)

/-- Infinite absolute work sum; hypotheses are square summability of actual weighted
Fourier coefficients. Every ordered pair is included. -/
theorem product_series (u v z : Lattice → CVec) (u0 : u 0 = 0) (v0 : v 0 = 0)
    (hu : Summable (fun k => profile 3 u k ^ 2)) (hv : Summable (fun k => profile 4 v k ^ 2))
    (hz : Summable (fun k => ‖z k‖ ^ 2)) :
    Summable (fun x : Lattice × Lattice => productWork u v z x.1 x.2) ∧
    (∑' x : Lattice × Lattice, productWork u v z x.1 x.2) ≤
      64*totalSize (profile 3 u)*totalSize (profile 4 v)*totalSize (fun k => ‖z k‖) := by
  apply extend (productWork u v z) (fun _ _ => abs_nonneg _) (fun k => by simp [productWork,work,u0,v0])
  intro P Q p0 q0
  obtain ⟨n,K,hp,hq,covers⟩ := patches P Q
  apply (work_estimates P Q K n hp hq p0 q0 covers u v z).1.trans
  exact three_patches _ (by norm_num) P Q K _ _ _ hu hv hz

theorem commutator_series (u v z : Lattice → CVec) (u0 : u 0 = 0) (v0 : v 0 = 0)
    (hu : Summable (fun k => profile 3 u k ^ 2)) (hv : Summable (fun k => profile 3 v k ^ 2))
    (hz : Summable (fun k => profile 3 z k ^ 2)) :
    Summable (fun x : Lattice × Lattice => commutatorWork u v z x.1 x.2) ∧
    (∑' x : Lattice × Lattice, commutatorWork u v z x.1 x.2) ≤
      96*totalSize (profile 3 u)*totalSize (profile 3 v)*totalSize (profile 3 z) := by
  apply extend (commutatorWork u v z) (fun _ _ => abs_nonneg _) (fun k => by simp [commutatorWork,work,u0,v0])
  intro P Q p0 q0
  obtain ⟨n,K,hp,hq,covers⟩ := patches P Q
  apply (work_estimates P Q K n hp hq p0 q0 covers u v z).2.trans
  exact three_patches _ (by norm_num) P Q K _ _ _ hu hv hz

end
end Toromi.Sobolev
