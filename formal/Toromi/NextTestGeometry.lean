import Toromi.NextWeakPair
import Mathlib.Algebra.BigOperators.Fin

namespace Toromi.NextReceiver
open EndpointConversion Sobolev PeriodicStability FixedReceiver SignedObservable Finset
open scoped InnerProductSpace
noncomputable section

abbrev TestIndex (s : Bool) := Fin (NextData.signedW s).length
def testKey (s : Bool) (i : TestIndex s) := seat ((NextData.signedW s).get i).k
def testVector (s : Bool) (i : TestIndex s) := packed ((NextData.signedW s).get i).v

private theorem sum_rows {α : Type*} (rows : List α) (f : α → ℝ) :
    (rows.map f).sum = ∑ i : Fin rows.length, f (rows.get i) := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    change f a + (rows.map f).sum = ∑ i : Fin (rows.length+1), f ((a::rows).get i)
    rw [Fin.sum_univ_succ, ih]; rfl

theorem weakPair_sum (s : Bool) (u : Coeffs) :
    weakPair (NextData.signedW s) u =
    ∑ i : TestIndex s, quadrature (testVector s i) (u (testKey s i)) := by
  apply sum_rows

private theorem lookup (s : Bool) (i : TestIndex s) :
    coeff (NextData.signedW s) ((NextData.signedW s).get i).k =
    ((NextData.signedW s).get i).v := by
  revert i; cases s <;> decide +kernel

theorem test_transverse (s : Bool) (i : TestIndex s) :
    inner ℂ (testVector s i) (freq (testKey s i)) = 0 := by
  obtain ⟨_,real,div,mean⟩ := NextData.test_legal s
  have ok := (FiniteEvolution.admissible _ real div mean).2.2 (testKey s i)
  have eq : coefficients (NextData.signedW s) (testKey s i) = testVector s i :=
    congrArg packed (lookup s i)
  rw [eq] at ok
  rw [←inner_conj_symm,ok]; simp

private theorem key_injective (s : Bool) : Function.Injective (testKey s) := by
  change ∀ i j, testKey s i = testKey s j → i = j
  cases s <;> decide +kernel

private theorem row_square (s : Bool) (i : TestIndex s) :
    ‖testVector s i‖^2 = (((NextData.signedW s).get i).v.absSq : ℝ) := by
  have h := coefficient_norm_sq (NextData.signedW s) (testKey s i)
  change ‖packed (coeff _ _)‖^2 = _ at h
  simpa only [testKey,testVector,show ∀ k : Wave, wave (seat k) = k from fun _ => rfl,lookup] using h

private theorem test_square (s : Bool) (order : ℕ) :
    ∑ i : TestIndex s, (length (testKey s i)^order*‖testVector s i‖)^2 =
      ((∑ i : TestIndex s, ((NextData.signedW s).get i).k.sq^order *
        ((NextData.signedW s).get i).v.absSq : ℚ) : ℝ) := by
  push_cast
  apply sum_congr rfl
  intro i _
  rw [mul_pow,←pow_mul,Nat.mul_comm order 2,pow_mul,frequency_sq,row_square]
  rfl

/-- The sum of the operator norms of the twelve symmetric gradient symbols. -/
theorem test_gradient (s : Bool) :
    ∑ i : TestIndex s, length (testKey s i)*‖testVector s i‖/2 ≤ 23 := by
  have finite : (∑ i : TestIndex s, ((NextData.signedW s).get i).k.sq^1 *
        ((NextData.signedW s).get i).v.absSq : ℚ) = 655/4 := by cases s <;> decide +kernel
  have sqr := test_square s 1
  rw [finite] at sqr
  simp only [pow_one] at sqr
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (TestIndex s)) (fun _ => (1:ℝ))
    (fun i => length (testKey s i)*‖testVector s i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sqr] at cs
  have count : ((NextData.signedW s).length : ℝ) = 12 := by exact_mod_cast (NextData.test_legal s).1
  rw [count] at cs
  push_cast at cs
  rw [←Finset.sum_div]
  apply (div_le_div_of_nonneg_right cs (by norm_num)).trans
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [←Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

/-- A finite Laplacian test pairs with the whole L² error. Each key is used once. -/
theorem test_laplacian (s : Bool) {e : Coeffs} (he : squareSummable e) :
    |weakPair (NextData.signedW s) (PeriodicStability.laplacian e)| ≤ 61*l2 e := by
  let K := testKey s
  let z := testVector s
  let a (i : TestIndex s) := length (K i)^2 * ‖z i‖
  let b (i : TestIndex s) := ‖e (K i)‖
  have finite : (∑ i : TestIndex s, ((NextData.signedW s).get i).k.sq^2 *
        ((NextData.signedW s).get i).v.absSq : ℚ) = 3664 := by cases s <;> decide +kernel
  have aa : (∑ i, (a i)^2) = 3664 := by
    simp only [a,K,z,test_square,finite,Rat.cast_ofNat]
  have bb : (∑ i, (b i)^2) ≤ ∑' k, ‖e k‖^2 := by
    rw [show (∑ i, (b i)^2) = ∑ k ∈ univ.image K, ‖e k‖^2 from
      (sum_image (s := (univ : Finset (TestIndex s))) (f := fun k => ‖e k‖^2) (key_injective s).injOn).symm]
    exact he.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  rw [weakPair_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i, a i*b i := by
            apply sum_le_sum
            intro i _
            change |(inner ℂ (z i) (-(length (K i)^2) • e (K i))).re| ≤ _
            apply (Complex.abs_re_le_norm _).trans
            apply (norm_inner_le_norm ..).trans
            simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg (length (K i)))]
            dsimp only [a,b]; ring_nf; exact le_rfl
       _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt univ a b).trans (by
          rw [aa]
          exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
            (Real.sqrt_le_sqrt bb) (Real.sqrt_nonneg _) (by norm_num))
end
end Toromi.NextReceiver
