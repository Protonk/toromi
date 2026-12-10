import Toromi.LifetimeEvaluation
import Toromi.LifetimeRowEvaluation

namespace Toromi.Lifetime.Arithmetic
open Approximation Set Filter GlobalControl

@[macro_inline] def Evaluator.product {x y : ℝ} (X : Evaluator x) (Y : Evaluator y)
    {A B : ℚ} (hx : x ∈ Icc 0 (A:ℝ)) (hy : y ∈ Icc 0 (B:ℝ)) : Evaluator (x*y) := by
  have a : (0:ℚ) ≤ A := by exact_mod_cast hx.1.trans hx.2
  have b : (0:ℚ) ≤ B := by exact_mod_cast hy.1.trans hy.2
  let δ (ε : ℚ) := ε/(1+A+B)
  have dne (ε : ℚ) (p : 0 < ε) : 0 < δ ε := div_pos p (by linarith)
  let trim (T : ℚ) (C : Box) : Box := ⟨max 0 C.lo,min T C.hi⟩
  have clip {v : ℝ} {C : Box} {T : ℚ} (cc : C.Holds v) (hv : v ∈ Icc 0 (T:ℝ)) :
      (trim T C).Holds v ∧ (trim T C).width ≤ C.width := by
    simp only [trim,Box.Holds,Box.width,Rat.cast_max,Rat.cast_min,Rat.cast_zero]
    exact ⟨⟨max_le hv.1 cc.1,le_min hv.2 cc.2⟩,sub_le_sub (min_le_right ..) (le_max_right ..)⟩
  let U (ε : ℚ) (p : 0 < ε) := trim A (X.get (δ ε) (dne ε p))
  let V (ε : ℚ) (p : 0 < ε) := trim B (Y.get (δ ε) (dne ε p))
  refine ⟨fun ε p => ⟨(U ε p).lo*(V ε p).lo,(U ε p).hi*(V ε p).hi⟩,fun ε p => ?_⟩
  have u := clip (X.spec (δ ε) (dne ε p)).1 hx
  have v := clip (Y.spec (δ ε) (dne ε p)).1 hy
  change (U ε p).Holds x ∧ _ at u
  change (V ε p).Holds y ∧ _ at v
  have lu : 0 ≤ (U ε p).lo := le_max_left _ _
  have lv : 0 ≤ (V ε p).lo := le_max_left _ _
  have hu : (U ε p).hi ≤ A := min_le_left _ _
  have hv : (V ε p).hi ≤ B := min_le_left _ _
  constructor
  · simp only [Box.Holds,Rat.cast_mul]
    exact ⟨mul_le_mul u.1.1 v.1.1 (by exact_mod_cast lv) hx.1,
      mul_le_mul u.1.2 v.1.2 hy.1 (hx.1.trans u.1.2)⟩
  · have uw : (U ε p).width ≤ δ ε := u.2.trans (X.spec _ _).2
    have vw : (V ε p).width ≤ δ ε := v.2.trans (Y.spec _ _).2
    have ulo : (U ε p).lo ≤ (U ε p).hi := by exact_mod_cast u.1.1.trans u.1.2
    have vlo : (V ε p).lo ≤ (V ε p).hi := by exact_mod_cast v.1.1.trans v.1.2
    have p1 := mul_le_mul uw hv (lv.trans vlo) (dne ε p).le
    have p2 := mul_le_mul_of_nonneg_left vw lu
    have p3 := mul_le_mul_of_nonneg_right (ulo.trans hu) (dne ε p).le
    have price : δ ε * (1+A+B) = ε := div_mul_cancel₀ _ (by linarith)
    dsimp only [Box.width] at p1 p2 ⊢
    nlinarith only [p1,p2,p3,price,(dne ε p).le]

def massEvaluator (b : Bool) (U : Toromi.Poly) : Evaluator (∑' k, rowMass b (EndpointConversion.coefficients U) k) := by
  have fine {ε : ℚ} (p : 0 < ε) : ∃ n : ℕ, (massBox b U n).width ≤ ε := by
    let M := ∑ k ∈ seats U, max 1 (rowSquare b U k)
    obtain ⟨n,h⟩ := exists_nat_ge (M/ε)
    have hi : (n:ℚ) ≤ 2^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
    have pay := (div_le_iff₀ p).mp (h.trans hi)
    refine ⟨n,?_⟩
    rw [(massBox_spec b U n).2,div_le_iff₀ (by positivity)]
    exact pay.trans_eq (mul_comm ..)
  exact ⟨fun _ p => massBox b U (Nat.find (fine p)),fun _ p =>
    ⟨(massBox_spec ..).1,Nat.find_spec (fine p)⟩⟩

def tableMassEvaluator (P : Table) (r : ℚ) : Evaluator (wiener (P.read (r:ℝ))) := by
  rw [← P.snapshot_coefficients r]
  exact massEvaluator false _

def tableDefectEvaluator (P : Table) (r : ℚ) :
    Evaluator (minusOne (P.derivative.read (r:ℝ) - PeriodicStability.vectorField 1 (P.read (r:ℝ)))) := by
  rw [←residualSnapshot_spec]
  exact massEvaluator true _

end Toromi.Lifetime.Arithmetic
