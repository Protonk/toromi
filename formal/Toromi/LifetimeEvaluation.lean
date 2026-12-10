import Toromi.LifetimeQuadrature

namespace Toromi.Lifetime.Arithmetic
open Set Filter MeasureTheory

/-- A rational request produces a finite rational interval of at most that
width. All search stopping predicates below compare rational numbers. -/
structure Evaluator (x : ℝ) where
  get : (ε : ℚ) → 0 < ε → Box
  spec : ∀ ε hε, (get ε hε).Holds x ∧ (get ε hε).width ≤ ε

private theorem dyadic_small (q : ℚ) {ε : ℚ} (pos : 0 < ε) : ∃ n : ℕ, q/2^n ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_ge (q/ε)
  have power : (n:ℚ) ≤ 2^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  refine ⟨n,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have pay := (div_le_iff₀ pos).mp (h.trans power)
  linarith


@[macro_inline] def integralEvaluator {f : ℝ → ℝ} {H L : ℚ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (cont : ContinuousOn f (Icc 0 (H:ℝ)))
    (osc : ∀ x ∈ Icc 0 (H:ℝ), ∀ y ∈ Icc x (H:ℝ), |f y-f x| ≤ L*(y-x))
    (sample : ∀ q ∈ Icc 0 H, Evaluator (f q)) :
    Evaluator (∫ t in (0:ℝ)..(H:ℝ), f t) := by
  let δ (ε : ℚ) := ε/(2*(H+1))
  have δpos (ε : ℚ) (p : 0 < ε) : 0 < δ ε := div_pos p (by linarith)
  let grid (ε : ℚ) (p : 0 < ε) := Nat.find (dyadic_small (2*L*H^2) (show 0 < ε/2 by positivity))
  let S (ε : ℚ) (p : 0 < ε) (q : ℚ) :=
    if h : q ∈ Icc 0 H then (sample q h).get (δ ε) (δpos ε p) else ⟨0,0⟩
  refine ⟨fun ε p => quadrature (S ε p) L 0 H (grid ε p),fun ε p => ?_⟩
  have val (q : ℚ) (hq : q ∈ Icc 0 H) := (sample q hq).spec (δ ε) (δpos ε p)
  constructor
  · simpa only [Rat.cast_zero] using quadrature_sound (sample := S ε p) hL cont osc
      (fun q h => by simpa only [S,dif_pos h] using (val q h).1) (grid ε p) le_rfl hH le_rfl
  · have w := quadrature_width (L := L) (fun q h => show (S ε p q).width ≤ δ ε from by
        simpa only [S,dif_pos h] using (val q h).2) (grid ε p) (a := 0) le_rfl hH le_rfl
    simp only [sub_zero] at w
    have g : 2*L*H^2/2^(grid ε p) ≤ ε/2 := Nat.find_spec (dyadic_small (2*L*H^2) (show 0 < ε/2 by positivity))
    have eq : δ ε*(2*(H+1)) = ε := div_mul_cancel₀ _ (by linarith)
    nlinarith [δpos ε p]

@[macro_inline] def Evaluator.add {x y : ℝ} (X : Evaluator x) (Y : Evaluator y) : Evaluator (x+y) := by
  refine ⟨fun ε pos => (X.get (ε/2) (by positivity)).add (Y.get (ε/2) (by positivity)),fun ε pos => ?_⟩
  obtain ⟨⟨a,b⟩,w⟩ := X.spec (ε/2) (by positivity)
  obtain ⟨⟨c,d⟩,v⟩ := Y.spec (ε/2) (by positivity)
  exact ⟨by simpa [Box.add,Box.Holds] using And.intro (add_le_add a c) (add_le_add b d),
    by dsimp only [Box.width,Box.add] at *; linarith⟩

def Evaluator.constant (r : ℚ) : Evaluator (r:ℝ) :=
  ⟨fun _ _ => ⟨r,r⟩,fun _ p => ⟨⟨le_rfl,le_rfl⟩,by simpa [Box.width] using p.le⟩⟩

theorem exp_drop {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b-a := by
  have one := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [←Real.exp_add,show -a+(a-b) = -b by ring] at e
  nlinarith only [e,mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr one)]

@[macro_inline] def Evaluator.expNeg {x : ℝ} (hx : 0 ≤ x) (X : Evaluator x) : Evaluator (Real.exp (-x)) := by
  let base (ε : ℚ) (p : 0 < ε) := max 0 (X.get (ε/2) (by positivity)).lo
  have exact {z η : ℚ} (hp : 0 < η) : ∃ n, (expBox z n).width ≤ η := by
    have h := (expBox_converges z).eventually_lt_const (show (0:ℝ)<η by exact_mod_cast hp)
    obtain ⟨n,hn⟩ := h.exists
    exact ⟨n,by exact_mod_cast hn.le⟩
  let B (ε : ℚ) (p : 0 < ε) :=
    expBox (base ε p) (Nat.find (exact (z := base ε p) (show 0 < ε/2 by positivity)))
  refine ⟨fun ε p => ⟨(B ε p).lo-ε/2,(B ε p).hi⟩,fun ε p => ?_⟩
  have zpos : 0 ≤ base ε p := le_max_left _ _
  have e := expBox_spec zpos (Nat.find (exact (z := base ε p) (show 0 < ε/2 by positivity)))
  change (B ε p).Holds _ at e
  have prec : (B ε p).width ≤ ε/2 := Nat.find_spec (exact (z := base ε p) (show 0 < ε/2 by positivity))
  have h := X.spec (ε/2) (by positivity)
  have zle : (base ε p:ℝ) ≤ x := by
    dsimp only [base]; rw [Rat.cast_max,Rat.cast_zero]; exact max_le hx h.1.1
  have dist : x-(base ε p:ℝ) ≤ (ε:ℝ)/2 := by
    have lo := le_max_right 0 (X.get (ε/2) (by positivity)).lo
    change _ ≤ base ε p at lo
    have l : ((X.get (ε/2) (by positivity)).lo:ℝ) ≤ base ε p := by exact_mod_cast lo
    have width : ((X.get (ε/2) (by positivity)).hi:ℝ) - (X.get (ε/2) (by positivity)).lo ≤ (ε:ℝ)/2 := by exact_mod_cast h.2
    linarith [h.1.2]
  refine ⟨⟨?_,(Real.exp_le_exp.mpr (neg_le_neg zle)).trans e.2⟩,?_⟩
  · push_cast
    linarith [e.1,exp_drop (by exact_mod_cast zpos) zle]
  · dsimp only [Box.width] at prec ⊢; linarith

end Toromi.Lifetime.Arithmetic
