import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

namespace Toromi.Lifetime.Arithmetic
open Filter
open scoped Topology

/-- Outward rational interval. Width and membership are separate so that
natural-number arithmetic code does not carry proofs at runtime. -/
structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Box.Holds (b : Box) (x : ℝ) := (b.lo : ℝ) ≤ x ∧ x ≤ b.hi

def Box.width (b : Box) := b.hi - b.lo

def sqrtBox (x : ℚ) : ℕ → Box
  | 0 => ⟨0,max 1 x⟩
  | n+1 =>
    let box := sqrtBox x n
    let mid := (box.lo+box.hi)/2
    if mid^2 ≤ x then ⟨mid,box.hi⟩ else ⟨box.lo,mid⟩

private theorem bisect_spec (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    let B := sqrtBox x n
    0 ≤ B.lo ∧ B.lo^2 ≤ x ∧ x ≤ B.hi^2 ∧ B.lo ≤ B.hi ∧ B.width = max 1 x / 2^n := by
  induction n with
  | zero =>
    simp only [sqrtBox,Box.width,pow_zero,div_one,sub_zero]
    have hmax : 1 ≤ max 1 x := le_max_left _ _
    exact ⟨le_rfl,by simpa using hx,by nlinarith only [le_max_right 1 x,sq_nonneg (max 1 x - 1),hmax],
      (by linarith),trivial⟩
  | succ n ih =>
    let B := sqrtBox x n
    let m := (B.lo+B.hi)/2
    obtain ⟨nn,lo,hi,ord,w⟩ := ih
    change 0 ≤ B.lo at nn
    change B.lo ≤ B.hi at ord
    have left : B.lo ≤ m := by dsimp [m]; linarith
    have right : m ≤ B.hi := by dsimp [m]; linarith
    change B.hi-B.lo = _ at w
    have step : sqrtBox x (n+1) = if m^2 ≤ x then Box.mk m B.hi else Box.mk B.lo m := rfl
    dsimp only
    rw [step]
    by_cases b : m^2 ≤ x
    · simp only [if_pos b,Box.width]
      refine ⟨nn.trans left,b,hi,right,?_⟩
      rw [pow_succ,←div_div,←w]; dsimp only [m]; ring
    · simp only [if_neg b,Box.width]
      refine ⟨nn,lo,(le_of_not_ge b),left,?_⟩
      rw [pow_succ,←div_div,←w]; dsimp only [m]; ring

theorem sqrtBox_spec (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    (sqrtBox x n).Holds (Real.sqrt x) ∧ (sqrtBox x n).width = max 1 x / 2^n := by
  obtain ⟨nn,lo,hi,ord,w⟩ := bisect_spec x hx n
  have pos : (0:ℝ) ≤ x := by exact_mod_cast hx
  have sq := Real.sq_sqrt pos
  have r := Real.sqrt_nonneg (x:ℝ)
  have h₁ : (0:ℝ) ≤ (sqrtBox x n).lo := by exact_mod_cast nn
  have h₂ : (0:ℝ) ≤ (sqrtBox x n).hi := by exact_mod_cast nn.trans ord
  have l : ((sqrtBox x n).lo:ℝ)^2 ≤ x := by exact_mod_cast lo
  have u : (x:ℝ) ≤ ((sqrtBox x n).hi:ℝ)^2 := by exact_mod_cast hi
  exact ⟨⟨by nlinarith,by nlinarith⟩,w⟩

/-- Euler-product bounds for exp(−x), evaluated entirely in rationals. -/
def expBox (x : ℚ) (n : ℕ) : Box :=
  let m := (n+1 : ℚ)
  ⟨(max 0 (1-x/m))^(n+1), ((1+x/m)^(n+1))⁻¹⟩

theorem expBox_spec {x : ℚ} (hx : 0 ≤ x) (n : ℕ) : (expBox x n).Holds (Real.exp (-(x:ℝ))) := by
  let m : ℝ := n+1
  have hm : 0 < m := by dsimp [m]; positivity
  have pos : (0:ℝ) ≤ x := by exact_mod_cast hx
  have key (y : ℝ) : (Real.exp (y/m))^(n+1) = Real.exp y := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    change m * (y/m) = y
    field_simp
  unfold expBox Box.Holds
  push_cast
  constructor
  · rw [←key (-x)]
    apply pow_le_pow_left₀ (le_max_left ..)
    apply max_le (Real.exp_pos _).le
    have h := Real.add_one_le_exp (-(x:ℝ)/m)
    change 1 - (x:ℝ)/m ≤ _
    simpa only [neg_div,sub_eq_add_neg,add_comm] using h
  · rw [Real.exp_neg,←key x]
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp ((x:ℝ)/m)]

theorem expBox_converges (x : ℚ) :
    Tendsto (fun n => ((expBox x n).width:ℝ)) atTop (𝓝 0) := by
  have arg (y : ℝ) := (Real.tendsto_one_add_div_pow_exp y).comp (tendsto_add_atTop_nat 1)
  have upper := (arg (x:ℝ)).inv₀ (Real.exp_ne_zero _)
  have lower := arg (-(x:ℝ))
  have eventually : ∀ᶠ n : ℕ in atTop, (x:ℝ) ≤ n+1 := by
    obtain ⟨N,hN⟩ := exists_nat_ge (x:ℝ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have lim := upper.sub lower
  rw [Real.exp_neg,sub_self] at lim
  apply lim.congr'
  filter_upwards [eventually] with n hn
  simp only [Function.comp_apply,Box.width,expBox,Rat.cast_sub,Rat.cast_inv,Rat.cast_pow,Rat.cast_max,
    Rat.cast_one,Rat.cast_zero,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
  rw [max_eq_right (by rw [sub_nonneg,div_le_one (by positivity)]; exact hn)]
  ring_nf

end Toromi.Lifetime.Arithmetic
