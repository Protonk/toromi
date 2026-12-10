import Toromi.LifetimeRational
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Toromi.Lifetime.Arithmetic
open Set MeasureTheory

def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩

def cell (v : Box) (L a b : ℚ) : Box :=
  let h := b-a
  ⟨h*(v.lo-L*h),h*(v.hi+L*h)⟩

/-- Uniform dyadic subdivision. Only rational clocks and rational endpoints
pass through this computation. The caller can refine the samples separately. -/
def quadrature (sample : ℚ → Box) (L : ℚ) (a b : ℚ) : ℕ → Box
  | 0 => cell (sample a) L a b
  | n+1 =>
    let m := (a+b)/2
    (quadrature sample L a m n).add (quadrature sample L m b n)

theorem quadrature_sound {f : ℝ → ℝ} {H L : ℚ} (hL : 0 ≤ L)
    (cont : ContinuousOn f (Icc 0 (H:ℝ)))
    (osc : ∀ x ∈ Icc 0 (H:ℝ), ∀ y ∈ Icc x (H:ℝ), |f y - f x| ≤ L*(y-x))
    {sample : ℚ → Box} (valid : ∀ q ∈ Icc 0 H, (sample q).Holds (f q))
    (n : ℕ) {a b : ℚ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ H) :
    (quadrature sample L a b n).Holds (∫ x in (a:ℝ)..(b:ℝ), f x) := by
  induction n generalizing a b with
  | zero =>
    have A : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have AB : (a:ℝ) ≤ b := by exact_mod_cast ab
    have B : (b:ℝ) ≤ H := by exact_mod_cast hb
    have LL : 0 ≤ (L:ℝ) := by exact_mod_cast hL
    have fi := (cont.mono (Icc_subset_Icc A B)).intervalIntegrable_of_Icc (μ := volume) AB
    have point (x : ℝ) (hx : x ∈ Icc (a:ℝ) b) :
        (sample a).lo - (L:ℝ)*(b-a) ≤ f x ∧ f x ≤ (sample a).hi + (L:ℝ)*(b-a) := by
      have o := abs_le.mp (osc a ⟨A,AB.trans B⟩ x ⟨hx.1,hx.2.trans B⟩)
      have c := valid a ⟨ha,ab.trans hb⟩
      have up := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 (a:ℝ)) LL
      exact ⟨by linarith [c.1,o.1],by linarith [c.2,o.2]⟩
    have low := intervalIntegral.integral_mono_on (μ := volume) AB
      (continuous_const.intervalIntegrable _ _) fi (fun x hx => (point x hx).1)
    have high := intervalIntegral.integral_mono_on (μ := volume) AB fi
      (continuous_const.intervalIntegrable _ _) (fun x hx => (point x hx).2)
    simpa only [quadrature,cell,Box.Holds,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,
      intervalIntegral.integral_const,smul_eq_mul] using And.intro low high
  | succ n ih =>
    let m := (a+b)/2
    have am : a ≤ m := by dsimp [m]; linarith
    have mb : m ≤ b := by dsimp [m]; linarith
    have A : 0 ≤ (a:ℝ) := by exact_mod_cast ha
    have B : (b:ℝ) ≤ H := by exact_mod_cast hb
    have AM : (a:ℝ) ≤ m := by exact_mod_cast am
    have MB : (m:ℝ) ≤ b := by exact_mod_cast mb
    have eq := intervalIntegral.integral_add_adjacent_intervals
      ((cont.mono (Icc_subset_Icc A (MB.trans B))).intervalIntegrable_of_Icc (μ := volume) AM)
      ((cont.mono (Icc_subset_Icc (A.trans AM) B)).intervalIntegrable_of_Icc (μ := volume) MB)
    obtain ⟨l,u⟩ := ih ha am (mb.trans hb)
    obtain ⟨v,w⟩ := ih (ha.trans am) mb hb
    change ((quadrature sample L a m n).add (quadrature sample L m b n)).Holds _
    simpa only [Box.Holds,Box.add,Rat.cast_add,←eq] using And.intro (add_le_add l v) (add_le_add u w)

theorem quadrature_width {H L δ : ℚ} {sample : ℚ → Box} (precision : ∀ q ∈ Icc 0 H, (sample q).width ≤ δ)
    (n : ℕ) {a b : ℚ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ H) :
    (quadrature sample L a b n).width ≤ (b-a)*δ + 2*L*(b-a)^2/2^n := by
  induction n generalizing a b with
  | zero =>
    have h := mul_le_mul_of_nonneg_left (precision a ⟨ha,ab.trans hb⟩) (sub_nonneg.mpr ab)
    dsimp only [Box.width,quadrature,cell] at h ⊢
    norm_num
    linarith
  | succ n ih =>
    let m := (a+b)/2
    have am : a ≤ m := by dsimp [m]; linarith
    have mb : m ≤ b := by dsimp [m]; linarith
    have l := ih ha am (mb.trans hb)
    have r := ih (ha.trans am) mb hb
    change ((quadrature sample L a m n).add (quadrature sample L m b n)).width ≤ _
    rw [show ∀ A B : Box, (A.add B).width = A.width+B.width from fun _ _ => by dsimp [Box.add,Box.width]; ring]
    refine (add_le_add l r).trans_eq ?_
    rw [pow_succ]
    dsimp [m]; ring

end Toromi.Lifetime.Arithmetic
