import Toromi.Handoff
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Toromi.HandoffBudget
open Handoff Set Filter
open scoped Topology
noncomputable section

def offset (dropped : Bool) : ℝ := if dropped then 1 else 2
def rate (dropped : Bool) := if dropped then growth 1 1 1 else growth 2 3 5
def credit (initial elapsed : ℝ) := initial - 80*elapsed
def radius (dropped : Bool) (initial elapsed : ℝ) := 1 / credit initial elapsed - offset dropped

theorem clock (c s t : ℝ) : credit (credit c s) t = credit c (s+t) := by unfold credit; ring

/-- The lost unit of offset pays for the discarded harmonic. This statement applies
to the same point in either ball, even when its position is unknown. -/
theorem switch {X : Type*} [PseudoMetricSpace X] {u v w : X} {c t : ℝ}
    (h : dist u v ≤ radius false c t) (cost : dist v w ≤ 1) :
    dist u w ≤ radius true (credit c t) 0 := by
  have ch := change_center h cost
  rw [radius,show credit (credit c t) 0 = credit c t by simp [credit]]
  change dist u w ≤ 1 / credit c t - 1
  change dist u w ≤ 1 / credit c t - 2 + 1 at ch
  linarith

theorem majorant (dropped : Bool) {q : ℝ} (lo : 1 ≤ q) (hi : q ≤ 13/4) :
    rate dropped (q-offset dropped) < 80*q^2 := by
  have cap := mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hi)
  cases dropped <;> simp [rate,offset,growth] <;> nlinarith

/-- The hypothesis is the same upper-right slope information as in Handoff.comparison.
The check on the proposed duration involves only the incoming scalar and the clock. -/
theorem comparison (dropped : Bool) {E : ℝ → ℝ} {c T : ℝ}
    (hc : c ≤ 1) (room : 4/13 ≤ credit c T)
    (cont : ContinuousOn E (Icc 0 T)) (initial : E 0 ≤ radius dropped c 0)
    (slopeBound : ∀ x ∈ Ico 0 T, ∀ y > rate dropped (E x), ∃ᶠ t in 𝓝[>] x, slope E x t < y) :
    ∀ t ∈ Icc 0 T, E t ≤ radius dropped c t := by
  have bounds {x : ℝ} (hx : x ∈ Icc 0 T) : 4/13 ≤ credit c x ∧ credit c x ≤ 1 := by
    unfold credit at *
    constructor <;> linarith [hx.1,hx.2]
  have derivative {x : ℝ} (hx : x ∈ Icc 0 T) :
      HasDerivAt (radius dropped c) (80*(1/credit c x)^2) x := by
    have pos : 0 < credit c x := by linarith [(bounds hx).1]
    have den : HasDerivAt (credit c) (-80) x := by
      change HasDerivAt (fun t : ℝ => c-80*t) (-80) x
      simpa using (((hasDerivAt_id x).const_mul 80).const_sub c)
    have d := (den.fun_inv pos.ne').sub_const (offset dropped)
    change HasDerivAt (fun t => 1 / credit c t - offset dropped) _ x
    rw [show 80*(1/credit c x)^2 = -(-80)/(credit c x)^2 by field_simp]
    simpa only [one_div] using d
  apply image_le_of_liminf_slope_right_lt_deriv_boundary' cont slopeBound initial
    (fun x hx => (derivative hx).continuousAt.continuousWithinAt)
    (fun x hx => (derivative ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
  intro x hx equal
  obtain ⟨low,high⟩ := bounds ⟨hx.1,hx.2.le⟩
  have pos : 0 < credit c x := by linarith
  rw [equal]
  exact majorant dropped ((le_div_iff₀ pos).mpr (by linarith))
    ((div_le_iff₀ pos).mpr (by linarith))

/-- This joined scalar comparison preserves the physical origin of each error.
For a solution u and switch a, first t measures u(t) against v, and second s
measures u(a+s) against w. The metric switch above supplies the link. -/
theorem two_handoffs (first second : ℝ → ℝ)
    (cont₁ : ContinuousOn first (Icc 0 (1/1024)))
    (cont₂ : ContinuousOn second (Icc 0 (1/1024)))
    (hi : first 0 ≤ 1/4) (link : second 0 ≤ first (1/2048) + 1)
    (s₁ : ∀ x ∈ Ico 0 (1/1024), ∀ y > rate false (first x), ∃ᶠ t in 𝓝[>] x, slope first x t < y)
    (s₂ : ∀ x ∈ Ico 0 (1/1024), ∀ y > rate true (second x), ∃ᶠ t in 𝓝[>] x, slope second x t < y) :
    (∀ t ∈ Icc 0 (1/1024), first t ≤ radius false (4/9) t) ∧
    (∀ s ∈ Icc 0 (1/1024), second s ≤ radius true (4/9) (1/2048+s)) := by
  have one := comparison false (c := 4/9) (by norm_num) (by norm_num [credit]) cont₁
    (by convert hi using 1; norm_num [radius,credit,offset]) s₁
  have atSwitch := one (1/2048) (by constructor <;> norm_num)
  have newInitial : second 0 ≤ radius true (credit (4/9) (1/2048)) 0 := by
    norm_num [radius,offset,credit] at atSwitch ⊢
    linarith
  have two := comparison true (by norm_num [credit]) (by norm_num [credit]) cont₂ newInitial s₂
  exact ⟨one,fun s hs => by simpa only [radius,clock] using two s hs⟩

/-- The two original published error profiles still hold at every real time.
The second comparison starts with the full advertised fresh radius 3/2. -/
theorem profiles {s : ℝ} (hs : s ∈ Icc 0 (1/1024)) :
    radius false (4/9) s ≤ firstRadius s ∧
    radius true (4/9) (1/2048+s) ≤ radius true (2/5) s ∧
    radius true (2/5) s ≤ secondRadius s := by
  have lo := hs.1
  have hi := hs.2
  have small := mul_nonneg lo (sub_nonneg.mpr hi)
  have p : 0 < credit (4/9) s := by unfold credit; linarith
  have p' : 0 < credit (2/5) s := by unfold credit; linarith
  refine ⟨?_,?_,?_⟩
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ p).mpr
    unfold firstRadius credit
    norm_num [offset]
    nlinarith
  · apply sub_le_sub_right
    apply one_div_le_one_div_of_le p'
    unfold credit
    linarith
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ p').mpr
    unfold secondRadius credit
    norm_num [offset]
    nlinarith

theorem values : radius false (4/9) (1/2048) = 218/467 ∧
    radius true (4/9) (3/2048) = 775/377 ∧ radius true (2/5) (1/1024) = 217/103 ∧
    4/13 ≤ credit (2/5) (1/1024) := by norm_num [radius,offset,credit]

/-- A receiver with only the advertised second ball can initialize its own credit. -/
theorem fresh {E : ℝ → ℝ} (cont : ContinuousOn E (Icc 0 (1/1024))) (hi : E 0 ≤ 3/2)
    (hs : ∀ x ∈ Ico 0 (1/1024), ∀ y > rate true (E x), ∃ᶠ t in 𝓝[>] x, slope E x t < y) :
    ∀ t ∈ Icc 0 (1/1024), E t ≤ radius true (2/5) t := by
  apply comparison true (by norm_num) values.2.2.2 cont _ hs
  convert hi using 1
  norm_num [radius,offset,credit]

end
end Toromi.HandoffBudget
