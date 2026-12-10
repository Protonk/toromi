import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Toromi.Lifetime
open Set
noncomputable section

/-- Only actions at attained times enter the lifetime observable. -/
structure PrefixAction where
  attained : Set ℝ
  action : ℝ → ℝ
  zero_mem : 0 ∈ attained
  time_nonneg : ∀ t ∈ attained, 0 ≤ t
  action_zero : action 0 = 0
  mono : MonotoneOn action attained

def weights (P : PrefixAction) := (fun t => Real.exp (-P.action t)) '' P.attained

def G (P : PrefixAction) := sInf (weights P)

theorem weight_one (P : PrefixAction) : 1 ∈ weights P :=
  ⟨0, P.zero_mem, by simp [P.action_zero]⟩

theorem weights_bounded (P : PrefixAction) : BddBelow (weights P) :=
  ⟨0, by rintro _ ⟨t, _, rfl⟩; exact (Real.exp_pos _).le⟩

theorem G_nonneg (P : PrefixAction) : 0 ≤ G P :=
  le_csInf ⟨1, weight_one P⟩ (by rintro _ ⟨t, _, rfl⟩; exact (Real.exp_pos _).le)

theorem G_le_one (P : PrefixAction) : G P ≤ 1 :=
  csInf_le (weights_bounded P) (weight_one P)

theorem G_le_prefix (P : PrefixAction) {t : ℝ} (ht : t ∈ P.attained) :
    G P ≤ Real.exp (-P.action t) :=
  csInf_le (weights_bounded P) ⟨t, ht, rfl⟩

theorem lower_bound (P : PrefixAction) {c : ℝ}
    (h : ∀ t ∈ P.attained, c ≤ Real.exp (-P.action t)) : c ≤ G P :=
  le_csInf ⟨1, weight_one P⟩ (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

theorem G_pos_iff_bounded (P : PrefixAction) :
    0 < G P ↔ ∃ C, ∀ t ∈ P.attained, P.action t ≤ C := by
  constructor
  · intro h
    refine ⟨-Real.log (G P), fun t ht => ?_⟩
    have := Real.log_le_log h (G_le_prefix P ht)
    rw [Real.log_exp] at this
    linarith
  · rintro ⟨C, h⟩
    exact (Real.exp_pos (-C)).trans_le (lower_bound P fun t ht =>
      Real.exp_le_exp.mpr (neg_le_neg (h t ht)))

theorem restart (P Q : PrefixAction) {t : ℝ} (ht : t ∈ P.attained)
    (domain : ∀ s, 0 ≤ s → (s ∈ Q.attained ↔ t+s ∈ P.attained))
    (add : ∀ s ∈ Q.attained, P.action (t+s) = P.action t + Q.action s) :
    G P = Real.exp (-P.action t) * G Q := by
  let c := Real.exp (-P.action t)
  have cp : 0 < c := Real.exp_pos _
  have eqw (s : ℝ) (hs : s ∈ Q.attained) :
      Real.exp (-P.action (t+s)) = c * Real.exp (-Q.action s) := by
    rw [add s hs, neg_add, Real.exp_add]
  apply le_antisymm
  · rw [mul_comm]
    apply (div_le_iff₀ cp).mp
    apply lower_bound Q
    intro s hs
    apply (div_le_iff₀ cp).mpr
    simpa [eqw s hs, mul_comm] using G_le_prefix P ((domain s (Q.time_nonneg s hs)).mp hs)
  · apply lower_bound P
    intro r hr
    by_cases earlier : r ≤ t
    · exact (mul_le_of_le_one_right cp.le (G_le_one Q)).trans
        (Real.exp_le_exp.mpr (neg_le_neg (P.mono hr ht earlier)))
    · have hn : 0 ≤ r-t := by linarith
      have hd : r-t ∈ Q.attained := (domain _ hn).mpr (by simpa using hr)
      have h := mul_le_mul_of_nonneg_left (G_le_prefix Q hd) cp.le
      rw [← eqw _ hd] at h
      simpa using h

end
end Toromi.Lifetime
