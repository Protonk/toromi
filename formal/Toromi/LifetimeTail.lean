import Toromi.LifetimeFlow

namespace Toromi.Lifetime
open GlobalControl Sobolev PeriodicStability SuccessorProcedure Set MeasureTheory
noncomputable section

private theorem barrier {X Y Z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (cx : ContinuousOn X (Icc 0 T)) (cy : ContinuousOn Y (Icc 0 T))
    (cz : ContinuousOn Z (Icc 0 T)) (xn : ∀ t, 0 ≤ X t) (zn : ∀ t, 0 ≤ Z t)
    (interp : ∀ t, Y t ^ 2 ≤ X t * Z t) (init : X 0 < 1)
    (law : ∀ s ∈ Icc 0 T, X s + (∫ r in 0..s, Z r) ≤ X 0 + ∫ r in 0..s, Y r ^ 2 / 2) :
    X T < 1 ∧ (∫ r in 0..T, Y r ^ 2) ≤ 2 * X 0 := by
  have paid {s : ℝ} (hs : s ∈ Icc 0 T) (pre : ∀ r ∈ Icc 0 s, X r ≤ 1) :
      X s + (∫ r in 0..s, Y r ^ 2)/2 ≤ X 0 := by
    have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have cmp := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (((cy.mono sub).pow 2).intervalIntegrable_of_Icc hs.1) ((cz.mono sub).intervalIntegrable_of_Icc hs.1)
      (fun r hr => (interp r).trans ((mul_le_mul_of_nonneg_right (pre r hr) (zn r)).trans_eq (one_mul _)))
    have l := law s hs
    rw [intervalIntegral.integral_div] at l
    change (∫ r in 0..s, Y r ^ 2) ≤ _ at cmp
    linarith
  have safe : ∀ r ∈ Icc 0 T, X r < 1 := by
    intro r hr
    by_contra! hit
    let S := Icc 0 T ∩ X ⁻¹' Ici 1
    have compact : IsCompact S := cx.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc _
    obtain ⟨m,hm⟩ := compact.exists_isLeast ⟨r,hr,hit⟩
    have hmT := hm.1.1
    have pre : ∀ s ∈ Icc 0 m, X s ≤ 1 := by
      intro s hs
      by_contra! hh
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hs.1
        (cx.mono (Icc_subset_Icc_right (hs.2.trans hmT.2))) ⟨init.le,hh.le⟩
      have hmv := hm.2 (show v ∈ S from ⟨⟨hv.1,hv.2.trans (hs.2.trans hmT.2)⟩,he.ge⟩)
      have : v = s := le_antisymm hv.2 (hs.2.trans hmv)
      subst v
      linarith
    have p := paid hmT pre
    have nn := intervalIntegral.integral_nonneg (μ := volume) hmT.1 (fun r _ => sq_nonneg (Y r))
    have one : 1 ≤ X m := hm.1.2
    linarith
  have h := paid ⟨hT,le_rfl⟩ (fun r hr => (safe r hr).le)
  exact ⟨safe T ⟨hT,le_rfl⟩,by linarith [xn T]⟩

theorem small_tail (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (b+T)) (init : minusOne (PeriodicIVP.flow.value v b).val < 1) :
    minusOne (PeriodicIVP.flow.value v (b+T)).val < 1 ∧
    (∫ r in 0..T, flowDensity v (b+r)) ≤ 2 * minusOne (PeriodicIVP.flow.value v b).val := by
  let f (s : ℝ) := PeriodicIVP.flow.value v (b+s)
  have c := self_masses v hb hT live
  simpa only [f,flowDensity,add_zero] using barrier (X := fun s => minusOne (f s).val)
    (Y := fun s => wiener (f s).val) (Z := fun s => plusOne (f s).val) hT c.1 c.2.1 c.2.2
    (fun _ => tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun _ => tsum_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    (fun r => wiener_interpolation (f r)) (by simpa [f] using init)
    (fun s hs => self_integrated v hb hs.1 (fun n hn => (add_le_add (le_refl b) hs.2).trans_lt (live n hn)))

theorem action_bound_of_small_entry (v : State) {b : ℝ} (hb : b ∈ (flowPrefix v).attained)
    (init : minusOne (PeriodicIVP.flow.value v b).val < 1) {t : ℝ} (ht : t ∈ (flowPrefix v).attained) :
    flowAction v t ≤ flowAction v b + 2 * minusOne (PeriodicIVP.flow.value v b).val := by
  by_cases early : t ≤ b
  · have h := (flowPrefix v).mono ht hb early
    change flowAction v t ≤ flowAction v b at h
    have nn : 0 ≤ minusOne (PeriodicIVP.flow.value v b).val :=
      tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
    linarith
  have bt := le_of_not_ge early
  have tail := (small_tail v hb.1 (sub_nonneg.mpr bt) (by simpa using ht.2) init).2
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel] at tail
  rw [action_split v hb.1 bt ht.2]
  linarith

theorem lower_of_small_entry (v : State) {b : ℝ} (hb : b ∈ (flowPrefix v).attained)
    (init : minusOne (PeriodicIVP.flow.value v b).val < 1) :
    Real.exp (-(flowAction v b + 2 * minusOne (PeriodicIVP.flow.value v b).val)) ≤ observable v :=
  lower_bound _ fun _ ht => Real.exp_le_exp.mpr (neg_le_neg (action_bound_of_small_entry v hb init ht))

theorem pos_of_small_entry (v : State) {b : ℝ} (hb : b ∈ (flowPrefix v).attained)
    (init : minusOne (PeriodicIVP.flow.value v b).val < 1) : 0 < observable v :=
  (Real.exp_pos _).trans_le (lower_of_small_entry v hb init)

end
end Toromi.Lifetime
