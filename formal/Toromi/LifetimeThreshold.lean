import Toromi.LifetimeGlobal

namespace Toromi.Lifetime
open GlobalControl Sobolev PeriodicStability SuccessorProcedure Set MeasureTheory
noncomputable section

private theorem threshold_barrier {X Y Z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (cx : ContinuousOn X (Icc 0 T)) (cy : ContinuousOn Y (Icc 0 T))
    (cz : ContinuousOn Z (Icc 0 T)) (xn : ∀ t, 0 ≤ X t) (zn : ∀ t, 0 ≤ Z t)
    (interp : ∀ t, Y t ^ 2 ≤ X t * Z t) (init : X 0 < 2)
    (law : ∀ s ∈ Icc 0 T, X s + (∫ r in 0..s, Z r) ≤ X 0 + ∫ r in 0..s, Y r ^ 2 / 2) :
    X T ≤ X 0 ∧ (∫ r in 0..T, Y r ^ 2) ≤ 2 * (X 0)^2 / (2-X 0) := by
  have integrate {s c : ℝ} (hs : s ∈ Icc 0 T) (pre : ∀ r ∈ Icc 0 s, X r ≤ c) :
      (∫ r in 0..s, Y r ^ 2) ≤ c * ∫ r in 0..s, Z r := by
    have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (μ := volume) hs.1
      (((cy.mono sub).pow 2).intervalIntegrable_of_Icc hs.1)
      (((cz.mono sub).const_mul c).intervalIntegrable_of_Icc hs.1)
      (fun r hr => (interp r).trans (mul_le_mul_of_nonneg_right (pre r hr) (zn r)))
  have drop {s : ℝ} (hs : s ∈ Icc 0 T) (pre : ∀ r ∈ Icc 0 s, X r ≤ 2) : X s ≤ X 0 := by
    have cmp := integrate hs pre
    have l := law s hs
    rw [intervalIntegral.integral_div] at l
    linarith
  have safe : ∀ r ∈ Icc 0 T, X r < 2 := by
    intro r hr
    by_contra! hit
    let S := Icc 0 T ∩ X ⁻¹' Ici 2
    have compact : IsCompact S := cx.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc _
    obtain ⟨m,hm⟩ := compact.exists_isLeast ⟨r,hr,hit⟩
    have pre : ∀ s ∈ Icc 0 m, X s ≤ 2 := by
      intro s hs
      by_contra! hh
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hs.1
        (cx.mono (Icc_subset_Icc_right (hs.2.trans hm.1.1.2))) ⟨init.le,hh.le⟩
      have hmv := hm.2 (show v ∈ S from ⟨⟨hv.1,hv.2.trans (hs.2.trans hm.1.1.2)⟩,he.ge⟩)
      have : v = s := le_antisymm hv.2 (hs.2.trans hmv)
      subst v
      linarith
    exact (not_le_of_gt init) (hm.1.2.trans (drop hm.1.1 pre))
  have cap (s : ℝ) (hs : s ∈ Icc 0 T) : X s ≤ X 0 :=
    drop hs fun r hr => (safe r ⟨hr.1,hr.2.trans hs.2⟩).le
  have full : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  refine ⟨cap T full,(le_div_iff₀ (sub_pos.mpr init)).mpr ?_⟩
  have cmp := integrate full cap
  have l := law T full
  rw [intervalIntegral.integral_div] at l
  have diss : (∫ r in 0..T, Z r) ≤ X 0 + (∫ r in 0..T, Y r ^ 2)/2 := by linarith [xn T]
  nlinarith only [cmp,mul_le_mul_of_nonneg_left diss (xn 0)]

/-- A strict inverse-Wiener entry controls every later attained prefix. -/
theorem strict_entry_tail (v : State) {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit v) (b+T)) (init : minusOne (PeriodicIVP.flow.value v b).val < 2) :
    let x := minusOne (PeriodicIVP.flow.value v b).val
    minusOne (PeriodicIVP.flow.value v (b+T)).val ≤ x ∧
    (∫ r in 0..T, flowDensity v (b+r)) ≤ 2*x^2/(2-x) := by
  let f (s : ℝ) := PeriodicIVP.flow.value v (b+s)
  have c := self_masses v hb hT live
  simpa only [f,flowDensity,add_zero] using threshold_barrier (X := fun s => minusOne (f s).val)
    (Y := fun s => wiener (f s).val) (Z := fun s => plusOne (f s).val) hT c.1 c.2.1 c.2.2
    (fun _ => tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun _ => tsum_nonneg fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    (fun r => wiener_interpolation (f r)) (by simpa [f] using init)
    (fun s hs => self_integrated v hb hs.1 (fun n hn => (add_le_add (le_refl b) hs.2).trans_lt (live n hn)))

theorem lower_of_strict_entry (v : State) {b : ℝ} (hb : b ∈ (flowPrefix v).attained)
    (init : minusOne (PeriodicIVP.flow.value v b).val < 2) :
    let x := minusOne (PeriodicIVP.flow.value v b).val
    Real.exp (-(flowAction v b + 2*x^2/(2-x))) ≤ observable v := by
  let x := minusOne (PeriodicIVP.flow.value v b).val
  apply lower_bound
  intro t ht
  apply Real.exp_le_exp.mpr ∘ neg_le_neg
  by_cases early : t ≤ b
  · have h := (flowPrefix v).mono ht hb early
    change flowAction v t ≤ flowAction v b at h
    exact h.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr init.le)))
  · have bt := le_of_not_ge early
    have tail := (strict_entry_tail v hb.1 (sub_nonneg.mpr bt) (by simpa using ht.2) init).2
    rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel] at tail
    change flowAction v t ≤ _
    rw [action_split v hb.1 bt ht.2]
    exact add_le_add le_rfl tail

theorem global_of_strict_entry (v : State) {b : ℝ} (hb : b ∈ (flowPrefix v).attained)
    (init : minusOne (PeriodicIVP.flow.value v b).val < 2) : PeriodicIVP.flow.limit v = none :=
  global_of_pos v ((Real.exp_pos _).trans_le (lower_of_strict_entry v hb init))

/-- The energy argument separates the squared lattice embedding constant from
the entry radius. The horizon is an attained physical time. -/
theorem entry_on_prefix_of_negative_h1 {L ε h : ℝ} (hL : 0 < L)
    (embed : ∀ w : State, minusOne w.val ≤ Real.sqrt L * sizeAt 1 w.val)
    (v : State) (he : 0 < ε) (hh : 0 ≤ h) (live : before (PeriodicIVP.flow.limit v) h)
    (time : L*(FixedReceiver.l2 v.val)^2/2 < h*ε^2) :
    ∃ s ∈ Icc 0 h, minusOne (PeriodicIVP.flow.value v s).val < ε := by
  by_contra! bad
  let E (s : ℝ) := (sizeAt 1 (PeriodicIVP.flow.value v s).val)^2
  have ce : ContinuousOn E (Icc 0 h) := (sobolev_path _ v (by decide : 1≤3) hh live).pow 2
  have low (s : ℝ) (hs : s ∈ Icc 0 h) : ε^2/L ≤ E s := by
    have b := pow_le_pow_left₀ he.le ((bad s hs).trans (embed _)) 2
    rw [mul_pow,Real.sq_sqrt hL.le] at b
    exact (div_le_iff₀ hL).mpr (by simpa [E,mul_comm] using b)
  have pay := intervalIntegral.integral_mono_on (μ := volume) hh
    (continuous_const.intervalIntegrable _ _) (ce.intervalIntegrable_of_Icc hh) low
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at pay
  have bal := FlowEnergy.balance v le_rfl hh live
  rw [PeriodicIVP.flow.initial] at bal
  change _ + 2*(∫ s in (0:ℝ)..h,E s) = (FixedReceiver.l2 v.val)^2 at bal
  rw [←mul_div_assoc] at pay
  have cost := (div_le_iff₀ hL).mp pay
  have budget : 2*(∫ s in (0:ℝ)..h,E s) ≤ (FixedReceiver.l2 v.val)^2 := by
    linarith only [bal,sq_nonneg (FixedReceiver.l2 (PeriodicIVP.flow.value v h).val)]
  nlinarith only [cost,mul_le_mul_of_nonneg_left budget hL.le,time]

theorem finite_endpoint_of_negative_h1 {L : ℝ} (hL : 0 < L)
    (embed : ∀ w : State, minusOne w.val ≤ Real.sqrt L * sizeAt 1 w.val)
    (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) :
    m ≤ (L/8) * (FixedReceiver.l2 v.val)^2 := by
  by_contra! gt
  obtain ⟨h,hlo,hhi⟩ := exists_between gt
  have hh : 0 ≤ h := (by positivity : 0 ≤ (L/8) * (FixedReceiver.l2 v.val)^2).trans hlo.le
  have live : before (PeriodicIVP.flow.limit v) h := by simp [before,hm,hhi]
  obtain ⟨b,hb,small⟩ := entry_on_prefix_of_negative_h1 hL embed v (ε := 2)
    (by norm_num) hh live (by linarith only [hlo])
  have g := global_of_strict_entry v (b := b) ⟨hb.1,fun n hn => hb.2.trans_lt (live n hn)⟩ small
  simp [hm] at g

theorem finite_endpoint_bound_strict (v : State) {m : ℝ} (hm : PeriodicIVP.flow.limit v = some m) :
    m ≤ (52/8) * (FixedReceiver.l2 v.val)^2 :=
  finite_endpoint_of_negative_h1 (by norm_num : (0:ℝ)<52) negative_h1 v hm

end
end Toromi.Lifetime
