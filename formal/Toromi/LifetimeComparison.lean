import Toromi.GlobalControlPerturbation
import Mathlib.Topology.Semicontinuity.Basic

namespace Toromi.Lifetime
open Set

theorem comparison_absorption {A y x z : ℝ} (hA : 0 ≤ A) (_hy : 0 ≤ y) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hi : y^2 ≤ x*z) (hs : x ≤ 1/3) :
    -3*z+5*A*y+(5/2)*y^2-3*A^2*x ≤ -z/12 := by
  have h₁ := Real.sq_sqrt hx
  have h₂ := Real.sq_sqrt hz
  have hy' : y ≤ Real.sqrt x * Real.sqrt z := by
    have e : (Real.sqrt x * Real.sqrt z)^2 = x*z := by rw [mul_pow,h₁,h₂]
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg z,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg z)]
  have sq := sq_nonneg (6*A*Real.sqrt x - 5*Real.sqrt z)
  have hA' := mul_le_mul_of_nonneg_left hy' hA
  nlinarith [mul_le_mul_of_nonneg_right hs hz, congrArg (fun t => A^2*t) h₁]

/-- At a first contact both eventual weights fit in the potential. -/
theorem contact_bound {p q P Q C : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : P ≤ p) (hq : Q ≤ q) (bound : |p-q|+p ≤ C) : |P-Q| ≤ C := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self (p-q), neg_le_abs (p-q), abs_nonneg (p-q)]

/-- Data used by the stopping argument for a nonincreasing lifetime weight.
The last property expresses the finite-endpoint breakdown criterion. -/
structure LifetimeWeight where
  live : ℝ → Prop
  weight : ℝ → ℝ
  terminal : ℝ
  nonneg : 0 ≤ terminal
  le_one : terminal ≤ 1
  lower : ∀ t, live t → terminal ≤ weight t
  approximate : ∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧ live t ∧ weight t < terminal+ε
  global_of_pos : 0 < terminal → ∀ t, 0 ≤ t → live t
  live_prefix : ∀ {s t}, 0 ≤ s → s ≤ t → live t → live s

private theorem first_contact {x : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hc : ContinuousOn x (Icc 0 T)) (h0 : x 0 < 1/3)
    (hit : ∃ t ∈ Icc 0 T, 1/3 ≤ x t) :
    ∃ t ∈ Icc 0 T, x t = 1/3 ∧ ∀ s ∈ Icc 0 t, x s ≤ 1/3 := by
  obtain ⟨t, ht, hxt⟩ := hit
  let S := Icc 0 T ∩ x ⁻¹' Ici (1/3)
  have compact : IsCompact S := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc _
  obtain ⟨m,hm⟩ := compact.exists_isLeast ⟨t,ht,hxt⟩
  have hmT := hm.1.1
  have pre : ∀ s ∈ Icc 0 m, x s ≤ 1/3 := by
    intro s hs
    by_contra! hh
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hs.1
      (hc.mono (Icc_subset_Icc_right (hs.2.trans hmT.2))) ⟨h0.le,hh.le⟩
    have hmv := hm.2 (show v ∈ S from ⟨⟨hv.1,hv.2.trans (hs.2.trans hmT.2)⟩,he.ge⟩)
    have : v = s := le_antisymm hv.2 (hs.2.trans hmv)
    subst v
    linarith
  exact ⟨m,hmT,le_antisymm (pre m ⟨hmT.1,le_rfl⟩) hm.1.2,pre⟩

/-- Stop on the common attained interval. A positive larger terminal weight
makes its entire trajectory available when approximating the smaller weight. -/
theorem lifetime_comparison (P Q : LifetimeWeight) (x : ℝ → ℝ) {C : ℝ}
    (h0 : 3*x 0 ≤ C) (hx : ∀ t, 0 ≤ t → 0 ≤ x t)
    (hc : ∀ T, 0 ≤ T → P.live T → Q.live T → ContinuousOn x (Icc 0 T))
    (localBound : ∀ T, 0 ≤ T → P.live T → Q.live T → (∀ s ∈ Icc 0 T, x s ≤ 1/3) →
      |P.weight T-Q.weight T|+3*P.weight T*x T ≤ C) :
    |P.terminal-Q.terminal| ≤ C := by
  have hC : 0 ≤ C := by linarith [hx 0 le_rfl]
  by_cases start : 1/3 ≤ x 0
  · rw [abs_le]
    constructor <;> linarith [P.nonneg,Q.nonneg,P.le_one,Q.le_one]
  have atTime (t : ℝ) (ht : 0 ≤ t) (hp : P.live t) (hq : Q.live t) :
      |P.terminal-Q.terminal| ≤ C ∨ |P.weight t-Q.weight t| ≤ C := by
    by_cases hit : ∃ s ∈ Icc 0 t, 1/3 ≤ x s
    · obtain ⟨s,hs,he,hpre⟩ := first_contact ht (hc t ht hp hq) (lt_of_not_ge start) hit
      have ps := P.live_prefix hs.1 hs.2 hp
      have qs := Q.live_prefix hs.1 hs.2 hq
      have b := localBound s hs.1 ps qs hpre
      rw [he] at b
      exact Or.inl (contact_bound P.nonneg Q.nonneg (P.lower s ps) (Q.lower s qs) (by linarith))
    · push Not at hit
      have b := localBound t ht hp hq (fun s hs => (hit s hs).le)
      exact Or.inr (by linarith [mul_nonneg (P.nonneg.trans (P.lower t hp)) (hx t ht)])
  by_contra! bad
  rcases le_total P.terminal Q.terminal with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at bad
    obtain ⟨t,ht,hp,small⟩ := P.approximate (Q.terminal-P.terminal-C) (by linarith)
    have hq := Q.global_of_pos (by linarith [P.nonneg]) t ht
    have gap := (atTime t ht hp hq).resolve_left (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)
    linarith [(abs_le.mp gap).1, Q.lower t hq]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at bad
    obtain ⟨t,ht,hq,small⟩ := Q.approximate (P.terminal-Q.terminal-C) (by linarith)
    have hp := P.global_of_pos (by linarith [Q.nonneg]) t ht
    have gap := (atTime t ht hp hq).resolve_left (by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
    linarith [(abs_le.mp gap).2, P.lower t hp]

/-- A finite reference may stop at H even when the exact trajectory ends earlier.
On an attained H the terminal estimate follows from restart and exact Lipschitz. -/
theorem finite_comparison (Q : LifetimeWeight) (x p : ℝ → ℝ) {H C B : ℝ}
    (hH : 0 ≤ H) (hC : 3*x 0 ≤ C) (hx : ∀ t, 0 ≤ t → 0 ≤ x t)
    (hB : 0 ≤ B) (hB1 : B ≤ 1) (hp : 0 ≤ p H) (hp1 : p H ≤ 1)
    (mono : AntitoneOn p (Icc 0 H))
    (cont : ∀ T ∈ Icc 0 H, Q.live T → ContinuousOn x (Icc 0 T))
    (localBound : ∀ T ∈ Icc 0 H, Q.live T → (∀ s ∈ Icc 0 T, x s ≤ 1/3) →
      |p T-Q.weight T|+3*p T*x T ≤ C)
    (terminal : Q.live H → |Q.terminal - p H*B| ≤ |p H-Q.weight H|+3*p H*x H) :
    |Q.terminal - p H*B| ≤ C := by
  have end0 := mul_nonneg hp hB
  have end1 := (mul_le_of_le_one_right hp hB1).trans hp1
  by_cases start : 1/3 ≤ x 0
  · rw [abs_le]
    constructor <;> linarith [Q.nonneg,Q.le_one]
  have stop (T : ℝ) (hT : T ∈ Icc 0 H) (live : Q.live T) :
      |Q.terminal - p H*B| ≤ C ∨ |p T-Q.weight T|+3*p T*x T ≤ C := by
    by_cases hit : ∃ s ∈ Icc 0 T, 1/3 ≤ x s
    · obtain ⟨s,hs,he,hpre⟩ := first_contact hT.1 (cont T hT live) (lt_of_not_ge start) hit
      have sb : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans hT.2⟩
      have sl := Q.live_prefix hs.1 hs.2 live
      have bound := localBound s sb sl hpre
      rw [he] at bound
      rw [abs_sub_comm Q.terminal]
      exact Or.inl (contact_bound end0 Q.nonneg
        ((mul_le_of_le_one_right hp hB1).trans (mono sb ⟨hH,le_rfl⟩ sb.2))
        (Q.lower s sl) (by linarith))
    · push Not at hit
      exact Or.inr (localBound T hT live (fun s hs => (hit s hs).le))
  by_cases live : Q.live H
  · exact (stop H ⟨hH,le_rfl⟩ live).elim id (fun h => (terminal live).trans h)
  have q0 : Q.terminal = 0 := le_antisymm (le_of_not_gt (fun h => live (Q.global_of_pos h H hH))) Q.nonneg
  by_contra! bad
  have gap := bad
  rw [q0,zero_sub,abs_neg,abs_of_nonneg end0] at gap
  obtain ⟨t,ht,ltime,small⟩ := Q.approximate (p H*B-C) (by linarith)
  have tH : t ≤ H := le_of_not_gt (fun h => live (Q.live_prefix hH h.le ltime))
  have pt := mono ⟨ht,tH⟩ ⟨hH,le_rfl⟩ tH
  have b := (stop t ⟨ht,tH⟩ ltime).resolve_left (not_le.mpr bad)
  rw [q0,zero_add] at small
  linarith [le_abs_self (p t-Q.weight t),mul_nonneg (hp.trans pt) (hx t ht),
    mul_le_of_le_one_right hp hB1]

end Toromi.Lifetime
