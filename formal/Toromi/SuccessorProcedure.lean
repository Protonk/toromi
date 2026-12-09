import Toromi.JoinedInteraction
import Toromi.SuccessorStrong
import Toromi.Continuation

namespace Toromi.SuccessorProcedure
open FixedReceiver SuccessorBudget JoinedInteraction PeriodicStability Set Filter
open scoped Topology
noncomputable section

/-- Smooth compatible inputs lie in this regularity class. Strong paths take
values here on their domains. All times below are elapsed *physical* times. -/
abbrev State := {v : Field // admissible v ∧ regular 5 v}
def hilbert3 (v : State) :=
  pack 3 v.val (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)
abbrev center3 := SuccessorStrong.centerH

theorem norm_distance (v : State) : ‖hilbert3 v-center3‖ = distance3 v.val := by
  apply weighted_norm (s := 3) (a := v.val-JoinedInteraction.center)
  intro k
  change weighted 3 v.val k-weighted 3 JoinedInteraction.center k = weighted 3 (v.val-JoinedInteraction.center) k
  simp [weighted,smul_sub]

private theorem center_bound : ‖center3‖ ≤ 11 := by
  rw [weighted_norm (s := 3) (a := center) center3 (fun _ => rfl)]
  exact EndpointConversion.reference_estimates.2.2.1

def before (limit : Option ℝ) (s : ℝ) := ∀ m, limit = some m → s < m

private theorem earlier {limit : Option ℝ} {a b : ℝ} (hb : before limit b) (ab : a ≤ b) :
    before limit a := fun m hm => ab.trans_lt (hb m hm)

/-- Data of the local strong theory on existing prefixes. No positive numerical
duration, existence at a requested time, or successful update is an input. -/
structure PrefixLaws where
  value : State → ℝ → State
  limit : State → Option ℝ
  positive : ∀ v, before (limit v) 0
  initial : ∀ v, value v 0 = v
  alternative : ∀ v m, limit v = some m → ∀ C : ℝ, ∃ s ∈ Ico 0 m, C < ‖hilbert3 (value v s)‖
  continuous3 : ∀ v b, 0 ≤ b → before (limit v) b →
    ContinuousOn (fun s => distance3 (value v s).val) (Icc 0 b)
  slope3 : ∀ v s, 0 ≤ s → before (limit v) s →
    ∀ y > Handoff.growth 11 19 124 (distance3 (value v s).val),
    ∀ᶠ t in 𝓝[>] s, slope (fun x => distance3 (value v x).val) s t < y
  continuous2 : ∀ v b, 0 ≤ b → before (limit v) b →
    ContinuousOn (fun s => distance2 (value v s).val ^ 2) (Icc 0 b)
  energy2 : ∀ v s, 0 ≤ s → before (limit v) s → ∃ D : ℝ,
    HasDerivWithinAt (fun t => distance2 (value v t).val ^ 2) D (Ioi s) s ∧
    D ≤ 10 * distance2 (value v s).val ^ 2 + 20 * distance2 (value v s).val

/-- The partial path consults the maximal domain. Values used to represent the
trajectory away from this domain never appear in a successful return. -/
def path (P : PrefixLaws) (s : ℝ) (v : State) : Option State := by
  classical
  exact if 0 ≤ s ∧ before (P.limit v) s then some (P.value v s) else none

private theorem prefix3 (P : PrefixLaws) (v : State) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (window : a+b ≤ 2*tau) (existsAt : before (P.limit v) b)
    (hi : distance3 v.val ≤ h3Radius a) :
    distance3 (P.value v b).val ≤ h3Radius (a+b) := by
  have init : distance3 (P.value v 0).val ≤ h3Radius a := by rwa [P.initial]
  have h := Handoff.comparison (P.continuous3 v b hb existsAt) init
    (fun x hx z hz => (P.slope3 v x hx.1 (earlier existsAt hx.2.le) z hz).frequently)
    (speed := 512) (fun x hx => by
      have bound := h3_majorant (s := a+x) ⟨add_nonneg ha hx.1, by linarith [hx.2]⟩
      simpa only [h3Radius,sub_zero,mul_add,add_assoc] using bound)
    b ⟨hb,le_rfl⟩
  simpa [h3Radius,mul_add,add_assoc] using h

theorem through_horizon (P : PrefixLaws) (v : State) {a b : ℝ}
    (ha : 0 ≤ a) (window : a+b ≤ 2*tau) (hi : distance3 v.val ≤ h3Radius a) :
    before (P.limit v) b := by
  intro m hm
  by_contra! early
  obtain ⟨s,hs,huge⟩ := P.alternative v m hm (11+h3Radius (2*tau))
  have existsAt : before (P.limit v) s := by
    rintro t ht
    have eq := Option.some.inj (hm.symm.trans ht)
    exact eq ▸ hs.2
  have bound := prefix3 P v ha hs.1 (b := s) (by linarith [hs.2]) existsAt hi
  have tri := norm_le_insert' (hilbert3 (P.value v s)) center3
  rw [norm_distance] at tri
  unfold h3Radius at bound huge
  linarith [center_bound,hs.2]

theorem prefix2 (P : PrefixLaws) (v : State) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (window : a+b ≤ 2*tau) (existsAt : before (P.limit v) b)
    (hi : distance2 v.val ≤ l2Radius a) :
    distance2 (P.value v b).val ≤ l2Radius (a+b) := by
  classical
  have obs (x : ℝ) (hx : x ∈ Ico 0 b) := P.energy2 v x hx.1 (earlier existsAt hx.2.le)
  choose D hd hf using obs
  let deriv x := if h : x ∈ Ico 0 b then D x h else 0
  have pos (x : State) : 0 ≤ distance2 x.val := Real.sqrt_nonneg _
  have h := l2_comparison_from (deriv := deriv) ha window (P.continuous2 v b hb existsAt)
    (by simpa [P.initial] using pow_le_pow_left₀ (pos v) hi 2)
    (fun x hx => by simpa only [deriv,dif_pos hx] using hd x hx)
    (fun x hx => by simpa only [deriv,dif_pos hx,Real.sqrt_sq (pos _)] using hf x hx)
    b ⟨hb,le_rfl⟩
  simpa only [Real.sqrt_sq (pos _)] using h

end

/-- A receiver updates two rational clock values exactly. Later slots consume
half the remaining time before the H³ horizon. -/
abbrev Slot := {a : ℚ // 0 ≤ a ∧ a < 2*ProducedMode.tau}
def opening : Slot := ⟨0,by decide +kernel⟩
def stepQ (c : Slot) : ℚ := if c.val = 0 then ProducedMode.tau^3 else (2*ProducedMode.tau-c.val)/2

theorem rational_room (c : Slot) : 0 < stepQ c ∧ c.val+stepQ c < 2*ProducedMode.tau := by
  unfold stepQ
  split
  · next h => rw [h]; decide +kernel
  · constructor <;> linarith [c.property.2]

def next (c : Slot) : Slot :=
  ⟨c.val+stepQ c,add_nonneg c.property.1 (rational_room c).1.le,(rational_room c).2⟩

noncomputable section

def elapsed (c : Slot) : ℝ := c.val
def step (c : Slot) : ℝ := stepQ c

private theorem elapsed_nonneg (c : Slot) : 0 ≤ elapsed c := Rat.cast_nonneg.mpr c.property.1
private theorem step_room (c : Slot) : 0 < step c ∧ elapsed c+step c < 2*tau := by
  have h := rational_room c
  constructor
  · exact Rat.cast_pos.mpr h.1
  · have le := (Rat.cast_lt (K := ℝ)).mpr h.2
    push_cast at le
    simpa [step,elapsed,tau,ProducedMode.tau] using le

private theorem next_elapsed (c : Slot) : elapsed (next c) = elapsed c+step c := by
  simp [next,elapsed,step]

def compatible (c : Slot) (v : State) : Prop :=
  distance2 v.val ≤ l2Radius (elapsed c) ∧ distance3 v.val ≤ h3Radius (elapsed c) ∧
  (elapsed c = 0 → Incoming tau v.val)

theorem opens (v : State) (h : Incoming tau v.val) : compatible opening v := by
  exact ⟨by simpa [opening,elapsed,l2Radius] using h.l2Bound,
    by simpa [opening,elapsed,h3Radius] using h.h3Bound,fun _ => h⟩

/-- A single incoming realization gives nonemptiness even for later error boxes.
Their existential witness has no role in choosing a duration or computing a next box. -/
def procedure (P : PrefixLaws) (realized : ∃ v : State, Incoming tau v.val) :
    Continuation.Procedure ℝ State Slot (path P) compatible where
  duration := step
  next := next
  positive c := (step_room c).1
  realized c := by
    obtain ⟨v,hv⟩ := realized
    refine ⟨v,?_,?_,fun _ => hv⟩
    · unfold l2Radius
      linarith [hv.l2Bound,elapsed_nonneg c]
    · unfold h3Radius
      linarith [hv.h3Bound,elapsed_nonneg c]
  through c v h s hs hstep := by
    have room : elapsed c+s ≤ 2*tau := by linarith [(step_room c).2]
    exact ⟨P.value v s, by simp [path,hs,through_horizon P v (elapsed_nonneg c) room h.2.1]⟩
  endpoint c v h := by
    have ⟨pos,room⟩ := step_room c
    have ok := through_horizon P v (elapsed_nonneg c) room.le h.2.1
    refine ⟨P.value v (step c),by simp [path,pos.le,ok],?_,?_,?_⟩
    · rw [next_elapsed]
      exact prefix2 P v (elapsed_nonneg c) pos.le room.le ok h.1
    · rw [next_elapsed]
      exact prefix3 P v (elapsed_nonneg c) pos.le room.le ok h.2.1
    · intro hzero
      rw [next_elapsed] at hzero
      exact False.elim ((add_pos_of_nonneg_of_pos (elapsed_nonneg c) pos).ne' hzero)

theorem opening_duration : step opening = duration := by norm_num [step,stepQ,opening,duration,tau,ProducedMode.tau]

end
end Toromi.SuccessorProcedure
