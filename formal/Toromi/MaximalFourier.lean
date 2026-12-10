import Toromi.StrongRestart
import Toromi.SameSolution

namespace Toromi.MaximalFourier
open Sobolev PeriodicStability StrongRestart LocalH3 SuccessorProcedure Set Filter
open scoped Topology
noncomputable section

private theorem recover (v : State) : field (hilbert3 v) = v.val :=
  funext (PeriodicL2.unweight_modes v.property.1.1 (fun _ => rfl))

private theorem initial_datum (v : State) : datum (hilbert3 v) := by
  unfold datum
  rw [recover]
  exact ⟨v.property.1,v.property.2,fun _ => rfl⟩

private def Arc (v : State) (b : ℝ) (w : ℝ → Hilbert) : Prop :=
  w 0 = hilbert3 v ∧ Solves law 0 b w

private def ends (v : State) : Set ℝ := {b | 0 < b ∧ ∃ w, Arc v b w}

private def seedLength (v : State) := LocalH3.time ‖hilbert3 v‖

private theorem seed_exists (R : UniformLocal) (v : State) : ∃ w, Arc v (seedLength v) w := by
  simpa [Arc,seedLength] using R ‖hilbert3 v‖ (norm_nonneg _) 0 (hilbert3 v) (initial_datum v) le_rfl

private theorem seed_mem (R : UniformLocal) (v : State) : seedLength v ∈ ends v :=
  ⟨LocalH3.time_pos (norm_nonneg _),seed_exists R v⟩

private def reaches (v : State) (t : ℝ) := ∃ b ∈ ends v, t < b

/-- A finite endpoint is the supremum of actual positive solution-prefix lengths.
An unbounded set of such lengths gives the infinite domain. -/
def limit (v : State) : Option ℝ := by
  classical
  exact if BddAbove (ends v) then some (sSup (ends v)) else none

private theorem domain (R : UniformLocal) (v : State) (t : ℝ) : before (limit v) t ↔ reaches v t := by
  classical
  by_cases h : BddAbove (ends v)
  · simpa [limit,h,before,reaches] using lt_csSup_iff h ⟨_,seed_mem R v⟩ (a := t)
  · simpa [limit,h,before,reaches] using (not_bddAbove_iff.mp h t)

private theorem arcs_agree {v : State} {b c : ℝ} {u w : ℝ → Hilbert}
    (hu : Arc v b u) (hw : Arc v c w) {t : ℝ} (ht : 0 ≤ t) (hb : t < b) (hc : t < c) :
    u t = w t :=
  unique 0 (min b c) u w
    (fun s hs => hu.2 s ⟨hs.1,hs.2.trans_le (min_le_left ..)⟩)
    (fun s hs => hw.2 s ⟨hs.1,hs.2.trans_le (min_le_right ..)⟩)
    (hu.1.trans hw.1.symm) ⟨ht,lt_min hb hc⟩

private def history (R : UniformLocal) (v : State) (t : ℝ) : Hilbert := by
  classical
  exact if t < 0 then (seed_exists R v).choose t else
    if h : reaches v t then h.choose_spec.1.2.choose t else hilbert3 v

private theorem agrees (R : UniformLocal) {v : State} {w : ℝ → Hilbert} {t b : ℝ}
    (hw : Arc v b w) (ht : 0 ≤ t) (hb : t < b) : history R v t = w t := by
  classical
  have h : reaches v t := ⟨b,⟨ht.trans_lt hb,w,hw⟩,hb⟩
  rw [history,if_neg (not_lt.mpr ht),dif_pos h]
  exact arcs_agree h.choose_spec.1.2.choose_spec hw ht h.choose_spec.2 hb

private theorem at_zero (R : UniformLocal) (v : State) : history R v 0 = hilbert3 v :=
  (agrees R (seed_exists R v).choose_spec le_rfl (seed_mem R v).1).trans (seed_exists R v).choose_spec.1

private theorem law_at (R : UniformLocal) {v : State} {t : ℝ}
    (ht : 0 ≤ t) (h : reaches v t) : law (history R v) t := by
  rcases ht.eq_or_lt with hz | pos
  · subst t
    let w := (seed_exists R v).choose
    have arc : Arc v (seedLength v) w := (seed_exists R v).choose_spec
    have len := (seed_mem R v).1
    apply germ _ w _ _ (arc.2 0 ⟨le_rfl,len⟩)
    filter_upwards [Iio_mem_nhds len] with s hs
    by_cases neg : s < 0
    · simp [history,neg,w]
    · exact (agrees R arc (le_of_not_gt neg) hs).symm
  · obtain ⟨b,⟨_,w,hw⟩,hb⟩ := h
    apply germ _ w _ _ (hw.2 t ⟨ht,hb⟩)
    filter_upwards [Ioo_mem_nhds pos hb] with s hs using (agrees R hw hs.1.le hs.2).symm

private def value (R : UniformLocal) (v : State) (t : ℝ) : State := by
  classical
  exact if h : datum (history R v t) then ⟨field (history R v t),h.1,h.2.1⟩ else v

private theorem value_at (R : UniformLocal) {v : State} {t : ℝ} (h : law (history R v) t) :
    (value R v t).val = field (history R v t) ∧ hilbert3 (value R v t) = history R v t := by
  have eqn := h.2.2.some
  have hd : datum (history R v t) := ⟨eqn.legal,eqn.spatial,eqn.mode⟩
  simp only [value,dif_pos hd]
  exact ⟨True.intro,Subtype.ext (funext (fun k => (eqn.mode k).symm))⟩

private theorem maximal (R : UniformLocal) (v : State) {m : ℝ} (hm : limit v = some m) :
    ¬ ∃ c > m, ∃ w : ℝ → Hilbert, Solves law 0 c w ∧ EqOn w (history R v) (Ico 0 m) := by
  classical
  by_cases hb : BddAbove (ends v)
  · have em : sSup (ends v) = m := by simpa [limit,hb] using hm
    have pos : 0 < m := by rw [←em]; exact (seed_mem R v).1.trans_le (le_csSup hb (seed_mem R v))
    rintro ⟨c,hc,w,hw,old⟩
    have mem : c ∈ ends v := ⟨pos.trans hc,w,(old ⟨le_rfl,pos⟩).trans (at_zero R v),hw⟩
    exact (not_lt_of_ge ((le_csSup hb mem).trans_eq em)) hc
  · simp [limit,hb] at hm

/-- Construct one partial maximal IVP from uniform strong local existence.
All attained prefixes are solutions of the unforced law. Overlap uniqueness
identifies the selected values and the bounded-norm alternative follows by restart. -/
def ivp (R : UniformLocal) : SameSolution.MaximalIVP where
  value := value R
  limit := limit
  positive v := (domain R v 0).mpr ⟨_,seed_mem R v,(seed_mem R v).1⟩
  initial v := by
    have h := law_at R (v := v) le_rfl ⟨_,seed_mem R v,(seed_mem R v).1⟩
    exact Subtype.ext ((value_at R h).1.trans (by rw [at_zero,recover]))
  continuous3 v b _ alive := by
    have each (s : ℝ) (hs : s ∈ Icc 0 b) := law_at R hs.1 ((domain R v s).mp
      (fun m hm => hs.2.trans_lt (alive m hm)))
    exact (show ContinuousOn (history R v) (Icc 0 b) from
      fun s hs => (each s hs).1.continuousWithinAt).congr (fun s hs => (value_at R (each s hs)).2)
  equation v t ht alive := by
    have reachable := (domain R v t).mp alive
    let b := reachable.choose
    have hb : b ∈ ends v := reachable.choose_spec.1
    have later : t < b := reachable.choose_spec.2
    have each (s : ℝ) (hs : s ∈ Ico t b) := law_at R (ht.trans hs.1) (v := v) ⟨b,hb,hs.2⟩
    have now := each t ⟨le_rfl,later⟩
    let eqn := now.2.2.some
    have stateEq := (value_at R now).1
    have repEq := (value_at R now).2
    refine ⟨by rw [stateEq]; exact eqn.legal,by rw [stateEq]; exact eqn.spatial,?_,eqn.du,?_,?_⟩
    · intro k
      rw [repEq,stateEq]
      exact eqn.mode k
    · apply eqn.right.congr_of_eventuallyEq _ repEq
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds later)] with s hs hsb
      exact (value_at R (each s ⟨hs,hsb⟩)).2
    · rw [stateEq]
      exact eqn.equation
  alternative v m hm a ha am C := by
    have each (s : ℝ) (hs : s ∈ Ico 0 m) := law_at R hs.1 ((domain R v s).mp (by
      intro n hn
      rw [← Option.some.inj (hm.symm.trans hn)]
      exact hs.2))
    have cont : ContinuousOn (history R v) (Icc 0 a) :=
      fun s hs => (each s ⟨hs.1,hs.2.trans_lt am⟩).1.continuousWithinAt
    obtain ⟨L,upper⟩ := isCompact_Icc.bddAbove_image cont.norm
    have large := unforced_alternative (ha.trans_lt am) each R (maximal R v hm) (max C L)
    obtain ⟨s,hs,high⟩ := large
    have after : a ≤ s := by
      by_contra! early
      exact (not_lt_of_ge (upper (mem_image_of_mem _ ⟨hs.1,early.le⟩))) ((le_max_right C L).trans_lt high)
    exact ⟨s,⟨after,hs.2⟩,by rw [(value_at R (each s hs)).2]; exact (le_max_left C L).trans_lt high⟩

/-- A symmetry of the strong equation which fixes the initial field fixes every
attained state. The comparison takes place on a common open existence interval. -/
theorem invariant (R : UniformLocal) (v : State) (F : Hilbert → Hilbert)
    (preserves : ∀ U t, law U t → law (fun r => F (U r)) t)
    (fixed : F (hilbert3 v) = hilbert3 v) {t : ℝ} (time : 0 ≤ t)
    (live : before ((ivp R).limit v) t) :
    F (hilbert3 ((ivp R).value v t)) = hilbert3 ((ivp R).value v t) := by
  obtain ⟨b,hb,ht⟩ := (domain R v t).mp live
  have old (r : ℝ) (hr : r ∈ Ico 0 b) : law (history R v) r :=
    law_at R hr.1 ⟨b,hb,hr.2⟩
  have eq := unique 0 b (fun r => F (history R v r)) (history R v)
    (fun r hr => preserves _ r (old r hr)) old (by simpa only [at_zero] using fixed) ⟨time,ht⟩
  change F (hilbert3 (value R v t)) = hilbert3 (value R v t)
  simpa only [(value_at R (old t ⟨time,ht⟩)).2] using eq

private theorem shifted {U : ℝ → Hilbert} {a t : ℝ} (h : law U (a+t)) :
    law (fun s => U (a+s)) t := by
  have cont : Continuous (fun s : ℝ => a+s) := continuous_const.add continuous_id
  obtain ⟨hu,h4,⟨s⟩⟩ := h
  refine ⟨hu.comp cont.continuousAt,h4.comp (f := fun y => a+y) cont.continuousAt,⟨?_⟩⟩
  refine {legal := s.legal, spatial := s.spatial, mode := s.mode, du := s.du,
          equation := s.equation, right := ?_}
  have d : HasDerivWithinAt (fun z : ℝ => a+z) 1 (Ici t) t := ((hasDerivAt_id t).const_add a).hasDerivWithinAt
  simpa only [Function.comp_def,one_smul] using s.right.scomp t d
    (fun z hz => add_le_add_right (show t ≤ z from hz) a)

/-- Restarting from the true state at clock a gives the identical field at a+s
on the common domain. This identifies the record receiver's path with the
original IVP even when its initial data are described only by an enclosure. -/
theorem restart_agrees (R : UniformLocal) (v : State) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (old : before ((ivp R).limit v) (a+s))
    (fresh : before ((ivp R).limit ((ivp R).value v a)) s) :
    (ivp R).value ((ivp R).value v a) s = (ivp R).value v (a+s) := by
  let v₂ := value R v a
  obtain ⟨b,hb,hb'⟩ := (domain R v (a+s)).mp old
  obtain ⟨c,hc,hc'⟩ := (domain R v₂ s).mp fresh
  let T := min (b-a) c
  have time : s < T := lt_min (by linarith) hc'
  have left (x : ℝ) (hx : x ∈ Ico 0 T) : law (history R v) (a+x) := law_at R (add_nonneg ha hx.1)
    ⟨b,hb,by linarith [hx.2.trans_le (min_le_left (b-a) c)]⟩
  have right (x : ℝ) (hx : x ∈ Ico 0 T) := law_at R hx.1 (v := v₂)
    ⟨c,hc,hx.2.trans_le (min_le_right (b-a) c)⟩
  have atA : law (history R v) a := by simpa using left 0 ⟨le_rfl,hs.trans_lt time⟩
  have start : history R v₂ 0 = (fun y => history R v (a+y)) 0 := by
    simpa only [at_zero,add_zero] using (value_at R atA).2
  have agree := unique 0 T (history R v₂) (fun y => history R v (a+y)) right
    (fun x hx => shifted (left x hx)) start ⟨hs,time⟩
  exact Subtype.ext ((value_at R (right s ⟨hs,time⟩)).1.trans
    ((congrArg field agree).trans (value_at R (left s ⟨hs,time⟩)).1.symm))

end
end Toromi.MaximalFourier
