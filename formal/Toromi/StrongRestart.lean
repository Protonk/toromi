import Toromi.LocalH3
import Toromi.SuccessorStrong
import Toromi.PeriodicL2

namespace Toromi.StrongRestart
open PeriodicStability LocalH3 SuccessorStrong Set Filter
open scoped Topology
noncomputable section

/-- Inverting the H³ multiplier recovers every coefficient of a mean-zero state. -/
def field (x : Hilbert) : Coeffs := fun k => PeriodicL2.unweight x k
def datum (x : Hilbert) : Prop := admissible (field x) ∧ regular 5 (field x) ∧
  ∀ k, x k = weighted 3 (field x) k

/-- The actual pointwise coefficient equation with a right H³ time derivative. Smooth
histories supply continuity in H³ and of the H⁴ norm on each compact subinterval. -/
def law (U : ℝ → Hilbert) (t : ℝ) : Prop :=
  ContinuousAt U t ∧ ContinuousAt (fun y => sizeAt 4 (field (U y))) t ∧
  Nonempty (ExactAt (fun y => field (U y)) U t)

theorem germ (t : ℝ) (U V : ℝ → Hilbert) (eq : U =ᶠ[𝓝 t] V) (h : law U t) : law V t := by
  have atTime := eq.eq_of_nhds
  have same := congrArg field atTime
  obtain ⟨ct,c4,⟨s⟩⟩ := h
  have near : (fun y => sizeAt 4 (field (V y))) =ᶠ[𝓝 t] (fun y => sizeAt 4 (field (U y))) :=
    eq.symm.fun_comp (fun v => sizeAt 4 (field v))
  refine ⟨ct.congr_of_eventuallyEq eq.symm,c4.congr_of_eventuallyEq near,⟨?_⟩⟩
  exact {
    legal := same ▸ s.legal
    spatial := same ▸ s.spatial
    mode := fun k => by rw [←atTime]; exact s.mode k
    du := s.du
    right := s.right.congr_of_eventuallyEq_of_mem (eq.symm.filter_mono nhdsWithin_le_nhds) (by simp)
    equation := fun k => by rw [←atTime]; exact s.equation k }

private def pair {U V : ℝ → Hilbert} {t : ℝ}
    (u : ExactAt (fun y => field (U y)) U t) (v : ExactAt (fun y => field (V y)) V t) :
    StrongPairAt U V t 1 where
  ref := field (V t)
  err := field (U t) - field (V t)
  ref_admissible := v.legal
  err_admissible := admissible_sub u.legal v.legal
  ref5 := v.spatial
  err5 := regular_sub u.spatial v.spatial
  exact_mode k := by rw [add_sub_cancel]; exact u.mode k
  reference_mode := v.mode
  du := u.du
  dv := v.du
  residual := 0
  du_right := u.right
  dv_right := v.right
  exact_equation k := by rw [add_sub_cancel]; exact u.equation k
  reference_equation k := by simpa using v.equation k

/-- Equality of the incoming full fields implies equality at every common smooth
time. The Grönwall constants are obtained on each compact prefix of the overlap. -/
theorem unique (a b : ℝ) (U V : ℝ → Hilbert) (hu : Solves law a b U)
    (hv : Solves law a b V) (init : U a = V a) : EqOn U V (Ico a b) := by
  intro t ht
  have sub : Icc a t ⊆ Ico a b := fun x hx => ⟨hx.1,hx.2.trans_lt ht.2⟩
  have cu : ContinuousOn U (Icc a t) := fun x hx => (hu x (sub hx)).1.continuousWithinAt
  have cv : ContinuousOn V (Icc a t) := fun x hx => (hv x (sub hx)).1.continuousWithinAt
  have c4 : ContinuousOn (fun x => sizeAt 4 (field (V x))) (Icc a t) :=
    fun x hx => (hv x (sub hx)).2.1.continuousWithinAt
  obtain ⟨M,hm⟩ := isCompact_Icc.bddAbove_image (cu.sub cv).norm
  obtain ⟨D3,h3⟩ := isCompact_Icc.bddAbove_image cv.norm
  obtain ⟨D4,h4⟩ := isCompact_Icc.bddAbove_image c4
  let eq (x : ℝ) (hx : x ∈ Ico a t) :=
    pair ((hu x (sub ⟨hx.1,hx.2.le⟩)).2.2.some) ((hv x (sub ⟨hx.1,hx.2.le⟩)).2.2.some)
  apply strong_restart_unique (D3 := D3) (D4 := D4) (M := M) (cu.sub cv).norm init _ eq _ t ⟨ht.1,le_rfl⟩
  · intro x hx
    exact hm (mem_image_of_mem _ ⟨hx.1,hx.2.le⟩)
  · intro x hx
    have inSet : x ∈ Icc a t := ⟨hx.1,hx.2.le⟩
    have v := (hv x (sub inSet)).2.2.some
    exact ⟨(weighted_norm (V x) v.mode).symm.le.trans (h3 (mem_image_of_mem _ inSet)),
      h4 (mem_image_of_mem _ inSet),rfl⟩

/-- A separately stated local-existence input. The time is uniform over the H³
ball, including for arbitrarily large compatible H⁵ norms. -/
def UniformLocal : Prop := ∀ B : ℝ, 0 ≤ B → ∀ start : ℝ, ∀ v : Hilbert,
  datum v → ‖v‖ ≤ B → ∃ w : ℝ → Hilbert, w start = v ∧ Solves law start (start+LocalH3.time B) w

theorem unforced_alternative {a T : ℝ} {U : ℝ → Hilbert} (ht : a < T)
    (old : Solves law a T U) (restart : UniformLocal)
    (maximal : ¬ ∃ c > T, ∃ w : ℝ → Hilbert, Solves law a c w ∧ EqOn w U (Ico a T)) :
    ∀ C : ℝ, ∃ t ∈ Ico a T, C < ‖U t‖ := by
  apply maximal_alternative datum law germ ht old _ _ unique maximal
  · intro t h
    have s := (old t h).2.2.some
    exact ⟨s.legal,s.spatial,s.mode⟩
  · intro B h
    exact ⟨LocalH3.time B,time_pos h,restart B h⟩

/-- Apply the actual restarted-law alternative to the paid constant reference. -/
theorem paid_interval {U : ℝ → Hilbert} {offset T Tmax : ℝ}
    (positive : 0 < Tmax) (start : 0 ≤ offset) (window : offset+T ≤ 2*SuccessorBudget.tau)
    (init : ‖U 0-centerH‖ ≤ SuccessorBudget.h3Radius offset)
    (old : Solves law 0 Tmax U) (restart : UniformLocal)
    (maximal : ¬ ∃ c > Tmax, ∃ w : ℝ → Hilbert, Solves law 0 c w ∧ EqOn w U (Ico 0 Tmax)) :
    T < Tmax ∧ ∀ t ∈ Icc 0 T, ‖U t-centerH‖ ≤ SuccessorBudget.h3Radius (offset+t) :=
  finite_lifespan (u := fun t => field (U t)) start window
    (fun t ht => (old t ht).1.continuousWithinAt) init (fun t ht _ => (old t ht).2.2.some)
    (unforced_alternative positive old restart maximal)

end
end Toromi.StrongRestart
