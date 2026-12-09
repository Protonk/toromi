import Toromi.StrongFourier
import Mathlib.Topology.MetricSpace.Contracting

namespace Toromi.LocalH3
open Set Filter
open scoped Topology
noncomputable section

/-- The law is local in physical time. An ordinary neighborhood at a positive
interior time includes both sides of a proposed splice. -/
def Solves {X : Type*} (law : (ℝ → X) → ℝ → Prop) (a b : ℝ) (u : ℝ → X) :=
  ∀ t ∈ Ico a b, law u t

/-- A genuine extension past a bounded finite endpoint. The restart datum is exactly
the value of the old solution at the chosen physical time. Uniqueness on the overlap
is what proves that the joined path solves the law across the old endpoint. -/
theorem extend_bounded {X : Type*} [NormedAddCommGroup X]
    (legal : X → Prop) (law : (ℝ → X) → ℝ → Prop)
    (localLaw : ∀ x u w, u =ᶠ[𝓝 x] w → law u x → law w x)
    {a T B d : ℝ} {u : ℝ → X} (time : a < T) (duration : 0 < d)
    (old : Solves law a T u) (admissible : ∀ t ∈ Ico a T, legal (u t))
    (bounded : ∀ t ∈ Ico a T, ‖u t‖ ≤ B)
    (localIVP : ∀ x : ℝ, ∀ v : X, legal v → ‖v‖ ≤ B →
      ∃ w : ℝ → X, w x = v ∧ Solves law x (x+d) w)
    (unique : ∀ lo hi w₁ w₂, Solves law lo hi w₁ → Solves law lo hi w₂ →
      w₁ lo = w₂ lo → EqOn w₁ w₂ (Ico lo hi)) :
    ∃ c > T, ∃ w : ℝ → X, Solves law a c w ∧ EqOn w u (Ico a T) := by
  let start := max a (T-d/2)
  have hs : start ∈ Ico a T := ⟨le_max_left _ _, max_lt time (by linarith)⟩
  have extend : T < start+d := by linarith [le_max_right a (T-d/2)]
  obtain ⟨v,init,restart⟩ := localIVP start (u start) (admissible _ hs) (bounded _ hs)
  have overlap := unique start T u v (fun t ht => old t ⟨hs.1.trans ht.1,ht.2⟩)
    (fun t ht => restart t ⟨ht.1,ht.2.trans extend⟩) init.symm
  let w := fun t => if t < T then u t else v t
  have past (t : ℝ) (ht : t < T) : w t = u t := if_pos ht
  have future (t : ℝ) (ht : start ≤ t) : w t = v t := by
    by_cases before : t < T
    · exact (past t before).trans (overlap ⟨ht,before⟩)
    · exact if_neg before
  refine ⟨start+d,extend,w,?_,fun t ht => past t ht.2⟩
  intro x hx
  by_cases before : x < T
  · apply localLaw x u w _ (old x ⟨hx.1,before⟩)
    filter_upwards [Iio_mem_nhds before] with t ht using (past t ht).symm
  · have after : start < x := hs.2.trans_le (le_of_not_gt before)
    apply localLaw x v w _ (restart x ⟨after.le,hx.2⟩)
    filter_upwards [Ioi_mem_nhds after] with t ht using (future t ht.le).symm

/-- A uniform local theorem on every norm ball implies the unbounded-norm
alternative for a finite, nonextendible endpoint of the same IVP. -/
theorem maximal_alternative {X : Type*} [NormedAddCommGroup X]
    (legal : X → Prop) (law : (ℝ → X) → ℝ → Prop)
    (localLaw : ∀ x u w, u =ᶠ[𝓝 x] w → law u x → law w x)
    {a T : ℝ} {u : ℝ → X} (time : a < T) (old : Solves law a T u)
    (admissible : ∀ t ∈ Ico a T, legal (u t))
    (uniformLocal : ∀ B : ℝ, 0 ≤ B → ∃ d > 0, ∀ x : ℝ, ∀ v : X, legal v → ‖v‖ ≤ B →
      ∃ w : ℝ → X, w x = v ∧ Solves law x (x+d) w)
    (unique : ∀ lo hi w₁ w₂, Solves law lo hi w₁ → Solves law lo hi w₂ →
      w₁ lo = w₂ lo → EqOn w₁ w₂ (Ico lo hi))
    (maximal : ¬ ∃ c > T, ∃ w : ℝ → X, Solves law a c w ∧ EqOn w u (Ico a T)) :
    ∀ C : ℝ, ∃ t ∈ Ico a T, C < ‖u t‖ := by
  intro C
  by_contra! h
  obtain ⟨d,hd,restart⟩ := uniformLocal (max 0 C) (le_max_left _ _)
  exact maximal (extend_bounded legal law localLaw time hd old admissible
    (fun t ht => (h t ht).trans (le_max_right 0 C)) restart unique)

/-- Physical time for the viscosity-one H³ contraction budget. The radius is 2(1+B),
allowing a single formula also when B=0. -/
def time (B : ℝ) := (1 / (512*(1+B)))^2

theorem time_pos {B : ℝ} (h : 0 ≤ B) : 0 < time B := by unfold time; positivity

theorem picard_budget {B : ℝ} (h : 0 ≤ B) :
    B + 64*Real.sqrt (time B)*(2*(1+B))^2 ≤ 2*(1+B) ∧
    64*Real.sqrt (time B)*(2*(1+B)+2*(1+B)) ≤ 1/2 := by
  rw [time,Real.sqrt_sq (by positivity)]
  constructor <;> field_simp <;> nlinarith

/-- Apply Banach to the time integral on a complete path space. The hypotheses
are the integrated bilinear estimate and its two-slot difference identity. -/
theorem picard {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
    {B : ℝ} (hB : 0 ≤ B) (free : Y) (datum : ‖free‖ ≤ B) (bil : Y → Y → Y)
    (estimate : ∀ u v, ‖bil u v‖ ≤ 64*Real.sqrt (time B)*‖u‖*‖v‖)
    (difference : ∀ u v, bil u u - bil v v = bil (u-v) u + bil v (u-v)) :
    ∃! u : Y, ‖u‖ ≤ 2*(1+B) ∧ u = free + bil u u := by
  let R := 2*(1+B)
  let c := 64*Real.sqrt (time B)
  let S := Metric.closedBall (0 : Y) R
  let F := fun x => free + bil x x
  have R0 : 0 ≤ R := by dsimp [R]; positivity
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have member (x : Y) : x ∈ S ↔ ‖x‖ ≤ R := by simp [S]
  have budgets := picard_budget hB
  have maps : MapsTo F S S := by
    intro x hx
    have small := (member x).mp hx
    apply (member _).mpr
    calc ‖F x‖ ≤ ‖free‖+‖bil x x‖ := norm_add_le _ _
         _ ≤ B + c*‖x‖*‖x‖ := add_le_add datum (estimate x x)
         _ ≤ B + c*R^2 := by
           rw [mul_assoc, ← sq]
           exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) c0)
         _ ≤ R := budgets.1
  have contr : ContractingWith (1/2 : NNReal) (maps.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    have hu := (member _).mp u.property
    have hv := (member _).mp v.property
    change dist (F u) (F v) ≤ _ * dist (u : Y) (v : Y)
    simp only [F,dist_eq_norm,add_sub_add_left_eq_sub,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    rw [difference]
    calc _ ≤ ‖bil (u-v) u‖ + ‖bil v (u-v)‖ := norm_add_le _ _
         _ ≤ c*‖(u:Y)-v‖*‖(u:Y)‖ + c*‖(v:Y)‖*‖(u:Y)-v‖ := add_le_add (estimate _ _) (estimate _ _)
         _ ≤ c*(R+R)*‖(u:Y)-v‖ := by
           calc _ ≤ c*‖(u:Y)-v‖*R + c*R*‖(u:Y)-v‖ := by gcongr
                _ = _ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right budgets.2 (norm_nonneg _)
  obtain ⟨z,hz,fixed,_⟩ := ContractingWith.exists_fixedPoint' (K := (1/2:NNReal))
    (s := S) Metric.isClosed_closedBall.isComplete maps contr ((member _).mpr (by simpa using R0))
    (edist_ne_top (0:Y) (F 0))
  refine ⟨z,⟨(member _).mp hz,fixed.symm⟩,?_⟩
  intro w hw
  have h1 : Function.IsFixedPt (maps.restrict F S S) (⟨w,(member _).mpr hw.1⟩ : S) := Subtype.ext hw.2.symm
  have h2 : Function.IsFixedPt (maps.restrict F S S) (⟨z,hz⟩ : S) := Subtype.ext fixed
  exact congrArg Subtype.val (contr.fixedPoint_unique' h1 h2)

end
end Toromi.LocalH3
