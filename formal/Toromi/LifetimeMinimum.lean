import Toromi.LifetimeCompact

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure Set
noncomputable section

/-- Infimum over the stated H⁵ ball; for nonnegative radii the infimum is attained. -/
def ballMinimum (R : ℝ) := sInf {g | ∃ a : State, sizeAt 5 a.val ≤ R ∧ observable a = g}

theorem ballMinimum_spec {R : ℝ} (hR : 0 ≤ R) :
    (∃ a : State, sizeAt 5 a.val ≤ R ∧ observable a = ballMinimum R) ∧
    (∀ b : State, sizeAt 5 b.val ≤ R → ballMinimum R ≤ observable b) := by
  obtain ⟨a,ar,least⟩ := minimum_attained hR
  have min : IsLeast {g | ∃ b : State, sizeAt 5 b.val ≤ R ∧ observable b = g} (observable a) :=
    ⟨⟨a,ar,rfl⟩,fun _ ⟨b,br,e⟩ => e ▸ least b br⟩
  have e : ballMinimum R = observable a := min.csInf_eq
  exact ⟨⟨a,ar,e.symm⟩,fun b br => e ▸ least b br⟩

theorem minimum_zero_iff {R : ℝ} (hR : 0 ≤ R) :
    ballMinimum R = 0 ↔ ∃ a : State, sizeAt 5 a.val ≤ R ∧ ∃ t, PeriodicIVP.flow.limit a = some t := by
  obtain ⟨⟨a,ar,ae⟩,bd⟩ := ballMinimum_spec hR
  refine ⟨fun e => ⟨a,ar,(observable_zero_iff_breakdown a).mp (ae.trans e)⟩,?_⟩
  rintro ⟨b,br,bt⟩
  have zero := (observable_zero_iff_breakdown b).mpr bt
  exact le_antisymm ((bd b br).trans zero.le) (ae ▸ G_nonneg (flowPrefix a))

/-- Independent finite upper bounds with a common initial norm cap imply a
single datum with finite maximal lifetime. The data need not form a nested sequence. -/
theorem breakdown_of_small_upper {R : ℝ} (hR : 0 ≤ R)
    (trials : ∀ ε : ℝ, 0 < ε → ∃ b : State, sizeAt 5 b.val ≤ R ∧ observable b < ε) :
    ∃ a : State, sizeAt 5 a.val ≤ R ∧ ∃ t, PeriodicIVP.flow.limit a = some t := by
  apply (minimum_zero_iff hR).mp
  obtain ⟨⟨a,_,ae⟩,bd⟩ := ballMinimum_spec hR
  refine le_antisymm (le_of_not_gt fun pos => ?_) (ae ▸ G_nonneg (flowPrefix a))
  obtain ⟨b,br,small⟩ := trials _ pos
  exact (not_lt_of_ge (bd b br)) small

end
end Toromi.Lifetime
