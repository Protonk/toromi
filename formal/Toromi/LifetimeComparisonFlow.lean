import Toromi.LifetimeComparison
import Toromi.LifetimeFlow

namespace Toromi.Lifetime
open Set Sobolev SuccessorProcedure PeriodicStability GlobalControl
noncomputable section

def exactWeight (a : State) : LifetimeWeight where
  live t := t ∈ (flowPrefix a).attained
  weight t := Real.exp (-flowAction a t)
  terminal := observable a
  nonneg := G_nonneg _
  le_one := G_le_one _
  lower _ ht := G_le_prefix _ ht
  approximate ε hε := by
    by_contra! h
    have hh := lower_bound (flowPrefix a) (c := observable a + ε)
      (fun t ht => h t ht.1 ht)
    change observable a + ε ≤ observable a at hh
    linarith
  global_of_pos h t ht := ⟨ht,by simp [before,global_of_pos a h]⟩
  live_prefix hs hst ht := ⟨hs,fun n hn => hst.trans_lt (ht.2 n hn)⟩

/-- Prepend a finite nonincreasing weight to an exact or previously spliced tail. -/
def prependWeight (W : LifetimeWeight) {H : ℝ} (p : ℝ → ℝ) (hH : 0 ≤ H)
    (hpos : 0 < p H) (hunit : p H ≤ 1) (hmono : AntitoneOn p (Icc 0 H)) : LifetimeWeight where
  live t := 0 ≤ t ∧ (H ≤ t → W.live (t-H))
  weight t := if t < H then p t else p H * W.weight (t-H)
  terminal := p H * W.terminal
  nonneg := mul_nonneg hpos.le W.nonneg
  le_one := (mul_le_of_le_one_right hpos.le W.le_one).trans hunit
  lower t ht := by
    split_ifs with h
    · exact (mul_le_of_le_one_right hpos.le W.le_one).trans
        (hmono ⟨ht.1,h.le⟩ ⟨hH,le_rfl⟩ h.le)
    · exact mul_le_mul_of_nonneg_left (W.lower _ (ht.2 (le_of_not_gt h))) hpos.le
  approximate ε hε := by
    obtain ⟨t,ht,live,small⟩ := W.approximate (ε / p H) (div_pos hε hpos)
    refine ⟨H+t,add_nonneg hH ht,⟨add_nonneg hH ht,fun _ => by simpa using live⟩,?_⟩
    rw [if_neg (by linarith : ¬ H+t < H),add_sub_cancel_left]
    have h := mul_lt_mul_of_pos_left small hpos
    simpa [mul_add, mul_div_assoc', hpos.ne'] using h
  global_of_pos h t ht := ⟨ht,fun hb => W.global_of_pos (pos_of_mul_pos_right h hpos.le) _ (sub_nonneg.mpr hb)⟩
  live_prefix hs hst ht := ⟨hs,fun hb => W.live_prefix (sub_nonneg.mpr hb)
    (sub_le_sub_right hst _) (ht.2 (hb.trans hst))⟩

end
end Toromi.Lifetime
