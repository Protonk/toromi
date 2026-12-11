import Toromi.LifetimeComparisonCompleteness
import Toromi.LifetimeMinimum

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure GlobalControl FixedReceiver Approximation
noncomputable section

/-- Finite polynomial trials with one shared initial H⁵ bound. The quantifier
ranges over independent references in physical time, each with every defect row. -/
def BoundedTrials (c : ℝ) : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∀ j : ℕ, 0 < j → ∃ (P : Table) (h : ℚ),
    0 < h ∧ (h:ℝ) < 1+c*(R:ℝ)^2 ∧ sizeAt 5 (P.read 0) ≤ R ∧ P.upper h < (1/2:ℝ)^j

def SmallTrials : Prop := BoundedTrials 26

theorem breakdown_iff_bounded_trials_of_endpoint {c : ℝ} (hc : 0 < c)
    (endpoint : ∀ (a : State) {m : ℝ}, PeriodicIVP.flow.limit a = some m → m ≤ c*(l2 a.val)^2) :
    (∃ (a : State) (m : ℝ), PeriodicIVP.flow.limit a = some m) ↔ BoundedTrials c := by
  constructor
  · rintro ⟨a,m,life⟩
    obtain ⟨R,hR⟩ := exists_nat_gt (max (sizeAt 5 a.val+1) (l2 a.val))
    have ar := (le_max_left ..).trans_lt hR
    have lr := (le_max_right ..).trans_lt hR
    have nn : 0 ≤ l2 a.val := Real.sqrt_nonneg _
    have rp : 0 < R := by exact_mod_cast nn.trans_lt lr
    refine ⟨R,rp,fun j _ => ?_⟩
    let δ : ℝ := (1/2:ℝ)^j/4
    have dp : 0 < δ := by dsimp [δ]; positivity
    have dl : δ ≤ 1 := by
      have := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) ≤ 1) (n := j)
      dsimp [δ]; linarith
    obtain ⟨h,hp,hm,cheap⟩ := rational_small_breakdown a life dp
    obtain ⟨P,init,pay,wt,_⟩ := prefix_density a hp.le (by simpa [before,life] using hm) dp
    refine ⟨P,h,hp,?_,by linarith,?_⟩
    · have bound := (endpoint a life).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn lr.le 2) hc.le)
      exact (hm.trans_le bound).trans (lt_one_add _)
    · have mis := minusOne_nonneg (a.val-P.read 0)
      unfold Table.price at pay
      unfold Table.upper
      dsimp only [δ] at cheap pay wt
      linarith only [cheap,pay,(abs_lt.mp wt).2,mis,show 0<(1/2:ℝ)^j by positivity]
  · rintro ⟨R,_,trials⟩
    obtain ⟨a,_,t,ht⟩ := breakdown_of_small_upper (R := (R:ℝ)) (Nat.cast_nonneg _) (by
      intro ε he
      have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
      obtain ⟨j,jp,small⟩ := ((Filter.eventually_gt_atTop 0).and (lim.eventually_lt_const he)).exists
      obtain ⟨P,h,hp,_,hb,hu⟩ := trials j jp
      have hr : 0 ≤ (h:ℝ) := by exact_mod_cast hp.le
      have pay := (abs_le.mp (P.receipt (P.state 0) hr)).2
      have term := mul_le_of_le_one_right (pathWeight_pos (fun t => wiener (P.read t)) h).le (G_le_one (flowPrefix (P.state h)))
      change P.multiplier h * observable (P.state h) ≤ P.multiplier h at term
      have z : minusOne ((P.state 0).val - P.read 0) = 0 := by
        change minusOne (P.read 0-P.read 0) = 0
        simp [minusOne,negativeRow]
      rw [Table.price,z,mul_zero,zero_add] at pay
      refine ⟨P.state 0,hb,?_⟩
      unfold Table.upper at hu
      linarith)
    exact ⟨a,t,ht⟩

theorem breakdown_iff_small_trials :
    (∃ (a : State) (m : ℝ), PeriodicIVP.flow.limit a = some m) ↔ SmallTrials :=
  breakdown_iff_bounded_trials_of_endpoint (by norm_num : (0:ℝ) < 26) finite_endpoint_bound

end
end Toromi.Lifetime
