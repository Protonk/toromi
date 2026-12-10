import Mathlib.Tactic.DSimpPercent
import Toromi.LifetimeEvaluateProduct
import Toromi.LifetimeRateBounds

namespace Toromi.Lifetime.Approximation
open Arithmetic Sobolev PeriodicStability GlobalControl Set MeasureTheory SuccessorProcedure
section
set_option maxHeartbeats 2000000

/-- Changing the real index only transports the correctness proof. Keeping the
rational getter explicit lets it reduce independently of the index equality. -/
private def reindex {x y : ℝ} (h : x=y) (E : Evaluator x) : Evaluator y :=
  ⟨E.get,by subst y; exact E.spec⟩

private theorem Table.mass_cont (P : Table) : Continuous (fun t => wiener (P.read t)) := by
  have eq : (fun t => wiener (P.read t)) = fun t => ∑ k ∈ P.keys, ‖P.read t k‖ :=
    funext (fun t => tsum_eq_sum (fun k hk => by simp [P.zero_off hk]))
  rw [eq]; exact continuous_finsetSum _ fun k _ => (continuous_iff_continuousAt.mpr
    (fun t => (P.read_diff t k).continuousAt)).norm

private theorem product_slope {a b c d A B U V Δ : ℝ} (hb : |b| ≤ A) (hc : |c| ≤ B)
    (hu : |a-b| ≤ U*Δ) (hv : |c-d| ≤ V*Δ) :
    |a*c-b*d| ≤ (B*U+A*V)*Δ := by
  rw [show a*c-b*d = c*(a-b)+b*(c-d) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hc hu (abs_nonneg _) ((abs_nonneg _).trans hc))
    (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb))).trans_eq (by ring)

private theorem Table.mass_range (P : Table) {H : ℚ} {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    wiener (P.read t) ∈ Icc 0 (P.massCap H:ℝ) :=
  ⟨tsum_nonneg (fun _ => norm_nonneg _),P.mass_bound ht⟩

private noncomputable def Table.actionEnclosureSpec (P : Table) (H : ℚ) (hH : 0 ≤ H) :
    Evaluator (∫ t in (0:ℝ)..(H:ℝ), (wiener (P.read t))^2) := by
  let A := P.massCap H
  let D := P.derivative.massCap H
  apply integralEvaluator (L := A*D+A*D) hH (add_nonneg (mul_nonneg (P.massCap_nonneg H) (P.derivative.massCap_nonneg H))
    (mul_nonneg (P.massCap_nonneg H) (P.derivative.massCap_nonneg H))) (P.mass_cont.pow 2).continuousOn
  · intro x hx y hy
    have r := P.mass_range (show y ∈ Icc 0 (H:ℝ) from ⟨hx.1.trans hy.1,hy.2⟩)
    have s := P.mass_range hx
    have g := (wiener_gap (P.state y) (P.state x)).trans (P.mass_difference hx.1 hy.1 hy.2)
    change |wiener (P.read y) - wiener (P.read x)| ≤ _ at g
    simpa only [A,D,pow_two,Pi.mul_apply,Rat.cast_add,Rat.cast_mul] using
      product_slope ((abs_of_nonneg s.1).le.trans s.2) ((abs_of_nonneg r.1).le.trans r.2) g g
  · intro q hq
    have r := P.mass_range (show (q:ℝ) ∈ Icc 0 (H:ℝ) from ⟨by exact_mod_cast hq.1,by exact_mod_cast hq.2⟩)
    apply reindex (pow_two _).symm
    exact (tableMassEvaluator P q).product (tableMassEvaluator P q) r r

/-- Certified rational enclosure of the cumulative action on any rational prefix. -/
def Table.actionEvaluator (P : Table) (H : ℚ) (hH : 0 ≤ H) :
    Evaluator (∫ t in (0:ℝ)..(H:ℝ), (wiener (P.read t))^2) :=
  ⟨dsimp% only [Table.actionEnclosureSpec,reindex,integralEvaluator,Evaluator.product] (Table.actionEnclosureSpec P H hH).get,
   (Table.actionEnclosureSpec P H hH).spec⟩

private noncomputable def Table.multiplierEnclosureSpec (P : Table) (H : ℚ) (hH : 0 ≤ H) : Evaluator (P.multiplier H) :=
  (P.actionEvaluator H hH).expNeg (intervalIntegral.integral_nonneg (by exact_mod_cast hH) (fun _ _ => sq_nonneg _))

def Table.multiplierEvaluator (P : Table) (H : ℚ) (hH : 0 ≤ H) : Evaluator (P.multiplier H) :=
  ⟨dsimp% only [Table.multiplierEnclosureSpec,reindex,Evaluator.expNeg] (Table.multiplierEnclosureSpec P H hH).get,
   (Table.multiplierEnclosureSpec P H hH).spec⟩

private theorem Table.multiplier_range (P : Table) {t : ℝ} (ht : 0 ≤ t) : P.multiplier t ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)))⟩

private theorem Table.multiplier_slope (P : Table) {H : ℚ} {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ (H:ℝ)) :
    |P.multiplier b-P.multiplier a| ≤ (P.massCap H:ℝ)^2*(b-a) := by
  have r := pathWeight_regular (A := fun t => wiener (P.read t)) (ha.trans (ab.trans hb)) P.mass_cont.continuousOn
  apply norm_image_sub_le_of_norm_deriv_right_le_segment (r.1.mono (Icc_subset_Icc ha hb))
    (fun x hx => r.2 x ⟨ha.trans hx.1,hx.2.trans_le hb⟩) _ b ⟨ab,le_rfl⟩
  intro t ht
  have m := P.multiplier_range (ha.trans ht.1)
  have s := P.mass_range (show t ∈ Icc 0 (H:ℝ) from ⟨ha.trans ht.1,ht.2.le.trans hb⟩)
  change |-(wiener (P.read t))^2*P.multiplier t| ≤ _
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg m.1]
  exact (mul_le_of_le_one_right (sq_nonneg _) m.2).trans (pow_le_pow_left₀ s.1 s.2 2)

def Table.rateCap (P : Table) (H : ℚ) : ℚ :=
  (massBox true (residualSnapshot P 0) 0).hi+P.rateSlope H*H

private theorem Table.rate_range (P : Table) {H : ℚ} (hH : 0 ≤ H) {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    P.rate t ∈ Icc 0 (P.rateCap H:ℝ) := by
  have start := (sample_defect P 0 0).2
  have s : P.rate 0 ≤ ((massBox true (residualSnapshot P 0) 0).hi:ℝ) := by simpa only [Rat.cast_zero,Table.rate,Table.defect] using start
  have price := (le_abs_self _).trans (P.rate_lipschitz (a := 0) le_rfl ht.1 ht.2)
  have slope : (0:ℝ) ≤ P.rateSlope H := by exact_mod_cast P.rateSlope_nonneg hH
  rw [sub_zero] at price
  refine ⟨minusOne_nonneg _,?_⟩
  push_cast [Table.rateCap]
  linarith [mul_le_mul_of_nonneg_left ht.2 slope]

private noncomputable def Table.residualEnclosureSpec (P : Table) (H : ℚ) (hH : 0 ≤ H) :
    Evaluator (∫ t in (0:ℝ)..(H:ℝ), P.multiplier t*P.rate t) := by
  have hr : (0:ℝ) ≤ H := by exact_mod_cast hH
  have rpos : (0:ℚ) ≤ P.rateCap H := by exact_mod_cast (P.rate_range hH (show (0:ℝ) ∈ Icc 0 (H:ℝ) from ⟨le_rfl,hr⟩)).1.trans (P.rate_range hH ⟨le_rfl,hr⟩).2
  let L := P.rateCap H*(P.massCap H)^2+P.rateSlope H
  have lp : 0 ≤ L := add_nonneg (mul_nonneg rpos (sq_nonneg _)) (P.rateSlope_nonneg hH)
  apply integralEvaluator (L := L) hH lp
    ((pathWeight_regular hr P.mass_cont.continuousOn).1.mul P.rate_continuous.continuousOn)
  · intro x hx y hy
    have r := P.rate_range hH (show y ∈ Icc 0 (H:ℝ) from ⟨hx.1.trans hy.1,hy.2⟩)
    have s := P.multiplier_range hx.1
    have e := product_slope ((abs_of_nonneg s.1).le.trans s.2) ((abs_of_nonneg r.1).le.trans r.2)
      (P.multiplier_slope hx.1 hy.1 hy.2) (P.rate_lipschitz hx.1 hy.1 hy.2)
    simpa only [Table.multiplier,Pi.mul_apply,L,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,one_mul] using e
  · intro q hq
    have q0 : (0:ℝ) ≤ q := by exact_mod_cast hq.1
    exact (P.multiplierEvaluator q hq.1).product (tableDefectEvaluator P q)
      (A := 1) (by simpa using P.multiplier_range q0) (P.rate_range hH ⟨q0,by exact_mod_cast hq.2⟩)

/-- The full discounted residual integral. The finite rate includes all
convolution outputs and the exact time derivative of the table. -/
def Table.residualEvaluator (P : Table) (H : ℚ) (hH : 0 ≤ H) :
    Evaluator (∫ t in (0:ℝ)..(H:ℝ), P.multiplier t*P.rate t) :=
  ⟨dsimp% only [Table.residualEnclosureSpec,reindex,integralEvaluator,Evaluator.product] (Table.residualEnclosureSpec P H hH).get,
   (Table.residualEnclosureSpec P H hH).spec⟩

private noncomputable def Table.upperEnclosureSpec (P : Table) (H : ℚ) (hH : 0 ≤ H) : Evaluator (P.upper H) := by
  let D := P.residualEvaluator H hH
  let W := P.multiplierEvaluator H hH
  change Evaluator (P.multiplier H + 3*_ )
  let d := ∫ t in (0:ℝ)..(H:ℝ), P.multiplier t*P.rate t
  change Evaluator (P.multiplier H + 3*d)
  apply reindex (show P.multiplier H+(d+d+d) = P.multiplier H+3*d by ring)
  exact W.add ((D.add D).add D)

def Table.upperEvaluator (P : Table) (H : ℚ) (hH : 0 ≤ H) : Evaluator (P.upper H) :=
  ⟨dsimp% only [Table.upperEnclosureSpec,reindex,Evaluator.add] (Table.upperEnclosureSpec P H hH).get,
   (Table.upperEnclosureSpec P H hH).spec⟩

private noncomputable def Table.priceEnclosureSpec (P : Table) (a : State) (H : ℚ) (hH : 0 ≤ H)
    (incoming : Evaluator (minusOne (a.val-P.read 0))) : Evaluator (P.price a H) := by
  let d := ∫ t in (0:ℝ)..(H:ℝ), P.multiplier t*P.rate t
  let m := minusOne (a.val-P.read 0)
  change Evaluator (3*m + 3*d)
  apply reindex (show (m+m+m)+(d+d+d) = 3*m+3*d by ring)
  let D := P.residualEvaluator H hH
  exact ((incoming.add incoming).add incoming).add ((D.add D).add D)

/-- Incoming discrepancies supplied by a finite norm evaluator can be added
to the discounted residual for any named initial state. -/
def Table.priceEvaluator (P : Table) (a : State) (H : ℚ) (hH : 0 ≤ H)
    (incoming : Evaluator (minusOne (a.val-P.read 0))) : Evaluator (P.price a H) :=
  ⟨dsimp% only [Table.priceEnclosureSpec,reindex,Evaluator.add] (Table.priceEnclosureSpec P a H hH incoming).get,
   (Table.priceEnclosureSpec P a H hH incoming).spec⟩

end
end Toromi.Lifetime.Approximation
