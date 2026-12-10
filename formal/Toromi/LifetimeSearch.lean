import Toromi.LifetimeComparisonCompleteness
import Toromi.LifetimeEvaluateTrial

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure GlobalControl EndpointConversion Approximation Arithmetic Set
section

/-- An effective input supplies rational Fourier approximants to one native
state. Each natural query carries an externally justified inverse-Wiener accuracy. -/
structure Name (a : State) where
  sample : ℕ → Table
  error : ∀ n : ℕ, minusOne (a.val-(sample n).read 0) ≤ 1/((n:ℝ)+1)

private def separation (b P : Table) : Evaluator (minusOne (b.read 0-P.read 0)) := by
  let d := Sparse.merge (b.snapshot 0) (Sparse.scale (-1) (P.snapshot 0))
  have fields : coefficients d = b.read 0 - P.read 0 := by
    change coefficients (Sparse.merge _ _) = _
    rw [funext (coefficients_sub _ _),b.snapshot_coefficients,P.snapshot_coefficients]
    simp only [Rat.cast_zero,Pi.sub_def]
  rw [←fields]
  exact massEvaluator true d

private def terminalMass (P : Table) (h : ℚ) : Evaluator (minusOne (P.read h)) := by
  rw [←P.snapshot_coefficients h]
  exact massEvaluator true _

def precision (n : ℕ) : ℚ := 1/((n:ℚ)+1)
theorem precision_pos (n : ℕ) : 0 < precision n := by unfold precision; positivity

def trialInterval (b P : Table) (h : ℚ) (hn : 0 ≤ h) (n : ℕ) : Box :=
  let ε := precision n
  let pp := (P.multiplierEvaluator h hn).get ε (precision_pos n)
  let rr := (P.residualEvaluator h hn).get ε (precision_pos n)
  let xx := (terminalMass P h).get ε (precision_pos n)
  let mis := (separation b P).get ε (precision_pos n)
  let c := 3*(mis.hi+rr.hi)
  ⟨max 0 (pp.lo-c-3*xx.hi),min 1 (pp.hi+c)⟩

private theorem upperSlack {x : ℝ} (E : Evaluator x) (n : ℕ) :
    (((E.get (precision n) (precision_pos n)).hi : ℚ):ℝ) ≤ x+precision n := by
  obtain ⟨⟨lo,_⟩,w⟩ := E.spec (precision n) (precision_pos n)
  change _ - _ ≤ _ at w
  let B := E.get (precision n) (precision_pos n)
  have W : (B.hi:ℝ) - B.lo ≤ (precision n:ℝ) := by exact_mod_cast w
  linarith only [W,lo]

set_option maxHeartbeats 2000000 in
theorem trialInterval_spec (b P : Table) {h : ℚ} (hn : 0 ≤ h) (n : ℕ) :
    let box := trialInterval b P h hn n
    box.Holds (observable (b.state 0)) ∧
    (box.width:ℝ) ≤ P.multiplier h + P.price (b.state 0) h + 7*precision n ∧
    (box.width:ℝ) ≤ 2*P.price (b.state 0) h + 3*minusOne (P.read h) + 16*precision n := by
  intro box
  let ε := precision n
  let eval (x : ℝ) (e : Evaluator x) := e.get ε (precision_pos n)
  let p := P.multiplier h
  let r := ∫ t in 0..(h:ℝ), P.multiplier t*P.rate t
  let x := minusOne (P.read h)
  let m := minusOne (b.read 0-P.read 0)
  let g := observable (b.state 0)
  let w := observable (P.state h)
  let U := eval p (P.multiplierEvaluator h hn)
  let V := eval r (P.residualEvaluator h hn)
  let X := eval x (terminalMass P h)
  let M := eval m (separation b P)
  have u : U.Holds p ∧ U.width ≤ ε := (P.multiplierEvaluator h hn).spec _ _
  have v : V.Holds r := ((P.residualEvaluator h hn).spec _ _).1
  have xh : X.Holds x := ((terminalMass P h).spec _ _).1
  have mh : M.Holds m := ((separation b P).spec _ _).1
  have Uhi : (U.hi:ℝ) ≤ p+ε := upperSlack _ n
  have Vhi : (V.hi:ℝ) ≤ r+ε := upperSlack _ n
  have Xhi : (X.hi:ℝ) ≤ x+ε := upperSlack _ n
  have Mhi : (M.hi:ℝ) ≤ m+ε := upperSlack _ n
  have Uw : (U.hi:ℝ)-U.lo ≤ ε := by exact_mod_cast u.2
  have h0 : 0 ≤ (h:ℝ) := by exact_mod_cast hn
  have receiptBounds : -(3*m+3*r) ≤ g-p*w ∧ g-p*w ≤ 3*m+3*r := abs_le.mp (P.receipt (b.state 0) h0)
  have pp : 0 ≤ p := (pathWeight_pos _ _).le
  have cA : ContinuousOn (fun t => wiener (P.read t)) (Icc 0 (h:ℝ)) := (path_masses P.hilbert_continuous.continuousOn (fun t _ => (P.state t).property.1.1) (fun _ _ _ => rfl)).2.1
  have pu : p ≤ 1 := by
    simpa only [p,Table.multiplier,pathWeight_zero] using pathWeight_antitone (H := (h:ℝ)) cA ⟨le_rfl,h0⟩ ⟨h0,le_rfl⟩ h0
  have wf : 1-3*x ≤ w := terminal_floor (P.state h)
  have wu : w ≤ 1 := G_le_one _
  have xu : 0 ≤ x := minusOne_nonneg _
  have gp : 0 ≤ g := G_nonneg _
  have gu : g ≤ 1 := G_le_one _
  have low : (box.lo:ℝ) = max 0 ((U.lo:ℝ)-3*((M.hi:ℝ)+V.hi)-3*X.hi) := by
    change ((max _ _ : ℚ):ℝ) = _; push_cast; rfl
  have high : (box.hi:ℝ) = min 1 ((U.hi:ℝ)+3*((M.hi:ℝ)+V.hi)) := by
    change ((min _ _ : ℚ):ℝ) = _; push_cast; rfl
  have prod := mul_le_mul_of_nonneg_left wf pp
  have px : p*x ≤ x := mul_le_of_le_one_left xu pu
  have en := mul_le_of_le_one_right pp wu
  have mem : box.Holds g := by
    unfold Box.Holds
    rw [low,high]
    refine ⟨max_le gp ?_,le_min gu ?_⟩
    · nlinarith only [u.1.1,mh.2,v.2,xh.2,receiptBounds.1,prod,px]
    · linarith only [u.1.2,mh.2,v.2,receiptBounds.2,en]
  refine ⟨mem,?_⟩
  simp only [Box.width,Rat.cast_sub]
  change (box.hi:ℝ)-box.lo ≤ p+(3*m+3*r)+7*ε ∧ (box.hi:ℝ)-box.lo ≤ 2*(3*m+3*r)+3*x+16*ε
  have H := high.trans_le (min_le_right ..)
  have L := (le_max_right ..).trans_eq low.symm
  have L0 := (le_max_left ..).trans_eq low.symm
  constructor <;> linarith only [H,L,L0,Uhi,Vhi,Xhi,Mhi,Uw]

end
end Toromi.Lifetime
