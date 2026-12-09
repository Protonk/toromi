import Toromi.Handoff

namespace Toromi.SuccessorBudget
open Real Set Filter
open scoped Topology
noncomputable section

def tau : ℝ := 1/32768
def duration := tau^3
def epsilon := (1264/3)*tau^3
def radius : ℝ := 108443/1610612736
def l2Radius (s : ℝ) := epsilon+11*s
def h3Radius (s : ℝ) := radius+512*s

theorem clock : 0 < duration ∧ duration < tau ∧ tau+2*tau = 3/32768 := by
  norm_num [tau,duration]

/-- In the exponential Fourier ℓ¹ norm, one spatial derivative under heat
costs 1/(2√s). The time kernel integrates to √T. -/
theorem heat_gain {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x * exp (-(s*x^2)) ≤ 1 / (2*sqrt s) := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have sq : (x*sqrt s)^2 = s*x^2 := by rw [mul_pow,Real.sq_sqrt hs.le]; ring
  nlinarith [sq_nonneg (x*sqrt s-1), add_one_le_exp (s*x^2)]

theorem weighted_restart_budget :
    16+32^2 * sqrt (2*tau) = 24 ∧ (32+32)*sqrt (2*tau) = 1/2 := by
  have h : sqrt (2*tau) = 1/128 := (Real.sqrt_eq_iff_eq_sq
    (by norm_num [tau]) (by norm_num)).mpr (by norm_num [tau])
  rw [h]
  norm_num

/-- Squared L² comparison for a constant reference. The actual initial error
can attain the published radius. The comparison never divides by the error. -/
theorem l2_comparison_from {energy deriv : ℝ → ℝ} {a T : ℝ}
    (start : 0 ≤ a) (window : a+T ≤ 2*tau) (cont : ContinuousOn energy (Icc 0 T))
    (initial : energy 0 ≤ (l2Radius a)^2)
    (derivative : ∀ x ∈ Ico 0 T, HasDerivWithinAt energy (deriv x) (Ioi x) x)
    (balance : ∀ x ∈ Ico 0 T, deriv x ≤ 10*energy x + 20*sqrt (energy x)) :
    ∀ s ∈ Icc 0 T, sqrt (energy s) ≤ l2Radius (a+s) := by
  have pos {x : ℝ} (hx : 0 ≤ x) : 0 < l2Radius x := by
    unfold l2Radius epsilon tau
    positivity
  have bound := image_le_of_liminf_slope_right_lt_deriv_boundary (f' := deriv)
    (B := fun s => (l2Radius (a+s))^2) (B' := fun s => 22*l2Radius (a+s)) cont
    (fun x hx z hz => by
      have slopeLimit : Tendsto (slope energy x) (𝓝[>] x) (𝓝 (deriv x)) :=
        (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp (derivative x hx)
      exact (slopeLimit.eventually_lt_const hz).frequently)
    (by simpa only [add_zero] using initial) (fun x => by
      have h : HasDerivAt (fun y => l2Radius (a+y)) 11 x := by
        change HasDerivAt (fun y : ℝ => epsilon+11*(a+y)) 11 x
        simpa only [id_eq,mul_one] using ((((hasDerivAt_id x).const_add a).const_mul 11).const_add epsilon)
      have d := h.fun_pow 2
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at d
      rw [show 22*l2Radius (a+x) = 2*l2Radius (a+x)*11 by ring]
      exact d) (fun x hx eq => by
      have hp := pos (add_nonneg start hx.1)
      have small : l2Radius (a+x) < 1/5 := by
        have hi : a+x ≤ 2*tau := by linarith [hx.2]
        norm_num [l2Radius,epsilon,tau] at hi ⊢
        linarith
      have h := balance x hx
      rw [eq,Real.sqrt_sq hp.le] at h
      nlinarith [mul_pos (sub_pos.mpr small) hp])
  intro s hs
  exact Real.sqrt_le_iff.mpr ⟨(pos (add_nonneg start hs.1)).le, bound hs⟩

theorem l2_comparison {energy deriv : ℝ → ℝ} {T : ℝ}
    (window : T ≤ 2*tau) (cont : ContinuousOn energy (Icc 0 T))
    (initial : energy 0 ≤ epsilon^2)
    (derivative : ∀ x ∈ Ico 0 T, HasDerivWithinAt energy (deriv x) (Ioi x) x)
    (balance : ∀ x ∈ Ico 0 T, deriv x ≤ 10*energy x + 20*sqrt (energy x)) :
    ∀ s ∈ Icc 0 T, sqrt (energy s) ≤ l2Radius s := by
  simpa only [zero_add] using l2_comparison_from (a := 0) (by norm_num) (by simpa using window)
    cont (by simpa [l2Radius] using initial) derivative balance

theorem l2_margin {s : ℝ} (hs : s ≤ duration) : l2Radius s ≤ tau^2/75 := by
  norm_num [l2Radius,epsilon,duration,tau] at hs ⊢
  linarith

theorem h3_majorant {s : ℝ} (hs : s ∈ Icc 0 (2*tau)) :
    Handoff.growth 11 19 124 (h3Radius s) < 512 := by
  have lo : 0 ≤ h3Radius s := by unfold h3Radius radius; linarith [hs.1]
  have hi : h3Radius s ≤ 1/30 := by
    have := hs.2
    norm_num [tau,h3Radius,radius] at this ⊢
    linarith
  unfold Handoff.growth
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1/30+h3Radius s by linarith)]

theorem h3_comparison {E : ℝ → ℝ} {T : ℝ} (window : T ≤ 2*tau)
    (cont : ContinuousOn E (Icc 0 T)) (initial : E 0 ≤ radius)
    (slopeBound : ∀ x ∈ Ico 0 T, ∀ y > Handoff.growth 11 19 124 (E x),
      ∃ᶠ z in 𝓝[>] x, slope E x z < y) :
    ∀ s ∈ Icc 0 T, E s ≤ h3Radius s := by
  have hb (x : ℝ) (hx : x ∈ Ico 0 T) : Handoff.growth 11 19 124 (radius+512*(x-0)) < 512 := by
    simpa [h3Radius] using h3_majorant (s := x) ⟨hx.1,hx.2.le.trans window⟩
  simpa [h3Radius] using Handoff.comparison cont initial slopeBound hb

/-- This is the receiver's entire scalar spending rule. -/
theorem margins {total pair reference selected E : ℝ} (small : E ≤ tau^2/75)
    (base : (3/16-1/1000)*tau^2 ≤ reference)
    (part : (3/16-1/1000)*tau^2 ≤ selected)
    (totalError : |total-reference| ≤ (45/4)*E) (pairError : |pair-selected| ≤ 5*E) :
    tau^2/32 ≤ total ∧ tau^2/10 ≤ pair := by
  constructor <;> linarith [(abs_le.mp totalError).1,(abs_le.mp pairError).1,sq_nonneg tau]

/-- Comparison against the inherited heat reading plus a linear gain.
At a possible contact the positive production exceeds the diffusion of that gain. -/
theorem nonlinear_gain {q f : ℝ → ℝ} {T : ℝ} (window : T ≤ duration)
    (cont : ContinuousOn q (Icc 0 T))
    (ode : ∀ x ∈ Ico 0 T, HasDerivWithinAt q (-9*q x+f x) (Ici x) x)
    (lower : ∀ x ∈ Ico 0 T, tau^2/32 ≤ f x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    s*tau^2/64 ≤ q s-exp (-9*s)*q 0 := by
  let B (x : ℝ) := -(exp (-9*x)*q 0) - (tau^2/64)*x
  have d (x : ℝ) : HasDerivAt B (9*exp (-9*x)*q 0-tau^2/64) x := by
    have h := (((((hasDerivAt_id x).const_mul (-9)).exp).mul_const (q 0)).neg).fun_sub
      ((hasDerivAt_id x).const_mul (tau^2/64))
    simp only [id_eq,mul_one] at h
    change HasDerivAt (fun y => -(exp (-9*y)*q 0)-(tau^2/64)*y) _ x
    rw [show 9*exp (-9*x)*q 0-tau^2/64 = -(exp (-9*x)*(-9)*q 0)-tau^2/64 by ring]
    exact h
  have bound := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -q x)
    (f' := fun x => -(-9*q x+f x)) cont.neg (fun x hx => (ode x hx).neg)
    (B := B) (by simp [B]) d (fun x hx equal => by
      have hi := hx.2.le.trans window
      norm_num [duration,tau] at hi
      have small : 9*x < 1 := by linarith
      change -q x = -(exp (-9*x)*q 0) - (tau^2/64)*x at equal
      nlinarith [lower x hx,mul_pos (sub_pos.mpr small) (by norm_num [tau] : 0 < tau^2)]) hs
  dsimp only [B] at bound
  linarith

end
end Toromi.SuccessorBudget
