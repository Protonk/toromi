import Toromi.LifetimeComparisonDensity
import Toromi.LifetimeComparisonEnclosure

/-! Figure 1. The four signed rows of the velocity in the exposure.
    Use the zero-defect case of the comparison theorem at every shutter time. -/
namespace OneThread
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.Sobolev
open Toromi.PeriodicStability Toromi.SuccessorProcedure Real Filter
open scoped Topology InnerProductSpace
noncomputable section

/-- The positive coefficient of (sin(nz+θ), cos(nz+θ), 0). -/
def polar (θ : ℝ) : CVec :=
  Complex.exp (θ * Complex.I) • WithLp.toLp 2 ![-Complex.I/2, (1:ℂ)/2, 0]

private theorem size (θ : ℝ) : ‖polar θ‖ = √2/2 := by
  rw [polar, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, EuclideanSpace.norm_eq]
  apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : (0:ℝ) < √2/2)).mpr
  norm_num [Fin.sum_univ_three, Matrix.cons_val_two, norm_div]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem size_neg (v : CVec) : ‖conjVec v‖ = ‖v‖ := by
  simp [conjVec, EuclideanSpace.norm_eq]

private def keys : Finset Lattice := {(0,0,1), (0,0,-1), (0,0,2), (0,0,-2)}

def rows (a b : ℝ) (k : Lattice) : CVec :=
  if k = (0,0,1) then a • polar 0 else
  if k = (0,0,-1) then a • conjVec (polar 0) else
  if k = (0,0,2) then b • polar (7/10) else
  if k = (0,0,-2) then b • conjVec (polar (7/10)) else 0

private theorem off (a b : ℝ) {k : Lattice} (h : k ∉ keys) : rows a b k = 0 := by
  simp only [keys, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [rows, h.1, h.2.1, h.2.2.1, h.2.2.2]

private theorem perp (a b : ℝ) (p : Lattice) {q : Lattice} (hq : q ∈ keys) :
    inner ℂ (freq q) (rows a b p) = 0 := by
  have h : rows a b p 2 = 0 := by
    unfold rows
    split_ifs <;> simp [polar, conjVec, Matrix.cons_val_two]
  simp only [keys, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;>
    simp [PiLp.inner_apply, freq, Fin.sum_univ_three, RCLike.inner_apply, Matrix.cons_val_two, h]

def state (a b : ℝ) : State := by
  refine ⟨rows a b, ⟨off a b (by decide), ?_, ?_⟩, ?_⟩
  · intro k
    by_cases hk : k ∈ keys
    · simp only [keys, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> ext j <;> norm_num [rows, conjVec]
    · have hneg : -k ∉ keys := by
        intro h
        apply hk
        rw [← neg_neg k]
        exact (show ∀ p ∈ keys, -p ∈ keys by decide) _ h
      rw [off a b hneg, off a b hk]
      ext j
      simp [conjVec]
  · intro k
    by_cases hk : k ∈ keys
    · exact perp a b k hk
    · rw [off a b hk, inner_zero_right]
  · exact summable_of_ne_finset_zero (s := keys) (fun k hk => by simp [profile, off a b hk])

theorem no_transfer (a b : ℝ) (k : Lattice) : bilinear (rows a b) (rows a b) k = 0 := by
  have h (p : Lattice) : advectTerm (rows a b) (rows a b) k p = 0 := by
    by_cases hp : k-p ∈ keys
    · simp [advectTerm, perp a b p hp]
    · simp [advectTerm, off a b hp]
  simp [bilinear, h, projection]

def A (t : ℝ) := 27/20 * exp (-t)
def B (t : ℝ) := 9/5 * exp (-4*t)
def flow (t : ℝ) := state (A t) (B t)

theorem mass (t : ℝ) : wiener (flow t).val = √2 * (A t + B t) := by
  change (∑' k, ‖rows (A t) (B t) k‖) = _
  rw [tsum_eq_sum (s := keys) (fun k hk => by simp [off _ _ hk])]
  have ha : 0 < A t := by unfold A; positivity
  have hb : 0 < B t := by unfold B; positivity
  norm_num [keys, rows, norm_smul, size_neg, size, abs_of_pos ha, abs_of_pos hb]
  ring

private theorem linear (a b : ℝ) (k : Lattice) :
    rows a b k = a • rows 1 0 k + b • rows 0 1 k := by
  unfold rows
  split_ifs <;> simp

private theorem continuous_path : Continuous (fun t => hilbert3 (flow t)) := by
  have eq : (fun t => hilbert3 (flow t)) =
      fun t => A t • hilbert3 (state 1 0) + B t • hilbert3 (state 0 1) := by
    funext t
    apply lp.ext
    funext k
    change length k ^ 3 • rows (A t) (B t) k =
      A t • length k ^ 3 • rows 1 0 k + B t • length k ^ 3 • rows 0 1 k
    rw [linear, smul_add, smul_comm (A t), smul_comm (B t)]
  rw [eq]
  unfold A B
  fun_prop

theorem equation (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => (flow s).val k) (vectorField 1 (flow t).val k) t := by
  have da : HasDerivAt A (-A t) t := by
    unfold A
    simpa using (hasDerivAt_id t).neg.exp.const_mul (27/20)
  have db : HasDerivAt B (-4 * B t) t := by
    unfold B
    convert! (((hasDerivAt_id t).const_mul (-4)).exp.const_mul (9/5)) using 1
    simp only [id_eq]; ring
  change HasDerivAt (fun s => rows (A s) (B s) k) (vectorField 1 (rows (A t) (B t)) k) t
  rw [vectorField, no_transfer, add_zero, one_smul, PeriodicStability.laplacian]
  simp_rw [linear (A _) (B _) k]
  convert! (da.smul_const (rows 1 0 k)).add (db.smul_const (rows 0 1 k)) using 1
  by_cases hk : k ∈ keys
  · simp only [keys, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;>
      norm_num [rows, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        Matrix.cons_val_two, Real.sq_sqrt, smul_smul]
  · simp [off 1 0 hk, off 0 1 hk]

/-- The shutter may close at any nonnegative physical time. -/
theorem shutter {T : ℝ} (hT : 0 ≤ T) :
    observable (flow 0) = pathWeight (fun t => √2 * (A t + B t)) T * observable (flow T) := by
  have h := observable_residual (flow 0) flow (fun _ _ => 0) (fun _ => 0)
    hT continuous_path.continuousOn continuousOn_const (fun _ _ => le_rfl)
    (fun t _ k => by rw [add_zero]; exact (equation t k).hasDerivWithinAt)
    (fun _ _ _ => by simp [negativeRow])
  dsimp only at h
  simpa only [sub_self, minusOne, negativeRow, Pi.zero_apply, norm_zero, mul_zero, tsum_zero,
    intervalIntegral.integral_zero, zero_add, abs_nonpos_iff, sub_eq_zero, mass] using h

def remaining (t : ℝ) :=
  (729/400) * exp (-2*t) + (243/125) * exp (-5*t) + (81/100) * exp (-8*t)

theorem weight_exact (T : ℝ) :
    pathWeight (fun t => √2 * (A t + B t)) T = exp (remaining T - 9153/2000) := by
  let F (s : ℝ) := -remaining s
  have d (s : ℝ) : HasDerivAt F ((√2 * (A s + B s))^2) s := by
    have part (a b : ℝ) :
        HasDerivAt (fun t => a * exp (b*t)) (a * (exp (b*s) * b)) s := by
      simpa using ((hasDerivAt_id s).const_mul b).exp.const_mul a
    unfold F remaining
    convert! (((part (729/400) (-2)).add (part (243/125) (-5))).add (part (81/100) (-8))).neg using 1
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [show -2*s = -s + -s by ring, show -5*s = -s + -4*s by ring,
        show -8*s = -4*s + -4*s by ring, exp_add, exp_add, exp_add]
    unfold A B
    ring
  have c : Continuous (fun s => (√2 * (A s + B s))^2) := by unfold A B; fun_prop
  unfold pathWeight
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ => d s)
        (c.intervalIntegrable 0 T)]
  congr 1
  norm_num [F, remaining]
  ring

private theorem decays (a : ℝ) (ha : a < 0) :
    Tendsto (fun t => exp (a*t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).mpr tendsto_id)

/-- Toromi's observable for the datum of Figure 1. -/
theorem observable_exact : observable (flow 0) = exp (-(9153/2000:ℝ)) := by
  have tail : Tendsto remaining atTop (𝓝 0) := by
    unfold remaining
    simpa only [mul_zero, add_zero] using
      ((((decays (-2) (by norm_num)).const_mul (729/400)).add
       ((decays (-5) (by norm_num)).const_mul (243/125))).add
       ((decays (-8) (by norm_num)).const_mul (81/100)))
  have small : Tendsto (fun t => wiener (flow t).val) atTop (𝓝 0) := by
    simp_rw [mass, A, B]
    simpa only [neg_one_mul, mul_zero, add_zero] using
      ((((decays (-1) (by norm_num)).const_mul (27/20)).add
        ((decays (-4) (by norm_num)).const_mul (9/5))).const_mul (√2))
  have close : Tendsto (fun t => observable (flow t)) atTop (𝓝 1) := by
    have low : Tendsto (fun t => 1 - 3 * wiener (flow t).val) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (small.const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds ?_
      (fun t => G_le_one (flowPrefix (flow t)))
    intro t
    exact le_trans (by linarith [minusOne_le_wiener (flow t)]) (terminal_floor (flow t))
  have result := ((tail.sub_const (9153/2000)).rexp).mul close
  simp only [zero_sub, mul_one] at result
  refine tendsto_nhds_unique tendsto_const_nhds (result.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have h := shutter ht
  rw [weight_exact] at h
  exact h.symm

/-- The factor after the shutter depends on the field left at T. -/
theorem after_shutter {T : ℝ} (hT : 0 ≤ T) :
    observable (flow T) = exp (-remaining T) := by
  apply mul_left_cancel₀ (pathWeight_pos (fun t => √2 * (A t + B t)) T).ne'
  rw [← shutter hT, observable_exact, weight_exact, ← exp_add]
  congr 1
  ring

end
end OneThread
