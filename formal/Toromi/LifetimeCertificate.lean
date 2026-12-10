import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Toromi.Lifetime.Certificate

/-- A segment keeps both endpoint observables. The multiplier is physical elapsed
action, and the price already includes the initial discrepancy on this segment. -/
structure Segment (g h p c : ℝ) : Prop where
  multiplier_nonneg : 0 ≤ p
  bound : |g - p * h| ≤ c

theorem compose {g h k p q c d : ℝ} (left : Segment g h p c)
    (right : Segment h k q d) : Segment g k (p*q) (c+p*d) := by
  refine ⟨mul_nonneg left.multiplier_nonneg right.multiplier_nonneg, ?_⟩
  calc
    |g - p*q*k| = |(g-p*h)+p*(h-q*k)| := by ring_nf
    _ ≤ |g-p*h| + |p*(h-q*k)| := abs_add_le _ _
    _ ≤ c + p*d := by
      rw [abs_mul, abs_of_nonneg left.multiplier_nonneg]
      exact add_le_add left.bound (mul_le_mul_of_nonneg_left right.bound left.multiplier_nonneg)

theorem handoff {g h k j p q c d distance : ℝ} (left : Segment g h p c)
    (jump : |h-k| ≤ 3*distance) (right : Segment k j q d) :
    Segment g j (p*q) (c+p*(3*distance+d)) := by
  have transition : Segment h k 1 (3*distance) := ⟨by norm_num, by simpa using jump⟩
  simpa using compose left (compose transition right)

/-- Outward enclosures of the multiplier, terminal value and charge. -/
theorem enclose {g h p c l u a b d : ℝ} (seg : Segment g h p c)
    (hg : g ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hah : a ≤ h) (hhb : h ≤ b)
    (hl : l ≤ p) (hu : p ≤ u) (hc : c ≤ d) :
    g ∈ Set.Icc (max 0 (l*a-d)) (min 1 (u*b+d)) := by
  have e := abs_le.mp seg.bound
  have ll := mul_le_mul_of_nonneg_right hl ha
  have lm := mul_le_mul_of_nonneg_left hah seg.multiplier_nonneg
  have um := mul_le_mul_of_nonneg_left hhb seg.multiplier_nonneg
  have uu := mul_le_mul_of_nonneg_right hu (ha.trans (hah.trans hhb))
  exact ⟨max_le hg.1 (by linarith), le_min hg.2 (by linarith)⟩

end Toromi.Lifetime.Certificate

namespace Toromi.Lifetime.Certificate

/-- A rational lower approximation with a freely chosen subdivision count. -/
theorem pow_lower_exp (z : ℝ) (n : ℕ) (hn : 0 < n) (hz : 0 ≤ 1 + z/n) :
    (1 + z/n)^n ≤ Real.exp z := by
  have h := pow_le_pow_left₀ hz (show 1 + z/n ≤ Real.exp (z/n) by
    simpa [add_comm] using Real.add_one_le_exp (z/n)) n
  rw [← Real.exp_nat_mul] at h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rwa [show (n:ℝ)*(z/n) = z by field_simp] at h

/-- Kernel replay of the numerical three-shear implication. The premise is
the analytic residual bound on the specified path, with its terminal value one. -/
theorem three_shear_positive {g : ℝ}
    (h : |g - Real.exp (-((101/50:ℝ)^2 * (256/513)))| ≤
      3*((101/50:ℝ)/257 + (256/513)*(401/10000)/Real.sqrt 2)) :
    3/50 < g := by
  let z : ℝ := -((101/50:ℝ)^2*(256/513))
  have hp := pow_lower_exp z 128 (by decide) (by norm_num [z])
  have hp' : (127/1000:ℝ) ≤ Real.exp z := le_trans (by norm_num [z]) hp
  have hs : (7/5:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hc : (256/513:ℝ)*(401/10000)/Real.sqrt 2 ≤ 9/625 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < Real.sqrt 2)).2
    linarith
  change |g - Real.exp z| ≤ _ at h
  have := (abs_le.mp h).1
  linarith

end Toromi.Lifetime.Certificate

namespace Toromi.Lifetime.Certificate

theorem taper_integral {h : ℝ} (hh : 0 < h) (k : ℕ) :
    (∫ t in (0:ℝ)..h, (1-t/h)^k) = h/(k+1) := by
  have e := intervalIntegral.integral_comp_div (a := 0) (b := h)
    (fun t : ℝ => (1-t)^k) hh.ne'
  simp only [zero_div, div_self hh.ne', smul_eq_mul] at e
  rw [e, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) 1, integral_pow]
  simp [div_eq_mul_inv]

theorem taper_action {h : ℝ} (hh : 0 < h) (k : ℕ) (s : ℝ) :
    (∫ t in (0:ℝ)..h, (s*(1-t/h)^k)^2) = s^2 * (h/(2*k+1)) := by
  simp_rw [mul_pow, ← pow_mul]
  rw [intervalIntegral.integral_const_mul, taper_integral hh]
  push_cast
  ring_nf

theorem taper_linear_price (k : ℕ) :
    (∫ t in (0:ℝ)..(k+1), |(1-t/(k+1))^(k+1) - (1-t/(k+1))^k|) =
      1/((k:ℝ)+2) := by
  have hk : (0:ℝ) < k+1 := by positivity
  have eq := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := (k+1:ℝ))
    (f := fun t => |(1-t/(k+1))^(k+1) - (1-t/(k+1))^k|)
    (g := fun t => (1-t/(k+1))^k - (1-t/(k+1))^(k+1)) (by
      intro t ht
      rw [Set.uIcc_of_le hk.le] at ht
      have ht0 : 0 ≤ 1-t/(k+1:ℝ) := by
        have := (div_le_one hk).2 ht.2
        linarith
      have ht1 : 1-t/(k+1:ℝ) ≤ 1 := by
        have := div_nonneg ht.1 hk.le
        linarith
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr (by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 k)))]
      ring)
  rw [eq, intervalIntegral.integral_sub, taper_integral hk, taper_integral hk]
  · push_cast
    field_simp
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

end Toromi.Lifetime.Certificate
