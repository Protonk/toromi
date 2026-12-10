import Toromi.CollectiveMotion
import Toromi.CollectiveDuhamel

namespace Toromi.CollectiveTrial
open Sobolev PeriodicStability EndpointConversion FixedReceiver CollectiveShell SuccessorProcedure Finset Set
open scoped InnerProductSpace
noncomputable section

private theorem filter_at (P : Wave → Bool) (u : Poly) (i : Wave) :
    coeff (u.filter (fun m => P m.k)) i = if P i then coeff u i else Vec.zero := by
  have cons (a : Mode) (u : Poly) : coeff (a::u) i = if a.k = i then a.v.plus (coeff u i) else coeff u i := rfl
  induction u with
  | nil => simp [coeff]
  | cons a u ih =>
    by_cases ha : a.k = i
    · cases val : P i <;> simp [ha,val,ih,cons]
    · cases val : P a.k <;> cases other : P i <;> simp [ha,val,other,ih,cons]

theorem shell_modes (p : Poly) (i : Lattice) :
    coefficients (shell p) i = if i ∈ annulus 4 then coefficients p i else 0 := by
  have mem : i ∈ annulus 4 ↔ 16 ≤ (wave i).sq ∧ (wave i).sq < 64 := by
    rw [mem_annulus]
    have e := frequency_sq i
    have n : 0 ≤ length i := norm_nonneg _
    constructor
    · intro h
      exact ⟨by exact_mod_cast (show (16:ℝ) ≤ ((wave i).sq : ℝ) by nlinarith only [e,h.1,n]),
        by exact_mod_cast (show ((wave i).sq : ℝ) < 64 by nlinarith only [e,h.1,h.2,n])⟩
    · intro h
      obtain ⟨lo,hi⟩ := h
      have l : (16:ℝ) ≤ ((wave i).sq : ℝ) := by exact_mod_cast lo
      have z : ((wave i).sq : ℝ) < 64 := by exact_mod_cast hi
      constructor <;> nlinarith only [e,l,z,n]
  let P (j : Wave) := decide (16 ≤ j.sq) && decide (j.sq < 64)
  have eq : coeff (shell p) (wave i) = if P (wave i) then coeff p (wave i) else Vec.zero := filter_at P p (wave i)
  change packed (coeff (shell p) (wave i)) = _
  rw [eq]
  by_cases h : i ∈ annulus 4
  · rw [if_pos (by simpa [P] using mem.mp h),if_pos h]
    rfl
  · have out := mt mem.mpr h
    rw [if_neg (by simpa [P] using out),if_neg h]
    exact coefficients_zero [] i rfl

theorem shell_norm (p : Poly) :
    ‖block (annulus 4) (coefficients p)‖^2 = (Collision.hsq 0 (shell p) : ℝ) := by
  rw [←norm_table,block_sq]
  have finite : ∑' i, ‖coefficients (shell p) i‖^2 = ∑ i ∈ annulus 4, ‖coefficients (shell p) i‖^2 :=
    tsum_eq_sum (fun i hi => by simp [shell_modes,hi])
  change _ = (Real.sqrt (∑' i, ‖coefficients (shell p) i‖^2))^2
  rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _)),finite]
  exact sum_congr rfl (fun i hi => by rw [shell_modes,if_pos hi])

def rateBlock (b : Bool) := block (annulus 4) (coefficients (jet b))
def amplitude : ℝ := Real.sqrt (2/3)

theorem rate_norm (b : Bool) : ‖rateBlock b‖ = amplitude := by
  have e := shell_norm (jet b)
  rw [(receiving_rows b).2.2.2.2] at e
  change ‖rateBlock b‖ = Real.sqrt (2/3)
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr
  norm_num at e
  exact e.symm

theorem reference_block (b : Bool) (t : ℝ) : block (annulus 4) (field b t) = t • rateBlock b := by
  apply PiLp.ext
  intro i
  have zero : coefficients (seed b) i.val = 0 := by
    have eq := shell_modes (seed b) i.val
    rw [if_pos i.property,(receiving_rows b).1] at eq
    exact eq.symm.trans (coefficients_zero [] _ rfl)
  change coefficients (seed b) i.val + t • coefficients (jet b) i.val = t • coefficients (jet b) i.val
  rw [zero,zero_add]

theorem output_error (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 step) :
    ‖block (annulus 4) (PeriodicIVP.flow.value (state b) t).val - t • rateBlock b‖ ≤ 38*t^2 := by
  rw [←reference_block]
  let u := PeriodicIVP.flow.value (state b) t
  have sq := NextReceiver.square_of_regular (SuccessorStrong.admissible_sub u.property.1 (legal b t))
    (SuccessorStrong.regular_sub u.property.2 (reg b 5 t))
  exact (block_le (annulus 4) sq).trans (motion b ht)

/-- The entire normalized receiving shell is enclosed, with the nonzero first-order term. -/
theorem shell_output (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 step) :
    |‖block (annulus 4) (PeriodicIVP.flow.value (state b) t).val‖-amplitude*t| ≤ 38*t^2 := by
  have h := (abs_norm_sub_norm_le _ _).trans (output_error b ht)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,rate_norm,mul_comm] using h

/-- No state in the tested pair reaches the predeclared critical threshold at any scheduled time. -/
theorem threshold_refused (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 step) :
    2*‖block (annulus 4) (PeriodicIVP.flow.value (state b) t).val‖ < eta := by
  have a : amplitude ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have upper := (abs_le.mp (shell_output b ht)).2
  have t_bound := ht.2
  have small := pow_le_pow_left₀ ht.1 t_bound 2
  have cost := mul_le_mul_of_nonneg_right a ht.1
  norm_num [step,eta] at t_bound small ⊢
  linarith only [t_bound,small,cost,upper]

end
end Toromi.CollectiveTrial
