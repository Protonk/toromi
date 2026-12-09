import Toromi.DoubledShear
import Toromi.ObservableRows
import Toromi.SignedObservable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Toromi.OpeningObservable
open Sobolev PeriodicStability FixedReceiver EndpointConversion OpeningPolynomial DoubledShear
open SuccessorBudget JoinedInteraction SuccessorProcedure Set SignedObservable
noncomputable section

theorem fixed_read (z : CVec) : quadrature test z = read z := read_inner z

theorem fixed_geometry : length key = 3 ∧ inner ℂ test (freq key) = 0 ∧ length key*‖test‖ ≤ 9/2 :=
  ⟨FixedReceiver.geometry.1,test_transverse,fixed_price⟩

theorem finite_read (p : Poly) : read (coefficients p key) = (ProducedMode.read (coeff p ProducedMode.outputKey) : ℝ) := by
  simp [FixedReceiver.read,coefficients,Interpretation.component,Interpretation.embed,ProducedMode.read,
    ProducedMode.outputKey,wave,key]

theorem reference_polynomial (t : ℝ) :
    read (bilinear (ref t) (ref t) key) = 3/16*t^2+9/16*t^3-147/128*t^4 := by
  have one (x y : Poly) : quadrature test (coefficients (Sparse.B x y) key) =
      (ProducedMode.readB x y : ℝ) := by rw [fixed_read,finite_read,ProducedMode.readB_spec]
  obtain ⟨aa,aj,ah,ja,jj,jh,ha,hj,hh⟩ := ObservableRows.rows
  rw [←fixed_read,expanded]
  change quadrature test (_ + _ + _ + _ + _) = _
  simp only [map_add,map_smul,smul_eq_mul,one]
  change (ProducedMode.readB ObservableRows.a ObservableRows.a : ℝ) + _ + _ + _ + _ = _
  simp only [show A = ObservableRows.a from rfl,show D = ObservableRows.j from rfl,
    show H = ObservableRows.h from rfl,aa,aj,ah,ja,jj,jh,ha,hj,hh]
  push_cast
  ring

theorem reference_blind (t : ℝ) : ref t key = 0 := by
  obtain ⟨a,j,h,_⟩ := ObservableRows.reference_data
  change coefficients A key + t • coefficients D key + t^2 • coefficients H key = 0
  rw [coefficients_zero _ _ a,coefficients_zero _ _ j,coefficients_zero _ _ h]
  simp

theorem reference_size {t : ℝ} (ht : t ∈ Icc 0 tau) : l2 (ref t) ≤ 5/4 := by
  let row (p : Poly) := pack 0 (coefficients p) (finite_square_summable 0 p)
  have magnitude (p : Poly) : ‖row p‖ = totalSize (profile 0 (coefficients p)) :=
    weighted_norm (row p) (fun _ => rfl)
  obtain ⟨_,_,_,na,nj,nh,_⟩ := ObservableRows.reference_data
  change Collision.hsq 0 A = 3/2 at na
  change ProducedMode.majorant 0 D = 10 at nj
  change ProducedMode.majorant 0 H = 29 at nh
  have sa := finite_norm_sq 0 A
  rw [←magnitude, na] at sa
  norm_num at sa
  have a : ‖row A‖ ≤ 123/100 := by nlinarith only [sa, norm_nonneg (row A)]
  have j := (magnitude D).trans_le (finite_majorant 0 D)
  have h := (magnitude H).trans_le (finite_majorant 0 H)
  rw [nj] at j
  rw [nh] at h
  norm_num at j h
  have id : l2 (ref t) = ‖reference 0 t‖ := by
    have p : profile 0 (ref t) = fun k => ‖ref t k‖ := by funext k; simp [profile]
    simpa only [sizeAt,p,FixedReceiver.l2] using (weighted_norm (reference 0 t) (reference_mode 0 t)).symm
  rw [id]
  change ‖row A + t • row D + t^2 • row H‖ ≤ _
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sq_nonneg t)]
  calc _ ≤ 123/100 + tau*10 + tau^2*29 := add_le_add
            (add_le_add a (mul_le_mul ht.2 j (norm_nonneg _) (ht.1.trans ht.2)))
            (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) h (norm_nonneg _) (sq_nonneg _))
       _ ≤ _ := by norm_num [tau]

theorem reference_work_lower {t : ℝ} (ht : t ∈ Icc 0 tau) :
    3/16*t^2 ≤ read (bilinear (ref t) (ref t) key) := by
  rw [reference_polynomial]
  have c : 0 ≤ 9/16-(147/128)*t := by
    have bound := ht.2
    norm_num [tau] at bound
    linarith
  nlinarith only [mul_nonneg (pow_nonneg ht.1 3) c]

theorem opening_rate_of_signed_work (w : CVec) (perp : inner ℂ w (freq key) = 0)
    (price : length key*‖w‖ ≤ 9/2) {t : ℝ} (ht : t ∈ Icc 0 tau)
    (main : 3/16*t^2 ≤ quadrature w (bilinear (ref t) (ref t) key)) :
    t^2/32 ≤ quadrature w (bilinear (u t).val (u t).val key) := by
  have time : t ≤ 3*tau := by linarith [ht.2,show 0 ≤ tau by norm_num [tau]]
  have budget := OpeningError.prefix_l2 PeriodicIVP.flow ht (fun m hm => time.trans_lt (interval.1 m hm))
  let E := l2 ((u t).val-ref t)
  change E ≤ 1264/3*t^3 at budget
  have E0 : 0 ≤ E := Real.sqrt_nonneg _
  have etiny : E ≤ 1/6 := budget.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.1 ht.2 3) (by norm_num : (0:ℝ) ≤ 1264/3)).trans (by norm_num [tau]))
  have close := discrepancy key w perp price
    (u t).property.1 (reference_admissible t) (u t).property.2 (reference_regular 5 t)
  change |_ - _| ≤ (9/2)*(2*l2 (ref t)+E)*E at close
  have cost : (9/2)*(2*l2 (ref t)+E) ≤ 12 := by linarith only [reference_size ht,etiny]
  have p := (abs_le.mp (close.trans (mul_le_mul_of_nonneg_right cost E0))).1
  have room : 1/32 ≤ 3/16-5056*t := by
    have bound := ht.2
    norm_num [tau] at bound
    linarith
  nlinarith only [p,budget,main,mul_le_mul_of_nonneg_right room (sq_nonneg t)]

theorem rate {t : ℝ} (ht : t ∈ Icc 0 tau) :
    t^2/32 ≤ read (bilinear (u t).val (u t).val key) := by
  simpa only [fixed_read] using opening_rate_of_signed_work test test_transverse fixed_price ht
    (by simpa only [fixed_read] using reference_work_lower ht)

theorem integrate_opening (w : CVec) {t : ℝ} (ht : t ∈ Icc 0 tau)
    (lower_rate : ∀ r ∈ Icc 0 t, r^2/32 ≤ quadrature w (bilinear (u r).val (u r).val key)) :
    t^3/192 ≤ quadrature w ((u t).val key) := by
  have life : before (PeriodicIVP.flow.limit SameSolution.original) (0+t) := by
    intro m hm
    have h := interval.1 m hm
    linarith [ht.2,show 0 ≤ tau by norm_num [tau]]
  let heat (r : ℝ) := Real.exp (-(t-r)*length key^2)
  have ci : Continuous (fun r : ℝ => heat r*(r^2/32)) := by dsimp [heat]; fun_prop
  have res := duhamel_lower SameSolution.original key w (start := 0) (by norm_num) ht.1 life
    (fun r => r^2/32) (ci.intervalIntegrable ..) (fun r hr => by
      simpa only [zero_add,u] using lower_rate r hr)
  have initial : SameSolution.original.val key = 0 := coefficients_zero _ _ ObservableRows.reference_data.1
  simp only [zero_add,PeriodicIVP.flow.initial,initial,map_zero,mul_zero,sub_zero] at res
  have integral : (∫ r in (0:ℝ)..t, (1/64:ℝ)*r^2) = t^3/192 := by
    rw [intervalIntegral.integral_const_mul,integral_pow]; norm_num; ring
  have lower : (∫ r in (0:ℝ)..t, (1/64:ℝ)*r^2) ≤ ∫ r in (0:ℝ)..t, heat r*(r^2/32) := by
    apply intervalIntegral.integral_mono_on ht.1 (Continuous.intervalIntegrable (by fun_prop) ..) (ci.intervalIntegrable ..)
    intro r hr
    have h := Real.add_one_le_exp (-(t-r)*length key^2)
    rw [fixed_geometry.1] at h
    have small : t ≤ 1/32768 := ht.2
    have half : 1/2 ≤ heat r := by
      dsimp [heat]; rw [fixed_geometry.1]
      apply le_trans _ h
      linarith only [small,hr.1]
    nlinarith only [mul_le_mul_of_nonneg_right half (sq_nonneg r)]
  rw [integral] at lower
  exact lower.trans res

/-- A signed reading of the original field at every opening time, with no residual or IVP hypothesis. -/
theorem opening {t : ℝ} (ht : t ∈ Icc 0 tau) : t^3/192 ≤ observed t := by
  have h := integrate_opening test ht (fun _ hr => by simpa only [fixed_read] using rate ⟨hr.1,hr.2.trans ht.2⟩)
  simpa only [observed,coefficient_eq,fixed_read,FixedReceiver.read] using h

structure Refined (v : Field) : Prop extends Incoming tau v where
  baseline : tau^3/192 ≤ read (v key)

theorem original_refined : Refined (u tau).val :=
  ⟨interval.2.1,by simpa only [observed,coefficient_eq,FixedReceiver.read] using opening (t := tau) ⟨by norm_num [tau],le_rfl⟩⟩

/-- A fresh receiver uses only the refined packet. The baseline is required of every realization. -/
theorem fresh {v : Field} (packet : Refined v) {s : ℝ} (hs : s ∈ Icc 0 duration) :
    Real.exp (-9*s)*(tau^3/192)+s*tau^2/64 ≤
      read ((PeriodicIVP.flow.value (PeriodicIVP.state packet.toIncoming) s).val key) := by
  have gain := ((PeriodicIVP.successor packet.toIncoming).2 s hs).1
  linarith only [gain,mul_le_mul_of_nonneg_left packet.baseline (Real.exp_pos (-9*s)).le]

theorem combined {s : ℝ} (pos : 0 < s) (within : s ≤ duration) :
    Real.exp (-9*s)*(tau^3/192)+s*tau^2/64 ≤ observed (tau+s) := by
  have baseline := opening (t := tau) ⟨by norm_num [tau],le_rfl⟩
  linarith only [(receiver pos within).2,mul_le_mul_of_nonneg_left baseline (Real.exp_pos (-9*s)).le]

end
end Toromi.OpeningObservable
