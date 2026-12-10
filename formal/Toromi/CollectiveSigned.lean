import Toromi.CollectiveAttribution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Toromi.CollectiveTrial
open Sobolev PeriodicStability EndpointConversion FixedReceiver CollectiveShell SignedObservable SuccessorProcedure Set Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section

def waveKey := seat k
def direction : CVec := WithLp.toLp 2 ![-Complex.I,Complex.I,Complex.I]
def unitTest : CVec := amplitude • direction
def W (b : Bool) (s : ℝ) := (lowState (PeriodicIVP.flow.value (state b) s)).val
def V (b : Bool) (s : ℝ) := (highState (PeriodicIVP.flow.value (state b) s)).val
def direct (b : Bool) (h : ℝ) := increment (annulus 4) h (fun s => mixed (W b s) (V b s))
def rest (b : Bool) (h : ℝ) := increment (annulus 4) h (fun s => bilinear (V b s) (V b s))
def mainRate (b : Bool) : ℝ := -(sign b : ℝ)*amplitude

theorem frequency : length waveKey^2 = 24 := by
  rw [frequency_sq]
  norm_num [waveKey,k,wave,seat,Wave.sq]
theorem in_shell : waveKey ∈ annulus 4 := by
  rw [mem_annulus]
  have n : 0 ≤ length waveKey := norm_nonneg _
  constructor <;> nlinarith only [frequency,n]

private theorem test_norm : ‖unitTest‖^2 = 2 := by
  rw [unitTest,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ amplitude from Real.sqrt_nonneg _),mul_pow,
    show amplitude^2 = 2/3 by exact Real.sq_sqrt (by norm_num)]
  have d : ‖direction‖^2 = 3 := by norm_num [direction,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  rw [d]; norm_num

private theorem test_perp : inner ℂ unitTest (freq waveKey) = 0 := by
  have perp : inner ℂ direction (freq waveKey) = 0 := by
    norm_num [waveKey,seat,k,direction,freq,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,Matrix.cons_val_two]
    ring
  rw [unitTest,←Complex.coe_smul,inner_smul_left,perp,mul_zero]

theorem unit_price (e : Coeffs) (legal : admissible e) (sq : squareSummable e) :
    |quadrature unitTest (e waveKey)| ≤ l2 e := by
  have c (z : CVec) : ‖conjVec z‖^2 = ‖z‖^2 := by simp [EuclideanSpace.norm_sq_eq,conjVec]
  have cost := sq.sum_le_tsum {waveKey,-waveKey} (fun i _ => sq_nonneg ‖e i‖)
  have ne : waveKey ≠ -waveKey := by decide +kernel
  simp only [Finset.sum_insert (by simpa using ne : waveKey ∉ ({-waveKey}:Finset Lattice)),
    Finset.sum_singleton,legal.2.1 waveKey,c] at cost
  have total : l2 e^2 = ∑' i, ‖e i‖^2 := Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))
  have point : |quadrature unitTest (e waveKey)| ≤ ‖unitTest‖*‖e waveKey‖ :=
    (Complex.abs_re_le_norm (inner ℂ unitTest (e waveKey))).trans (norm_inner_le_norm (𝕜 := ℂ) ..)
  have s := pow_le_pow_left₀ (abs_nonneg _) point 2
  rw [mul_pow,test_norm] at s
  exact le_of_sq_le_sq (by rw [total]; linarith only [s,cost]) (Real.sqrt_nonneg _)

private theorem read_target (b : Bool) : quadrature unitTest (packed (target b)) = mainRate b := by
  have d : quadrature direction (packed (target b)) = -(sign b : ℝ) := by
    change (inner ℂ direction (packed (target b))).re = _
    cases b <;> norm_num [direction,target,sign,PiLp.inner_apply,Fin.sum_univ_three,packed,
      Interpretation.component,Interpretation.embed,RCLike.inner_apply,Matrix.cons_val_two,show (2:Fin 3) ≠ 0 by decide]
  change (inner ℂ (amplitude • direction) (packed (target b))).re = _
  rw [show inner ℂ (amplitude • direction) (packed (target b)) =
       (amplitude : ℂ)*inner ℂ direction (packed (target b)) by
    rw [←Complex.coe_smul,inner_smul_left]; simp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change amplitude*quadrature direction (packed (target b)) = _
  rw [d,mainRate,mul_comm]

private theorem seed_key (b : Bool) : (state b).val waveKey = 0 := coefficients_zero _ _ (by cases b <;> decide +kernel)
private theorem jet_key (b : Bool) : coefficients (jet b) waveKey = packed (target b) := by
  have c (b : Bool) : coeff (jet b) (wave waveKey) = target b := by cases b <;> decide +kernel
  exact congrArg packed (c b)

theorem signed_output (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 step) :
    |quadrature unitTest ((PeriodicIVP.flow.value (state b) s).val waveKey)-mainRate b*s| ≤ 38*s^2 := by
  let u := PeriodicIVP.flow.value (state b) s
  have legal := SuccessorStrong.admissible_sub u.property.1 (legal b s)
  have price := unit_price (u.val-field b s) legal (NextReceiver.square_of_regular legal (SuccessorStrong.regular_sub u.property.2 (reg b 5 s)))
  have f : quadrature unitTest (field b s waveKey) = mainRate b*s := by
    change quadrature unitTest ((state b).val waveKey + s • coefficients (jet b) waveKey) = _
    rw [seed_key,zero_add,jet_key,map_smul,smul_eq_mul,read_target,mul_comm]
  simpa only [Pi.sub_apply,map_sub,f] using price.trans (motion b hs)

private theorem linear_integral (A h : ℝ) : (∫ s in (0:ℝ)..h, A*s) = (A/2)*h^2 := by
  rw [intervalIntegral.integral_const_mul,integral_id]
  ring

theorem inherited (b : Bool) (h : ℝ) : heatBlock (annulus 4) h (state b).val = 0 := by
  apply PiLp.ext; intro i
  have eq := shell_modes (seed b) i.val
  rw [if_pos i.property,(receiving_rows b).1] at eq
  change Real.exp _ • coefficients (seed b) i.val = 0
  rw [←eq,coefficients_zero [] i.val rfl,smul_zero]

theorem direct_increment (b : Bool) {h : ℝ} (ht : h ∈ Icc 0 step) : ‖direct b h‖ ≤ (195/2)*h^2 := by
  have cost (s : ℝ) (hs : s ∈ Ioc 0 h) : ‖heatBlock (annulus 4) (h-s) (mixed (W b s) (V b s))‖ ≤ 195*s := by
    have q := heat_contract (K := 4) (by norm_num) (sub_nonneg.mpr hs.2) (S := annulus 4)
      (fun _ hi => (mem_annulus.mp hi).1) (mixed (W b s) (V b s))
    have ex : Real.exp (-(h-s)*(4:ℝ)^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (by norm_num))
    exact q.trans ((mul_le_of_le_one_left (norm_nonneg _) ex).trans (direct_source b ⟨hs.1.le,hs.2.trans ht.2⟩))
  rw [←linear_integral]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1 (Filter.Eventually.of_forall cost)
    (Continuous.intervalIntegrable (by fun_prop) ..)

theorem complete (b : Bool) {h : ℝ} (ht : h ∈ Icc 0 step) :
    block (annulus 4) (PeriodicIVP.flow.value (state b) h).val = direct b h + rest b h := by
  have live : before (PeriodicIVP.flow.limit (state b)) (0+h) := fun m hm => (by simpa using ht.2 : 0+h ≤ step).trans_lt ((life_mass b).1 m hm)
  simpa only [direct,rest,W,V,lowState,highState,zero_add,PeriodicIVP.flow.initial,inherited] using account (state b) (K := 4) (b := 0) le_rfl ht.1 live J closed low_lengths (by norm_num)

private theorem rest_initial (b : Bool) :
    quadrature unitTest (bilinear (highState (state b)).val (highState (state b)).val waveKey) = mainRate b := by
  rw [(table_masks b).2,←FiniteEvolution.bilinear]
  have eq : coeff (Sparse.B (complement b) (complement b)) (wave waveKey) = target b := by cases b <;> decide +kernel
  change quadrature unitTest (packed _) = _
  rw [eq,read_target]

theorem rest_source (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 step) :
    |quadrature unitTest (bilinear (V b s) (V b s) waveKey)-mainRate b| ≤ 71*s := by
  let a := state b
  let u := PeriodicIVP.flow.value a s
  let v := highState u
  let v0 := highState a
  have cost := NextReceiver.symmetric_discrepancy waveKey unitTest test_perp v.property.1 v0.property.1 v.property.2 v0.property.2
  have t : 0 ≤ length waveKey*‖unitTest‖/2 := by unfold length; positivity
  have C : length waveKey*‖unitTest‖/2 ≤ 7/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow,mul_pow,frequency,test_norm]; norm_num
  have price := (masks_diff u a).2.trans (stationary b hs)
  rw [←rest_initial b]
  change |quadrature unitTest (bilinear v.val v.val waveKey)-quadrature unitTest (bilinear v0.val v0.val waveKey)| ≤ _
  apply cost.trans
  have e : l2 v0.val = 1 := (initial_sizes b).2
  rw [e]
  have de : 0 ≤ l2 (v.val-v0.val) := Real.sqrt_nonneg _
  have bound : length waveKey*‖unitTest‖/2*(2*1+l2 (v.val-v0.val))*l2 (v.val-v0.val) ≤ (7/2)*(2+10*s)*(10*s) :=
    mul_le_mul (mul_le_mul C (by linarith only [price]) (by linarith only [de]) (by norm_num)) price de
      (by have := hs.1; positivity)
  have st : s ≤ 1/262144 := hs.2
  exact bound.trans (by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr st)])

private theorem heat_integral (h A : ℝ) :
    (∫ s in (0:ℝ)..h, Real.exp (-(h-s)*24)*A) = A*(1-Real.exp (-h*24))/24 := by
  have der (s : ℝ) : HasDerivAt (fun x => Real.exp (-(h-x)*24)*(A/24)) (Real.exp (-(h-s)*24)*A) s := by
    convert! (((((hasDerivAt_id s).const_sub h).neg.mul_const 24).exp).mul_const (A/24)) using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s) (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp
  ring

/-- Signed complete complementary increment, including its own heat evolution and both signs. -/
theorem rest_increment (b : Bool) {h : ℝ} (ht : h ∈ Icc 0 step) :
    |quadrature unitTest (rest b h ⟨waveKey,in_shell⟩) - mainRate b*(1-Real.exp (-h*24))/24| ≤ (71/2)*h^2 := by
  let heat (s : ℝ) := Real.exp (-(h-s)*24)
  let F (s : ℝ) := bilinear (V b s) (V b s)
  let read (s : ℝ) := quadrature unitTest (F s waveKey)
  have ch : Continuous heat := by unfold heat; fun_prop
  have live : before (PeriodicIVP.flow.limit (state b)) (0+h) := fun m hm => (by simpa using ht.2 : 0+h ≤ step).trans_lt ((life_mass b).1 m hm)
  have cc (i : Lattice) (hi : i ∈ annulus 4) : ContinuousOn (fun s => F s i) (Icc 0 h) := by
    simpa only [F,V,highState,zero_add] using remaining_continuous (state b) (K := 4) le_rfl ht.1 live J closed low_lengths (by norm_num) hi
  have cr : ContinuousOn read (Icc 0 h) := (quadrature unitTest).continuous.comp_continuousOn (cc waveKey in_shell)
  have first := read_increment ht.1 F cc ⟨waveKey,in_shell⟩ unitTest
  change quadrature unitTest (rest b h ⟨waveKey,in_shell⟩) = ∫ s in (0:ℝ)..h, Real.exp (-(h-s)*length waveKey^2)*read s at first
  rw [frequency] at first
  rw [first,←heat_integral,←linear_integral]
  change |(∫ s in (0:ℝ)..h, heat s*read s)-(∫ s in (0:ℝ)..h, heat s*mainRate b)| ≤ _
  have ic1 : IntervalIntegrable (fun s => heat s*read s) volume 0 h := (ch.continuousOn.mul cr).intervalIntegrable_of_Icc ht.1
  have ic2 : IntervalIntegrable (fun s => heat s*mainRate b) volume 0 h := (ch.mul continuous_const).intervalIntegrable ..
  rw [←intervalIntegral.integral_sub ic1 ic2,←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ (Continuous.intervalIntegrable (by fun_prop) ..)
  apply Filter.Eventually.of_forall
  intro s hs
  have z : 0 < heat s := Real.exp_pos _
  have one : heat s ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (by norm_num))
  rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_pos z]
  exact (mul_le_of_le_one_left (abs_nonneg _) one).trans (rest_source b ⟨hs.1.le,hs.2.trans ht.2⟩)

theorem opposite (h : ℝ) (h0 : 0 < h) (within : h ≤ step) :
    quadrature unitTest ((PeriodicIVP.flow.value (state true) h).val waveKey) < 0 ∧
    0 < quadrature unitTest ((PeriodicIVP.flow.value (state false) h).val waveKey) := by
  have hi := (abs_le.mp (signed_output true ⟨h0.le,within⟩)).2
  have lo := (abs_le.mp (signed_output false ⟨h0.le,within⟩)).1
  have a : 4/5 < amplitude := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have tiny : h ≤ 1/262144 := within
  norm_num [mainRate,sign] at hi lo
  constructor <;> nlinarith only [hi,lo,mul_pos h0 (sub_pos.mpr a),mul_nonneg h0.le (sub_nonneg.mpr tiny)]


end
end Toromi.CollectiveTrial
