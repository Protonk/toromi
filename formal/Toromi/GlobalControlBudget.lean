import Toromi.GlobalControlTransport
import Toromi.GlobalControlLattice
import Toromi.HalfPeriod
import Toromi.FlowEnergy

namespace Toromi.GlobalControl
open Set Real MeasureTheory
noncomputable section

/-- Replacing √(E/3) by (1+E/3)/2 leaves an affine positive denominator.
This primitive stays differentiable at zero enstrophy. R is H² squared. -/
theorem integrated_enstrophy {E R D : ℝ → ℝ} {t c : ℝ} (t0 : 0 ≤ t)
    (c0 : 0 ≤ c) (gap : c*sqrt 3 < 199/200)
    (cont : ContinuousOn E (Icc 0 t)) (initial : E 0 ≤ 3)
    (pos : ∀ r ∈ Icc 0 t, 0 ≤ E r) (rcont : ContinuousOn R (Icc 0 t))
    (der : ∀ r ∈ Ico 0 t, HasDerivWithinAt E (D r) (Ici r) r)
    (law : ∀ r ∈ Ico 0 t, D r ≤ -2*(1-c*sqrt (E r))*R r)
    (pc : ∀ r ∈ Ico 0 t, E r ≤ R r) : (∫ r in 0..t, R r) < 15 := by
  let b (r : ℝ) := 201/400-(199/1200)*E r
  have cap (r : ℝ) (hr : r ∈ Icc 0 t) : E r ≤ 3 := by
    have sub : Ico 0 r ⊆ Ico 0 t := fun j hj => ⟨hj.1,hj.2.trans_le hr.2⟩
    have h := enstrophy_decay hr.1 c0 gap (cont.mono (Icc_subset_Icc_right hr.2))
      initial (fun j hj => der j (sub hj)) (fun j hj => law j (sub hj)) (fun j hj => pc j (sub hj))
    exact h.trans (by linarith only [exp_le_one_iff.mpr (show -r/100 ≤ 0 by linarith only [hr.1])])
  have bottom (r : ℝ) (hr : r ∈ Icc 0 t) : 1/200 ≤ b r := by dsimp [b]; linarith only [cap r hr]
  have bp (r : ℝ) (hr : r ∈ Icc 0 t) : 0 < b r := (by norm_num : (0:ℝ)<1/200).trans_le (bottom r hr)
  have bc : ContinuousOn b (Icc 0 t) := continuousOn_const.sub (cont.const_mul _)
  let F (r : ℝ) := (600/199)*log (b r)
  let slope (r : ℝ) := (-D r)/(2*b r)
  have fc : ContinuousOn F (Icc 0 t) := (bc.log (fun r hr => (bp r hr).ne')).const_mul _
  have fd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivWithinAt F (slope r) (Ioi r) r := by
    have inp : r ∈ Ico 0 t := ⟨hr.1.le,hr.2⟩
    have dr : HasDerivWithinAt b (-(199/1200*D r)) (Ici r) r := ((der r inp).const_mul (199/1200)).const_sub _
    convert! ((dr.log (bp r ⟨hr.1.le,hr.2.le⟩).ne').const_mul (600/199)).Ioi_of_Ici using 1
    dsimp [slope]
    field_simp
    ring
  have price (r : ℝ) (hr : r ∈ Ioo 0 t) : R r ≤ slope r := by
    have inp : r ∈ Ico 0 t := ⟨hr.1.le,hr.2⟩
    have full : r ∈ Icc 0 t := ⟨hr.1.le,hr.2.le⟩
    have unit : c*3 ≤ (199/200)*sqrt 3 := by
      calc c*3 = c*sqrt 3*sqrt 3 := by rw [mul_assoc,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)]
           _ ≤ _ := mul_le_mul_of_nonneg_right gap.le (sqrt_nonneg _)
    have product := mul_le_mul_of_nonneg_right unit (sqrt_nonneg (E r))
    have am : 2*sqrt 3*sqrt (E r) ≤ 3+E r := by
      nlinarith only [sq_nonneg (sqrt 3-sqrt (E r)),sq_sqrt (by norm_num : (0:ℝ)≤3),sq_sqrt (pos r full)]
    have factor : b r ≤ 1-c*sqrt (E r) := by dsimp [b]; linarith only [am,product]
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (bp r full))).mpr
    nlinarith only [law r inp,mul_le_mul_of_nonneg_right factor ((pos r full).trans (pc r inp))]
  have bound := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le t0 fc fd (rcont.integrableOn_Icc) price
  have et := log_le_log (bp t ⟨t0,le_rfl⟩) (show b t ≤ 201/400 by dsimp [b]; linarith only [pos t ⟨t0,le_rfl⟩])
  have e0 := log_le_log (by norm_num : (0:ℝ)<1/200) (bottom 0 ⟨le_rfl,t0⟩)
  have ratio : log (201/400)-log (1/200) = log (201/2) := by
    rw [←log_div (by norm_num) (by norm_num)]
    norm_num
  have logp : log (201/2) < 19/4 := by
    apply (log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤19/4) 10)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  dsimp [F] at bound
  linarith only [bound,et,e0,ratio,logp]

open Finset Sobolev PeriodicStability

private theorem injective_key : Function.Injective evenKey := by
  rintro ⟨x,y,z⟩ ⟨i,j,k⟩ h
  simpa [evenKey] using h

/-- Cauchy–Schwarz with the shifted weight on the support of the actual field.
The output is the ordinary unweighted Wiener norm on the whole lattice. -/
theorem shifted_wiener {u : Coeffs} (mean : u 0 = 0) (support : HalfPeriod.supported u)
    (reg : regular 2 u) : wiener u^2 ≤ 5*(sizeAt 2 u^2 + 4*sizeAt 1 u^2) := by
  let e (k : Lattice) := (profile 2 u k)^2+4*(profile 1 u k)^2
  have nn (k : Lattice) : 0 ≤ e k := by unfold e; positivity
  have s0 : Summable e := reg.add ((lower_order mean (by decide : 1 ≤ 2) reg).mul_left 4)
  have sm : (∑' k, e k) = sizeAt 2 u^2 + 4*sizeAt 1 u^2 := by
    dsimp only [e,sizeAt,totalSize]
    rw [reg.tsum_add ((lower_order mean (by decide : 1≤2) reg).mul_left 4),tsum_mul_left,
      sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _)),sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  have shifted (k : Lattice) : ‖u (evenKey k)‖^2 ≤ shiftedFourth k*e (evenKey k) := by
    by_cases hk : k=0
    · have key : evenKey 0 = 0 := by decide +kernel
      simp [hk,key,mean,e,profile]
    have key : evenKey k ≠ 0 := by
      intro bad
      have eq : evenKey k = evenKey 0 := bad
      exact hk (injective_key eq)
    have gap := frequency_gap key
    have npos : 0 < length (evenKey k)^4+4*length (evenKey k)^2 := by positivity
    simp only [e,profile,shiftedFourth,←length_sq]
    change _ ≤ (1/((length (evenKey k)^2)^2+4*length (evenKey k)^2))*_
    rw [←pow_mul,div_mul_eq_mul_div,one_mul,le_div_iff₀ npos]
    exact le_of_eq (by ring)
  have total : (∑' k, ‖u (evenKey k)‖) = wiener u := by
    apply injective_key.tsum_eq (f := fun k => ‖u k‖)
    intro k hk
    by_cases odd : k.2.2%2 = 0
    · refine ⟨(k.1,k.2.1,k.2.2/2),?_⟩
      change (k.1,k.2.1,2*(k.2.2/2)) = k
      rw [show 2*(k.2.2/2) = k.2.2 by omega]
    · exact False.elim (hk (by change ‖u k‖ = 0; rw [support k odd,norm_zero]))
  let M := 5*(∑' k, e k)
  have m0 : 0 ≤ M := mul_nonneg (by norm_num) (tsum_nonneg nn)
  have patch (S : Finset Lattice) : (∑ k ∈ S, ‖u (evenKey k)‖) ≤ sqrt M := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun k _ => show 0 ≤ shiftedFourth k by unfold shiftedFourth; positivity)
      (fun k _ => nn (evenKey k)) (fun k _ => shifted k)
    have r : (∑ k ∈ S, e (evenKey k)) ≤ ∑' k, e k := by
      rw [←sum_image (f := e) (s := S) (g := evenKey) (fun _ _ _ _ h => injective_key h)]
      exact s0.sum_le_tsum _ (fun k _ => nn k)
    have z := (shifted_summable.sum_le_tsum S (fun k _ => by unfold shiftedFourth; positivity)).trans shifted_sum.le
    exact (le_sqrt (sum_nonneg (fun _ _ => norm_nonneg _)) m0).mpr
      (h.trans (mul_le_mul z r (sum_nonneg (fun k _ => nn _)) (by norm_num)))
  have all := Real.tsum_le_of_sum_le (fun k => norm_nonneg (u (evenKey k))) patch
  rw [total] at all
  exact (pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) all 2).trans_eq
    ((sq_sqrt m0).trans (by rw [←sm]))


end
end Toromi.GlobalControl
