import Toromi.GlobalControlReceipt
import Toromi.GlobalControlTransport
import Toromi.NextReceiverDiscrepancy
import Toromi.TorusSeries

namespace Toromi.GlobalControl
open Sobolev PeriodicStability FixedReceiver SignedObservable SuccessorProcedure Finset
open scoped InnerProductSpace
noncomputable section

private theorem absolute0 (a : State) : Summable (fun k => ‖a.val k‖) := by
  have eq : profile 0 a.val = fun k => ‖a.val k‖ := by funext k; simp [profile]
  rw [←eq]
  exact (OpeningWeight.sobolev_fourier 0 a.val a.property.1.1 (lower_order a.property.1.1 (by decide) a.property.2)).1

private theorem product_series (a b : State) :
    Summable (fun z : Lattice × Lattice => ‖a.val z.2‖*‖b.val (z.1-z.2)‖) ∧
    (∑' k, LocalH3.envelope a.val b.val k) = wiener a.val*wiener b.val := by
  let F (z : Lattice × Lattice) := ‖a.val z.1‖*‖b.val z.2‖
  have ha : Summable (fun k => ‖‖a.val k‖‖) := by simpa only [norm_norm] using absolute0 a
  have hb : Summable (fun k => ‖‖b.val k‖‖) := by simpa only [norm_norm] using absolute0 b
  have fs : Summable F := summable_mul_of_summable_norm (f := fun k => ‖a.val k‖) (g := fun k => ‖b.val k‖) ha hb
  have regroup : Summable (fun z => F (TorusSeries.routes z)) := TorusSeries.routes.summable_iff.mpr fs
  refine ⟨regroup,?_⟩
  calc (∑' k, LocalH3.envelope a.val b.val k) = ∑' z, F (TorusSeries.routes z) := regroup.tsum_prod.symm
       _ = ∑' z, F z := TorusSeries.routes.tsum_eq F
       _ = wiener a.val*wiener b.val := (tsum_mul_tsum_of_summable_norm (f := fun k => ‖a.val k‖) (g := fun k => ‖b.val k‖) ha hb).symm

/-- Every paired Fourier order, at a single output, with the entire translated input still present. -/
theorem paired_mode (a b : State) (k : Lattice) :
    ‖bilinear a.val b.val k + bilinear b.val a.val k‖ ≤ length k*LocalH3.envelope a.val b.val k := by
  let y := bilinear a.val b.val k + bilinear b.val a.val k
  have perp : inner ℂ y (freq k) = 0 := by
    rw [←inner_conj_symm]; simp [y,bilinear,inner_add_right,projected_transverse]
  have sq (a : State) := NextReceiver.square_of_regular a.property.1 a.property.2
  let term p := work k (a.val p) (b.val (k-p)) y + work k (b.val (k-p)) (a.val p) y
  have sa := (mode_absolute k y (le_refl _) a.val b.val (sq a) (sq b)).1.of_abs
  have sb := (mode_absolute k y (le_refl _) b.val a.val (sq b) (sq a)).1.of_abs
  have sr : Summable (fun p => work k (b.val (k-p)) (a.val p) y) := by
    simpa [Function.comp_def] using (Equiv.subLeft k).summable_iff.mpr sb
  have swap : modeSum k y b.val a.val = ∑' p, work k (b.val (k-p)) (a.val p) y := by
    simpa [modeSum] using ((Equiv.subLeft k).tsum_eq (fun p => work k (b.val p) (a.val (k-p)) y)).symm
  have size : ‖y‖^2 = ∑' p, term p := by
    have e : ‖y‖^2 = quadrature y y := (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
    conv_lhs => rw [e]; rhs; unfold y
    rw [map_add,NextReceiver.projected_sum _ _ perp a.property.1 b.property.1 a.property.2 b.property.2,
      NextReceiver.projected_sum _ _ perp b.property.1 a.property.1 b.property.2 a.property.2,swap]
    exact (sa.tsum_add sr).symm
  have sf : Summable (fun p => ‖a.val p‖*‖b.val (k-p)‖) := (product_series a b).1.prod_factor k
  have each (p : Lattice) : term p ≤ (length k*‖y‖)*(‖a.val p‖*‖b.val (k-p)‖) :=
    (le_abs_self _).trans (NextReceiver.orthogonal_symbol _ _ _ _ perp)
  have est : ‖y‖^2 ≤ ‖y‖*(length k*LocalH3.envelope a.val b.val k) := by
    rw [size]
    have sum : Summable term := sa.add sr
    exact (sum.tsum_le_tsum each (sf.mul_left _)).trans_eq (by rw [tsum_mul_left]; unfold LocalH3.envelope; ring)
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy,norm_zero]; exact mul_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => by positivity))
  · rw [pow_two] at est
    exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hy)).mp est

theorem wiener_mixed (a b : State) :
    let m := fun k => bilinear a.val b.val k + bilinear b.val a.val k
    Summable (negativeRow m) ∧ (∑' k, negativeRow m k) ≤ wiener a.val*wiener b.val := by
  intro m
  have src (k : Lattice) : negativeRow m k ≤ LocalH3.envelope a.val b.val k := by
    have kn : 0 ≤ length k := norm_nonneg _
    by_cases z : length k = 0
    · simp only [negativeRow,z,inv_zero,zero_mul]
      exact tsum_nonneg (fun _ => by positivity)
    · have row := mul_le_mul_of_nonneg_left (paired_mode a b k) (inv_nonneg.mpr kn)
      change (length k)⁻¹*‖bilinear a.val b.val k+bilinear b.val a.val k‖ ≤ _
      simpa only [←mul_assoc,inv_mul_cancel₀ z,one_mul] using row
  have F := product_series a b
  have send : Summable (LocalH3.envelope a.val b.val) := F.1.prod
  have sum := Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg (m k))) src send
  exact ⟨sum,(sum.tsum_le_tsum src send).trans_eq F.2⟩

theorem wiener_self (a : State) :
    Summable (negativeRow (bilinear a.val a.val)) ∧
    (∑' k, negativeRow (bilinear a.val a.val) k) ≤ wiener a.val^2/2 := by
  have mixed := wiener_mixed a a
  let n := negativeRow (bilinear a.val a.val)
  have eq : negativeRow (fun k => bilinear a.val a.val k + bilinear a.val a.val k) = fun k => 2*n k := by
    funext k
    have dbl (x : CVec) : ‖x+x‖ = 2*‖x‖ := by rw [←two_smul ℝ,norm_smul]; norm_num
    simp only [negativeRow,n,dbl]; ring
  dsimp only at mixed
  rw [eq,tsum_mul_left] at mixed
  have sum : Summable n := by
    simpa only [←mul_assoc,show (1/2 : ℝ)*2=1 by norm_num,one_mul] using mixed.1.mul_left (1/2 : ℝ)
  exact ⟨sum,by change (∑' k, n k) ≤ _; nlinarith only [mixed.2]⟩

/-- No finite mask or shell restriction appears in the restart perturbation price. -/
theorem wiener_difference (f g : State) :
    let e := f.val-g.val
    let n := fun k => bilinear f.val f.val k-bilinear g.val g.val k
    Summable (negativeRow n) ∧
      (∑' k, negativeRow n k) ≤ wiener g.val*wiener e + wiener e^2/2 := by
  intro e n
  let d : State := ⟨e,SuccessorStrong.admissible_sub f.property.1 g.property.1,SuccessorStrong.regular_sub f.property.2 g.property.2⟩
  let m k := bilinear g.val e k + bilinear e g.val k
  have conv (x y : State) : converges x.val y.val :=
    convolution_converges (lower_order x.property.1.1 (by decide : 0 ≤ 5) x.property.2)
      (lower_order y.property.1.1 (by decide : 1 ≤ 5) y.property.2)
  have row (k : Lattice) : n k = m k + bilinear e e k := by
    have h := subtract_vector_fields g.val d.val (conv g g) (conv g d) (conv d g) (conv d d) k
    simpa only [d,e,add_sub_cancel] using h
  have cost (k : Lattice) : negativeRow n k ≤ negativeRow m k + negativeRow (bilinear e e) k := by
    simp only [negativeRow,row,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr (norm_nonneg _))
  obtain ⟨sm,hm⟩ := wiener_mixed g d
  obtain ⟨sd,hd⟩ := wiener_self d
  change Summable (negativeRow m) at sm
  change Summable (negativeRow (bilinear e e)) at sd
  have sum := Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg (n k))) cost (sm.add sd)
  refine ⟨sum,(sum.tsum_le_tsum cost (sm.add sd)).trans ?_⟩
  rw [sm.tsum_add sd]
  exact add_le_add hm hd

end
end Toromi.GlobalControl
