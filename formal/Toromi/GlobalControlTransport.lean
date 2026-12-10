import Toromi.GlobalControlComparison
import Toromi.OpeningWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Toromi.GlobalControl
open Finset Sobolev PeriodicStability SuccessorProcedure Set
open scoped InnerProductSpace
noncomputable section

def wiener (f : Coeffs) := ∑' k, ‖f k‖

private theorem young_series (a b c : Lattice → ℝ)
    (a0 : ∀ k, 0≤a k) (b0 : ∀ k,0≤b k) (c0 : ∀ k,0≤c k)
    (ha : Summable (fun k => a k^2)) (hb : Summable b) (hc : Summable (fun k => c k^2)) :
    let F := fun x : Lattice × Lattice => a x.1*b x.2*c (x.1+x.2)
    Summable F ∧ (∑' x, F x) ≤ totalSize a*(∑' k, b k)*totalSize c := by
  let F (x : Lattice × Lattice) := a x.1*b x.2*c (x.1+x.2)
  have nn (x : Lattice × Lattice) : 0≤F x := mul_nonneg (mul_nonneg (a0 _) (b0 _)) (c0 _)
  have bound (S : Finset (Lattice × Lattice)) : (∑ x ∈ S, F x) ≤ totalSize a*(∑' k, b k)*totalSize c := by
    let P := S.image Prod.fst
    let Q := S.image Prod.snd
    let K := (P ×ˢ Q).image (fun x => x.1+x.2)
    have sub : S ⊆ P ×ˢ Q := fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    have incl : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ K := fun p hp q hq => Finset.mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
    apply (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nn x)).trans
    rw [sum_product]
    apply (young P Q K incl a b c (fun k _ => b0 k)).trans
    exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt (ha.sum_le_tsum P (fun _ _ => sq_nonneg _)))
        (hb.sum_le_tsum Q (fun k _ => b0 k)) (sum_nonneg (fun k _ => b0 k)) (Real.sqrt_nonneg _))
      (Real.sqrt_le_sqrt (hc.sum_le_tsum K (fun _ _ => sq_nonneg _))) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg b0))
  exact ⟨summable_of_sum_le nn bound,Real.tsum_le_of_sum_le nn bound⟩

/-- With one derivative moved onto the test, the complete H³ work costs
8 W₀ H³ H⁴. The finite Young inequality is applied to both input orderings. -/
theorem transport {u : Coeffs} (legal : admissible u) (reg : regular 5 u) :
    workSum u u u ≤ 8*wiener u*sizeAt 3 u*sizeAt 4 u := by
  let A := profile 3 u
  let B (k : Lattice) := ‖u k‖
  let C := profile 4 u
  let F (v : Lattice × Lattice) := A v.1*B v.2*C (v.1+v.2)
  have a0 (k : Lattice) (n : ℕ) : 0 ≤ profile n u k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have eqB : profile 0 u = B := by funext k; simp [B,profile]
  have bsum : Summable B := eqB ▸ (OpeningWeight.sobolev_fourier 0 u legal.1 (lower_order legal.1 (by decide) reg)).1
  obtain ⟨ss,bs⟩ := young_series A B C (fun k => a0 k 3) (fun _ => norm_nonneg _) (fun k => a0 k 4)
    (lower_order legal.1 (by decide : 3 ≤ 5) reg) bsum (lower_order legal.1 (by decide : 4 ≤ 5) reg)
  change Summable F at ss
  let swap := Equiv.prodComm Lattice Lattice
  have ss' : Summable (fun v => F (swap v)) := swap.summable_iff.mpr ss
  have pbound (v : Lattice × Lattice) : term u u u v ≤ 4*(F v + F (swap v)) := by
    obtain ⟨p,q⟩ := v
    have freq' : freq (p+q) = freq p+freq q := by ext i; fin_cases i <;> simp [freq]
    have vadd : vector (p+q) = vector p+vector q := by ext i; fin_cases i <;> simp [vector]
    have tri : length (p+q) ≤ length p+length q := by simpa only [length,vadd] using norm_add_le (vector p) (vector q)
    have pw := product_weight (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) tri
    have act : work q (u p) (u q) (u (p+q)) = work (p+q) (u p) (u q) (u (p+q)) := by
      simp only [work,freq',inner_add_left,legal.2.2,zero_add]
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (work_bound (p+q) (u p) (u q) (u (p+q))))
      (pow_nonneg (norm_nonneg (vector (p+q))) 6)
    change length (p+q)^6*work q (u p) (u q) (u (p+q)) ≤ _
    rw [act]
    apply h.trans
    have aux := mul_le_mul_of_nonneg_right pw (show 0 ≤ length (p+q)^4*‖u p‖*‖u q‖*‖u (p+q)‖ by
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
    simp only [F,A,B,C,profile,swap,Equiv.prodComm_apply,Prod.swap_prod_mk,add_comm q p]
    dsimp only [length] at aux ⊢
    nlinarith only [aux]
  have us := (product_work u u u legal.1 legal.1 (lower_order legal.1 (by decide) reg)
    (lower_order legal.1 (by decide) reg) (lower_order legal.1 (by decide) reg)).1
  have up := us.tsum_le_tsum pbound ((ss.add ss').mul_left 4)
  rw [tsum_mul_left,(ss.tsum_add ss'),swap.tsum_eq] at up
  change (∑' x, F x) ≤ sizeAt 3 u*wiener u*sizeAt 4 u at bs
  change workSum u u u ≤ _ at up
  linarith only [up,bs]

/-- The nonlinear and viscous terms are paired with the very same H³ velocity
at an attained time of the strong equation. -/
theorem transport_derivative {u : ℝ → Coeffs} {U : ℝ → Hilbert} {s : ℝ}
    (d : SuccessorStrong.ExactAt u U s) :
    ∃ m, HasDerivWithinAt (fun s => ‖U s‖^2) m (Ici s) s ∧
      m ≤ 64*(wiener (u s))^2*‖U s‖^2 := by
  let f := u s
  have reg (n : ℕ) (hn : n≤5) : regular n f := lower_order d.legal.1 hn d.spatial
  let N := pack 3 (bilinear f f) (bilinear_regular d.legal.1 d.legal.1 (reg 3 (by decide)) (reg 4 (by decide)))
  let L := d.du - N
  have lm (k : Lattice) : L k = (-(length k)^2 : ℝ) • U s k := by
    change d.du k-weighted 3 (bilinear f f) k = _
    rw [d.equation,d.mode]
    simp [f,vectorField,weighted,PeriodicStability.laplacian,smul_add,smul_comm (length k^3)]
  have diss : (inner ℂ (U s) L).re = -(sizeAt 4 f)^2 := by
    change (∑' k, inner ℂ (U s k) (L k)).re = _
    rw [Complex.re_tsum (lp.summable_inner (U s) L)]
    change _ = -(Real.sqrt (∑' k,profile 4 f k^2))^2
    rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _)),←tsum_neg]
    apply tsum_congr
    intro k
    rw [lm]
    change (inner ℂ (U s k) (((-(length k)^2 : ℝ) : ℂ) • U s k)).re = _
    have self : (inner ℂ (U s k) (U s k)).re = ‖U s k‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (U s k)
    rw [inner_smul_right,Complex.re_ofReal_mul,self,d.mode,norm_weighted]
    simp only [f,profile]
    ring
  have prod := projected_work f f f d.legal.1 d.legal.1 d.legal.2.2 (reg 3 (by decide))
    (reg 4 (by decide)) (reg 3 (by decide)) (convolution_converges (reg 0 (by decide)) (reg 1 (by decide)))
    (U s) N d.mode (fun _ => rfl)
  have full : d.du = L+N := (sub_add_cancel ..).symm
  have work := transport d.legal d.spatial
  have id := weighted_norm (U s) d.mode
  change ‖U s‖=sizeAt 3 f at id
  change workSum f f f ≤ _ at work
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  refine ⟨_,d.right.norm_sq,?_⟩
  change 2*(inner ℂ (U s) d.du).re ≤ _
  rw [full,inner_add_right,Complex.add_re,diss,prod,id]
  nlinarith only [work,sq_nonneg (sizeAt 4 f-8*wiener f*sizeAt 3 f)]

/-- A uniform integrated W₀² budget on attained prefixes suffices for the
existing periodic maximal IVP, with no uniform H⁵ or analytic radius input. -/
theorem global_of_wiener (v : State) {B : ℝ}
    (budget : ∀ t, 0 ≤ t → before (PeriodicIVP.flow.limit v) t →
      (∫ s in 0..t, (wiener (PeriodicIVP.flow.value v s).val)^2) ≤ B) :
    PeriodicIVP.flow.limit v = none := by
  let f (t : ℝ) := (PeriodicIVP.flow.value v t).val
  let U (t : ℝ) := hilbert3 (PeriodicIVP.flow.value v t)
  let W (t : ℝ) := (wiener (f t))^2
  let H (t : ℝ) := ‖U t‖^2
  apply global_of_h3_bound (C := Real.sqrt (H 0*Real.exp (64*B)))
  intro t t0 live
  have cont : ContinuousOn H (Icc 0 t) := (PeriodicIVP.flow.continuous3 v t t0 live).norm.pow 2
  have cW : ContinuousOn W (Icc 0 t) := by
    have cap := (OpeningWeight.capped_path PeriodicIVP.flow v 0 t0 live).pow 2
    apply cap.congr
    intro r hr
    simp only [OpeningWeight.amount,OpeningWeight.weightedRow,OpeningWeight.cap,
      Nat.min_zero,pow_zero,one_mul,Pi.pow_apply,W,wiener,f]
  let G := IccExtend t0 (fun r : Icc 0 t => W r)
  have cg : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cW).Icc_extend'
  have agree (r : ℝ) (hr : r ∈ Icc 0 t) : G r = W r := IccExtend_of_mem t0 _ hr
  let A (r : ℝ) := ∫ x in 0..r, G x
  have ad (r : ℝ) : HasDerivAt A (G r) r := intervalIntegral.integral_hasDerivAt_right
    (cg.intervalIntegrable 0 r) cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have hA : A t ≤ B := by
    have q : A t = ∫ x in 0..t, W x := intervalIntegral.integral_congr (by
      rw [uIcc_of_le t0]; exact fun r hr => agree r hr)
    exact q.trans_le (budget t t0 live)
  have each (r : ℝ) (hr : r ∈ Ico 0 t) := transport_derivative
    (PeriodicIVP.flow.equation v r hr.1 (fun m hm => hr.2.trans (live m hm)))
  choose d hd bd using each
  let slope (r : ℝ) := if h : r ∈ Ico 0 t then d r h else 0
  have h := h3_paid (H := H) (A := A) (W := W) (D := slope) t0 cont
    ((continuous_iff_continuousAt.mpr (fun r => (ad r).continuousAt)).continuousOn)
    (by simp [A]) (sq_nonneg _) hA
    (fun r hr => by simpa only [H,U,slope,dif_pos hr] using hd r hr)
    (fun r hr => by rw [←agree r ⟨hr.1,hr.2.le⟩]; exact (ad r).hasDerivWithinAt)
    (fun r hr => by simpa only [H,U,W,f,slope,dif_pos hr] using bd r hr)
  exact (Real.le_sqrt (norm_nonneg _) (by dsimp [H]; positivity)).mpr h

end
end Toromi.GlobalControl
