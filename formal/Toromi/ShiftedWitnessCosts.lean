import Toromi.ShiftedWitnessReference

namespace Toromi.NextWitness.Shifted
open Sobolev PeriodicStability EndpointConversion CubicData CubicReference
open OpeningPolynomial (row unweight_row coeff_lap)
open SuccessorBudget FixedReceiver PeriodicL2 Set
noncomputable section

private theorem norm_zero_order {u : Coeffs} (h : Hilbert)
    (mode : ∀ k, h k = PeriodicStability.weighted 0 u k) : ‖h‖ = l2 u := by
  have eq : profile 0 u = fun k => ‖u k‖ := by funext k; simp [profile]
  simpa only [sizeAt,eq,l2] using weighted_norm h mode

theorem perturbation_sizes (b : Bool) :
    l2 (coefficients (correction b))^2 = 17/1024 ∧
    l2 (coefficients (Toromi.laplacian 1 (correction b)))^2 = 585/64 ∧
    (∑' k, profile 1 (coefficients (correction b)) k) ≤ 3 := by
  obtain ⟨_,_,_,_,hD,hLap,hGrad⟩ := correction_geometry b
  have square (p : Poly) : l2 (coefficients p)^2 = (Collision.hsq 0 p:ℝ) := by
    have eq : profile 0 (coefficients p) = fun k => ‖coefficients p k‖ := by funext k; simp [profile]
    simpa only [l2,eq] using finite_norm_sq 0 p
  refine ⟨?_,?_,?_⟩
  · rw [square,hD]; norm_num
  · rw [square,hLap]; norm_num
  · exact (fourier_majorant 1 _).2.trans (by exact_mod_cast hGrad)

theorem size (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 endTime) : l2 (field b t) ≤ 3/2 := by
  rw [←norm_zero_order _ (modes b 0 t),curve]
  apply (norm_add_le ..).trans
  rw [norm_zero_order _ (reference_mode 0 t),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ tau^4 by positivity),norm_zero_order (row 0 _) (fun _ => rfl)]
  have d : l2 (coefficients (correction b)) ≤ 1/6 := by
    nlinarith only [(perturbation_sizes b).1,sq_nonneg (l2 (coefficients (correction b))-1/6)]
  calc _ ≤ (5/4) + tau^4*(1/6) := add_le_add (reference_size ht) (mul_le_mul_of_nonneg_left d (by positivity))
       _ ≤ _ := by norm_num [tau]

theorem gradient (b : Bool) {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    Summable (profile 1 (field b t)) ∧ (∑' k, profile 1 (field b t) k) ≤ 6 := by
  let D := coefficients (correction b)
  have hV := CubicReference.gradient ht
  have hD : Summable (profile 1 D) := (fourier_majorant 1 (correction b)).1
  let g k := profile 1 (ref t) k + tau^4*profile 1 D k
  have sg : Summable g := hV.1.add (hD.mul_left (tau^4))
  have price (k : Lattice) : profile 1 (field b t) k ≤ g k := by
    have cost := norm_add_le (ref t k) (tau^4 • D k)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tau^4 by positivity)] at cost
    apply (mul_le_mul_of_nonneg_left cost (pow_nonneg (norm_nonneg _) 1)).trans_eq
    dsimp only [g,profile,length]; ring
  have sumw := Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) price sg
  refine ⟨sumw,(sumw.tsum_le_tsum price sg).trans ?_⟩
  rw [show (∑' k,g k) = (∑' k,profile 1 (ref t) k)+tau^4*(∑' k,profile 1 D k) by
    simp only [g,hV.1.tsum_add (hD.mul_left (tau^4)),tsum_mul_left]]
  exact (add_le_add hV.2 (mul_le_mul_of_nonneg_left (perturbation_sizes b).2.2 (by positivity))).trans (by norm_num [tau])

private theorem row_budget (b side : Bool) (j : Fin 4) :
    ‖unweight (row 3 (orderedCross b side (jet j.val)))‖ ≤
      if j.val = 0 then (if side then (3/5 : ℝ) else 3) else 100 := by
  apply (unweight_row _).trans
  have h := (Rat.cast_le (K := ℝ)).mpr (cross_budget b side j)
  split_ifs at * <;> norm_num at h ⊢ <;> exact h

/-- Both full mixed products are bounded on the same real-time cubic. -/
theorem cross_cost (b side : Bool) {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    ‖unweight (crossRow b side t)‖ ≤ if side then (5/6:ℝ) else 3*(5/4) := by
  let w (j : ℕ) := unweight (row 3 (orderedCross b side (jet j)))
  have h0 : ‖w 0‖ ≤ if side then (3/5 : ℝ) else 3 := row_budget b side 0
  have h1 : ‖w 1‖ ≤ 100 := row_budget b side 1
  have h2 : ‖w 2‖ ≤ 100 := row_budget b side 2
  have h3 : ‖w 3‖ ≤ 100 := row_budget b side 3
  simp only [crossRow,jetEval,polynomial,map_add,map_smul]
  change ‖w 0 + t • w 1 + t^2 • w 2 + t^3 • w 3‖ ≤ _
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_add_le ..) le_rfl) le_rfl).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (pow_nonneg ht.1 _)]
  have small := ht.2.trans end_small
  have x := mul_le_mul_of_nonneg_left h1 ht.1
  have y := mul_le_mul_of_nonneg_left h2 (pow_nonneg ht.1 2)
  have z := mul_le_mul_of_nonneg_left h3 (pow_nonneg ht.1 3)
  have small2 := pow_le_pow_left₀ ht.1 small 2
  have small3 := pow_le_pow_left₀ ht.1 small 3
  cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at h0 ⊢ <;>
    linarith only [h0,x,y,z,small,small2,small3]

/-- Residual after all ordered products on every Fourier key have been included. -/
theorem residual_bound (b : Bool) {t : ℝ} (ht : t ∈ Icc tau endTime) :
    ‖unweight (residue b t)‖ ≤ 107*t^3 := by
  have t0 : 0 ≤ t := (show 0 ≤ tau by norm_num [tau]).trans ht.1
  have time : t ∈ Icc 0 endTime := ⟨t0,ht.2⟩
  let L := Toromi.laplacian 1 (correction b)
  have zero : coefficients L 0 = 0 := by
    simp [L,coeff_lap,PeriodicStability.laplacian,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  have normLap : ‖unweight (row 3 L)‖ = l2 (coefficients L) := unweight_norm zero (fun _ => rfl)
  have hLap : ‖unweight (row 3 L)‖ ≤ 4 := by
    rw [normLap]
    have sq := (perturbation_sizes b).2.1
    change l2 (coefficients L)^2 = _ at sq
    nlinarith only [sq,sq_nonneg (l2 (coefficients L)-4)]
  have bound : ‖unweight (row 3 L) + unweight (crossRow b true t) + unweight (crossRow b false t)‖ ≤ 9 := by
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_add_le ..) le_rfl).trans
    have left : ‖unweight (crossRow b true t)‖ ≤ 5/6 := cross_cost b true time
    have right : ‖unweight (crossRow b false t)‖ ≤ 3*(5/4) := cross_cost b false time
    linarith only [hLap,left,right]
  simp only [residue,map_sub,map_smul,map_add]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tau^4 by positivity)]
  apply (add_le_add (NextEstimates.residual_bound time) (mul_le_mul_of_nonneg_left bound (by positivity))).trans
  have a := pow_le_pow_left₀ (show 0 ≤ tau by norm_num [tau]) ht.1 3
  have q : tau^4*9 ≤ tau^3 := by norm_num [tau]
  linarith only [a,q]

end
end Toromi.NextWitness.Shifted
