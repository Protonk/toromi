import Toromi.CollectiveResult

namespace Toromi.CollectiveTrial
open Sobolev PeriodicStability EndpointConversion FixedReceiver CollectiveShell SuccessorProcedure Set Finset
open scoped InnerProductSpace
noncomputable section

def J : Finset Lattice := {seat axis,-seat axis}
theorem closed (i : Lattice) : -i ∈ J ↔ i ∈ J := by simp [J,neg_eq_iff_eq_neg,or_comm]
theorem low_lengths (i : Lattice) (hi : i ∈ J) : length i ≤ 1 := by
  simp only [J,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> norm_num [seat,axis,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Matrix.cons_val_two]
theorem count : J.card = 2 := by decide +kernel

private def hil (a : State) := PeriodicL2.unweight (hilbert3 a)
private theorem hil_norm (a : State) : ‖hil a‖ = l2 a.val := PeriodicL2.unweight_norm a.property.1.1 (fun _ => rfl)
private theorem hil_diff (a b : State) : ‖hil a-hil b‖ = l2 (a.val-b.val) := by
  rw [hil,hil,←map_sub]
  apply PeriodicL2.unweight_norm (SuccessorStrong.admissible_sub a.property.1 b.property.1).1
  intro i
  change length i^3 • a.val i - length i^3 • b.val i = length i^3 • (a.val i-b.val i)
  rw [smul_sub]

private theorem mask_price (a : Coeffs) (s : squareSummable a) :
    l2 (low J a) ≤ l2 a ∧ l2 (high J a) ≤ l2 a := by
  have eq := split_squares J s
  constructor <;> apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  · exact eq ▸ le_add_of_nonneg_right (sq_nonneg _)
  · exact eq ▸ le_add_of_nonneg_left (sq_nonneg _)

def lowState (a : State) : State := ⟨low J a.val,low_legal J closed a.property.1,(regular_split J a.property.2).1⟩
def highState (a : State) : State := ⟨high J a.val,high_legal J closed a.property.1,(regular_split J a.property.2).2⟩

theorem masks_diff (a b : State) :
    l2 ((lowState a).val-(lowState b).val) ≤ l2 (a.val-b.val) ∧
    l2 ((highState a).val-(highState b).val) ≤ l2 (a.val-b.val) := by
  have s := NextReceiver.square_of_regular (SuccessorStrong.admissible_sub a.property.1 b.property.1)
    (SuccessorStrong.regular_sub a.property.2 b.property.2)
  have lo : (lowState a).val-(lowState b).val = low J (a.val-b.val) := by
    funext i; by_cases h : i ∈ J <;> simp [lowState,low,h]
  have hi : (highState a).val-(highState b).val = high J (a.val-b.val) := by
    funext i; by_cases h : i ∈ J <;> simp [highState,high,h]
  rw [lo,hi]
  exact mask_price _ s

theorem stationary (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 step) :
    l2 ((PeriodicIVP.flow.value (state b) s).val-(state b).val) ≤ 10*s := by
  let u := PeriodicIVP.flow.value (state b) s
  let V : State := ⟨field b s,legal b s,reg b 5 s⟩
  have ref : l2 (V.val-(state b).val) ≤ 9*s := by
    have hm (i : Lattice) : (s • OpeningPolynomial.row 3 (jet b)) i =
        weighted 3 (V.val-(state b).val) i := by
      change s • (length i^3 • coefficients (jet b) i) = length i^3 • ((coefficients (seed b) i + s • coefficients (jet b) i) - coefficients (seed b) i)
      rw [add_sub_cancel_left,smul_comm]
    have zero := (SuccessorStrong.admissible_sub V.property.1 (state b).property.1).1
    have un : ‖PeriodicL2.unweight (s • OpeningPolynomial.row 3 (jet b))‖ = l2 (V.val-(state b).val) := PeriodicL2.unweight_norm zero hm
    rw [←un,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have zj : coefficients (jet b) 0 = 0 := coefficients_zero _ _ (of_decide_eq_true (geometry b).2.2.2.2.2)
    rw [PeriodicL2.unweight_norm zj (fun _ => rfl),mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs.1
    have e := norm_table (jet b)
    rw [(initial_rows b).2.2.2.2.2] at e
    norm_num at e
    change l2 (coefficients (jet b)) ≤ 9
    nlinarith only [e,sq_nonneg (l2 (coefficients (jet b))-9)]
  have tri := dist_triangle (hil u) (hil V) (hil (state b))
  simp only [dist_eq_norm] at tri
  rw [hil_diff,hil_diff,hil_diff] at tri
  have price := add_le_add (motion b hs) ref
  have hs' : s ≤ 1/262144 := hs.2
  exact tri.trans (price.trans (by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs')]))

theorem table_masks (b : Bool) :
    (lowState (state b)).val = coefficients background ∧ (highState (state b)).val = coefficients (complement b) := by
  have bg (i : Lattice) (hi : i ∉ J) : coefficients background i = 0 := by
    apply coefficients_zero
    apply coeff_outside
    intro contra
    have h : (wave i) = axis.neg ∨ wave i = axis := by simpa [background,cosine] using contra
    apply hi
    rcases h with h|h
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg seat h)))
    · exact mem_insert.mpr (Or.inl (congrArg seat h))
  have co (i : Lattice) (hi : i ∈ J) : coefficients (complement b) i = 0 := by
    apply coefficients_zero
    simp only [J,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> cases b <;> decide +kernel
  constructor <;> funext i <;> by_cases hi : i ∈ J <;>
    simp [lowState,highState,low,high,state,seed,OpeningPolynomial.coeff_merge,hi,co,bg]

theorem initial_sizes (b : Bool) : l2 (lowState (state b)).val ≤ 71/100 ∧ l2 (highState (state b)).val = 1 := by
  rw [(table_masks b).1,(table_masks b).2]
  have e : Collision.hsq 0 background = 1/2 ∧ Collision.hsq 0 (complement b) = 1 := by cases b <;> decide +kernel
  have lo := norm_table background
  have hi := norm_table (complement b)
  rw [e.1] at lo; rw [e.2] at hi
  norm_num at lo hi
  constructor
  · nlinarith only [lo,sq_nonneg (l2 (coefficients background)-71/100)]
  · have pos : 0 ≤ l2 (coefficients (complement b)) := Real.sqrt_nonneg _
    rcases hi with h|h
    · exact h
    · linarith only [pos,h]

private theorem conv (x y : State) : converges x.val y.val :=
  convolution_converges (lower_order x.property.1.1 (by decide : 0 ≤ 5) x.property.2)
    (lower_order y.property.1.1 (by decide : 1 ≤ 5) y.property.2)

private theorem proj_sub (i : Lattice) (x y : CVec) : projection i (x-y) = projection i x-projection i y := by
  simp only [projection,inner_sub_right,sub_div,sub_smul]; abel

private theorem bleft (x y z : State) (i : Lattice) :
    bilinear (x.val-y.val) z.val i = bilinear x.val z.val i-bilinear y.val z.val i := by
  simp only [bilinear,←proj_sub,←(conv x z i).tsum_sub (conv y z i)]
  apply congrArg (projection i); apply tsum_congr; intro p
  simp only [advectTerm,Pi.sub_apply,inner_sub_right,mul_sub,sub_smul]
private theorem bright (x y z : State) (i : Lattice) :
    bilinear x.val (y.val-z.val) i = bilinear x.val y.val i-bilinear x.val z.val i := by
  simp only [bilinear,←proj_sub,←(conv x y i).tsum_sub (conv x z i)]
  apply congrArg (projection i); apply tsum_congr; intro p
  simp only [advectTerm,Pi.sub_apply,smul_sub]

theorem direct_source (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 step) :
    let u := PeriodicIVP.flow.value (state b) s
    ‖block (annulus 4) (mixed (low J u.val) (high J u.val))‖ ≤ 195*s := by
  intro u
  let a := state b
  let w := lowState u
  let v := highState u
  let w0 := lowState a
  let v0 := highState a
  let diff (x y : State) : State := ⟨x.val-y.val,SuccessorStrong.admissible_sub x.property.1 y.property.1,
    SuccessorStrong.regular_sub x.property.2 y.property.2⟩
  let Y (x y : Coeffs) := block (annulus 4) (mixed x y)
  have init : Y w0.val v0.val = 0 := by
    change block _ (mixed (lowState (state b)).val (highState (state b)).val) = 0
    rw [(table_masks b).1,(table_masks b).2]
    apply PiLp.ext; intro i
    have m := shell_modes (Sparse.merge (Sparse.B background (complement b)) (Sparse.B (complement b) background)) i.val
    rw [if_pos i.property,(receiving_rows b).2.2.1] at m
    simp only [OpeningPolynomial.coeff_merge,OpeningPolynomial.coeff_B,Pi.add_apply] at m
    exact m.symm.trans (coefficients_zero [] _ rfl)
  have d : Y w.val v.val - Y w0.val v0.val = Y (diff w w0).val v.val + Y w0.val (diff v v0).val := by
    apply PiLp.ext; intro i
    change _ - _ = (bilinear (w.val-w0.val) v.val i.val + bilinear v.val (w.val-w0.val) i.val) +
      (bilinear w0.val (v.val-v0.val) i.val + bilinear (v.val-v0.val) w0.val i.val)
    rw [bleft,bright,bright,bleft]
    change (_+_) - (_+_) = _
    abel
  have bound (x y : State) (supported : ∀ p ∉ J, x.val p = 0) :
      ‖Y x.val y.val‖ ≤ 8*Real.sqrt 2*l2 x.val*l2 y.val := by
    have t := mixed_patch (K := 4) (S := annulus 4) (fun _ hi => (mem_annulus.mp hi).2.le) (by norm_num)
      supported x.property.1 y.property.1 x.property.2 y.property.2
    simpa only [count,Nat.cast_ofNat,show 2*(4:ℝ)=8 by norm_num] using t
  have x1 := bound (diff w w0) v (fun p hp => by simp [diff,w,w0,lowState,low,hp])
  have x2 := bound w0 (diff v v0) (fun p hp => by simp [w0,lowState,low,hp])
  have wPrice := (masks_diff u a).1.trans (stationary b hs)
  have vPrice := (masks_diff u a).2.trans (stationary b hs)
  have vSize : l2 v.val ≤ 1+10*s := by
    have eq : hil v = hil v0+(hil v-hil v0) := by abel
    have h := norm_add_le (hil v0) (hil v-hil v0)
    rw [←eq,hil_norm,hil_norm,hil_diff,(initial_sizes b).2] at h
    exact h.trans (add_le_add le_rfl vPrice)
  have root : Real.sqrt 2 ≤ 99/70 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have first : 8*Real.sqrt 2*l2 (diff w w0).val*l2 v.val ≤ 8*(99/70)*(10*s)*(1+10*s) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left root (by norm_num)) wPrice (Real.sqrt_nonneg _) (by norm_num)) vSize
      (Real.sqrt_nonneg _) (by have := hs.1; positivity)
  have second : 8*Real.sqrt 2*l2 w0.val*l2 (diff v v0).val ≤ 8*(99/70)*(71/100)*(10*s) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left root (by norm_num)) (initial_sizes b).1 (Real.sqrt_nonneg _) (by norm_num))
      vPrice (Real.sqrt_nonneg _) (by norm_num)
  rw [init,sub_zero] at d
  change ‖Y w.val v.val‖ ≤ _
  rw [d]
  have t : s ≤ 1/262144 := hs.2
  exact (norm_add_le ..).trans ((add_le_add (x1.trans first) (x2.trans second)).trans
    (by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr t)]))

end
end Toromi.CollectiveTrial
