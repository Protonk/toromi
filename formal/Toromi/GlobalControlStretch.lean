import Toromi.GlobalControlStretchFourier
import Toromi.PeriodMean

namespace Toromi.GlobalControl
open Sobolev PeriodicStability SuccessorProcedure TorusSeries ObservablePairing StrainField Stretch Finset Set
open scoped InnerProductSpace
noncomputable section

private abbrev Axes := Fin 3 × Fin 3 × Fin 3
private def slot (u : State) (i j : Fin 3) (p : Lattice) := grad p (u.val p) i j

private def amplitude (a : State) (x : Lattice × Lattice) : ℂ :=
  (alignment (x.1+x.2) x.1 : ℝ) * -(-Complex.I * inner ℂ (freq x.2) (a.val x.1) * inner ℂ (a.val (x.1+x.2)) (a.val x.2))

private theorem amplitude_sum (u : State) : Summable (amplitude u) := by
  let P := profile 1 u.val
  let W := ∑' k, P k
  have s := all_profiles u 1 (by decide)
  have np (p : Lattice) : 0 ≤ P p := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have prod : Summable (fun x : Lattice × Lattice => P x.1*P x.2) := summable_mul_of_summable_norm s.norm s.norm
  apply Summable.of_norm_bounded (prod.mul_right W)
  rintro ⟨p,q⟩
  let k := p+q
  have fq : ‖freq q‖ = length q := by simp [freq,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,Complex.norm_intCast]
  have dot : |alignment k p| ≤ length k*length p := abs_real_inner_le_norm _ _
  have d1 := norm_inner_le_norm (𝕜 := ℂ) (freq q) (u.val p)
  have d2 := norm_inner_le_norm (𝕜 := ℂ) (u.val k) (u.val q)
  rw [fq] at d1
  change ‖((alignment k p:ℝ):ℂ) * -(-Complex.I * _ * _)‖ ≤ _
  simp only [norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,one_mul,Real.norm_eq_abs]
  apply (mul_le_mul dot (mul_le_mul d1 d2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  calc _ = P p*P q*P k := by simp only [P,profile,pow_one]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (s.le_tsum k (fun j _ => np j)) (mul_nonneg (np _) (np _))

private theorem axes (f : Axes → ℂ) :
    (∑ z ∈ (univ : Finset Axes), f z) = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, f (i,j,l) := by
  simp only [Fintype.sum_prod_type]

private theorem symbol_contraction (u : State) (p q : Lattice) :
    (∑ z ∈ (univ : Finset Axes), slot u z.2.2 z.2.1 p * slot u z.1 z.2.2 q * slot u z.1 z.2.1 (-p-q)) =
      amplitude u (p,q) := by
  let k := p+q
  have neg : -p-q = -k := by dsimp [k]; abel
  have zn : vector (-k) = -vector k := by ext j; fin_cases j <;> simp [vector]
  have real (i : Fin 3) : u.val (-k) i = star (u.val k i) := by rw [u.property.1.2.1]; rfl
  have dot : ((alignment k p : ℝ):ℂ) = ∑ j, (vector k j:ℂ)*(vector p j:ℂ) := by
    simp [alignment,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  have transport : inner ℂ (freq q) (u.val p) = ∑ l, (vector q l:ℂ)*(u.val p l) := by
    simp [freq,vector,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,mul_comm]
  have vel : inner ℂ (u.val k) (u.val q) = ∑ i, (u.val q i)*star (u.val k i) := by
    simp [PiLp.inner_apply,RCLike.inner_apply]
  rw [axes]
  change _ = ((alignment k p:ℝ):ℂ) * -(-Complex.I * inner ℂ (freq q) (u.val p) * inner ℂ (u.val k) (u.val q))
  rw [dot,transport,vel]
  simp only [slot,grad,symbol,neg,zn,PiLp.neg_apply,Complex.ofReal_neg,real]
  have imag : Complex.I * Complex.I * (-Complex.I) = Complex.I := by rw [←sq,Complex.I_sq]; ring
  have entry (i j l : Fin 3) :
      (Complex.I*(vector p j:ℂ)*u.val p l)*(Complex.I*(vector q l:ℂ)*u.val q i)*
        (Complex.I*(-(vector k j:ℂ))*star (u.val k i)) =
      (u.val q i*star (u.val k i))*((vector k j:ℂ)*(vector p j:ℂ))*((vector q l:ℂ)*u.val p l)*Complex.I := by
    linear_combination ((vector p j:ℂ)*u.val p l*(vector q l:ℂ)*u.val q i*(vector k j:ℂ)*star (u.val k i))*imag
  simp_rw [entry]
  simp only [Fin.sum_univ_three]
  ring

/-- The complete nonlinear Fourier contraction is the negative normalized
spatial cubic of the velocity gradient. -/
theorem spatial_stretch (u : State) :
    mean (fun x => cubicGradient (gradient u.val x)) = -(∑' x, production u x) := by
  let A (z : Axes) := slot u z.2.2 z.2.1
  let B (z : Axes) := slot u z.1 z.2.2
  let C (z : Axes) := slot u z.1 z.2.1
  have sg (i j : Fin 3) : Summable (fun k => ‖slot u i j k‖) := first u.val j i (all_profiles u 1 (by decide))
  have t := PeriodMean.triple_sum (univ : Finset Axes) A B C (fun _ _ => sg ..) (fun _ _ => sg ..) (fun _ _ => sg ..)
  have synth (x : Point) : cubicGradient (gradient u.val x) =
      ∑ z ∈ (univ : Finset Axes), series (A z) x * series (B z) x * series (C z) x := by
    rw [axes,cubicGradient]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _
    change _ = gradient u.val x l j * gradient u.val x i l * gradient u.val x i j
    ring
  have a := amplitude_sum u
  have c (x : Lattice × Lattice) : (amplitude u x).re = -production u x := by
    simp [amplitude,production,entry,work]
    ring
  simp_rw [synth,t]
  change (∑' p, ∑' q, ∑ z ∈ (univ : Finset Axes), slot u z.2.2 z.2.1 p * slot u z.1 z.2.2 q * slot u z.1 z.2.1 (-p-q)).re = _
  simp_rw [symbol_contraction]
  rw [←a.tsum_prod,Complex.re_tsum a]
  simp_rw [c,tsum_neg]

theorem enstrophy_stretch (a : State) {s : ℝ} (hs : 0 ≤ s) (live : before (PeriodicIVP.flow.limit a) s) :
    ∃ d, HasDerivWithinAt (fun t => sizeAt 1 (PeriodicIVP.flow.value a t).val^2) d (Ici s) s ∧
      d/2 = -(sizeAt 2 (PeriodicIVP.flow.value a s).val)^2 -
        mean (fun x => cubicGradient (gradient (PeriodicIVP.flow.value a s).val x)) := by
  obtain ⟨d,der,eq⟩ := enstrophy_fourier a hs live
  exact ⟨d,der,by rw [spatial_stretch,sub_neg_eq_add]; exact eq⟩

end
end Toromi.GlobalControl
