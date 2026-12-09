import Toromi.MildRestart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Toromi.H5Translation
open Sobolev PeriodicStability MildState TimeDuhamel MildRestart Complex Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def coordinate (j : Fin 3) (k : Lattice) : ℝ := vector k j
def character (j : Fin 3) (h : ℝ) (k : Lattice) := Complex.exp (I * (h * coordinate j k : ℝ))

theorem character_norm (j : Fin 3) (h : ℝ) (k : Lattice) : ‖character j h k‖ = 1 :=
  norm_exp_I_mul_ofReal _

private theorem coordinate_sub (j : Fin 3) (k p : Lattice) :
    coordinate j (k-p) = coordinate j k - coordinate j p := by
  fin_cases j <;> simp [coordinate,vector]

private theorem character_neg (j : Fin 3) (h : ℝ) (k : Lattice) :
    character j h (-k) = star (character j h k) := by
  have n : coordinate j (-k) = -coordinate j k := by fin_cases j <;> simp [coordinate,vector]
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [←Complex.exp_conj]
  congr 1
  simp [n]

private theorem route (j : Fin 3) (h : ℝ) (k p : Lattice) :
    character j h p * character j h (k-p) = character j h k := by
  unfold character
  rw [←Complex.exp_add, coordinate_sub]
  congr 1
  push_cast
  ring

def translateCoeffs (j : Fin 3) (h : ℝ) (a : Coeffs) (k : Lattice) := character j h k • a k

theorem product_covariant (j : Fin 3) (h : ℝ) (a b : Coeffs) (k : Lattice) :
    bilinear (translateCoeffs j h a) (translateCoeffs j h b) k =
    character j h k • bilinear a b k := by
  have one (p) : advectTerm (translateCoeffs j h a) (translateCoeffs j h b) k p =
      character j h k • advectTerm a b k p := by
    simp only [advectTerm,translateCoeffs,inner_smul_right,smul_smul]
    congr 1
    linear_combination (-I * inner ℂ (freq (k-p)) (a p)) * (route j h k p)
  unfold bilinear
  simp_rw [one,tsum_const_smul'']
  unfold projection
  rw [inner_smul_right,smul_sub,smul_smul]
  congr 2
  ring

private theorem translate_legal (j : Fin 3) (h : ℝ) {a : Coeffs} (ok : admissible a) :
    admissible (translateCoeffs j h a) := by
  refine ⟨by simp [translateCoeffs,ok.1],?_,?_⟩
  · intro k
    rw [translateCoeffs,translateCoeffs, character_neg, ok.2.1]
    ext i
    simp [conjVec]
  · intro k
    rw [translateCoeffs,inner_smul_right,ok.2.2,mul_zero]

def translateH (j : Fin 3) (h : ℝ) : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => character j h k • ContinuousLinearMap.id ℝ CVec) zero_le_one
    (fun k => (norm_smul_le ..).trans (by rw [character_norm,one_mul]; exact ContinuousLinearMap.norm_id_le))

def translate (j : Fin 3) (h : ℝ) : State →L[ℝ] State :=
  ((translateH j h).comp MildState.space.subtypeL).codRestrict MildState.space (fun x => translate_legal j h x.property)

theorem translate_apply (j : Fin 3) (h : ℝ) (x : State) (k : Lattice) :
    ((translate j h x : State) : Hilbert) k = character j h k • (x:Hilbert) k := rfl

theorem translate_bound (j : Fin 3) (h : ℝ) (x : State) : ‖translate j h x‖ ≤ ‖x‖ := by
  have n : ‖translateH j h‖ ≤ 1 := lp.norm_mapCLM_le ..
  change ‖translateH j h (x : Hilbert)‖ ≤ ‖(x : Hilbert)‖
  simpa only [one_mul] using (translateH j h).le_of_opNorm_le n (x : Hilbert)

theorem raw_translate (j : Fin 3) (h : ℝ) (x : State) :
    raw (translate j h x) = translateCoeffs j h (raw x) := by
  funext k
  simp only [raw,translate_apply,translateCoeffs,smul_comm ((length k^3)⁻¹) (character j h k)]

theorem product_translate (j : Fin 3) (h : ℝ) (x y : State) :
    product (translate j h x) (translate j h y) = translate j h (product x y) := by
  apply Subtype.ext
  apply lp.ext
  funext k
  change length k^2 • bilinear (raw (translate j h x)) (raw (translate j h y)) k =
    character j h k • (length k^2 • bilinear (raw x) (raw y) k)
  rw [raw_translate,raw_translate,product_covariant,smul_comm]

/-- The derivative multipliers of a coordinate shift act on the full signed lattice. -/
def difference (j : Fin 3) (h : ℝ) (x : State) := translate j h x - x

theorem difference_mode (j : Fin 3) (h : ℝ) (x : State) (k : Lattice) :
    ((difference j h x : State) : Hilbert) k = (character j h k - 1) • (x:Hilbert) k := by
  rw [sub_smul,one_smul]
  rfl

theorem character_difference (j : Fin 3) (h : ℝ) (k : Lattice) :
    ‖character j h k-1‖ ≤ |h| * length k := by
  have q : |coordinate j k| ≤ length k := PiLp.norm_apply_le (vector k) j
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := h*coordinate j k)).trans
    (by rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left q (abs_nonneg _))

theorem difference_sq_mode (j : Fin 3) (h : ℝ) (x : State) (k : Lattice) :
    ((difference j h (difference j h x) : State) : Hilbert) k =
      (character j h k-1)^2 • (x:Hilbert) k := by
  rw [difference_mode,difference_mode,smul_smul,sq]


def path {T : ℝ} (j : Fin 3) (h : ℝ) (u : Path State T) : Path State T :=
  ⟨fun t => translate j h (u t), (translate j h).continuous.comp u.continuous⟩

theorem path_bound {T : ℝ} (j : Fin 3) (h : ℝ) (u : Path State T) : ‖path j h u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun t => (translate_bound j h _).trans (u.norm_coe_le_norm t))

private theorem path_sub {T : ℝ} (j : Fin 3) (h : ℝ) (u v : Path State T) :
    path j h (u-v) = path j h u - path j h v := ContinuousMap.ext (fun t => (translate j h).map_sub (u t) (v t))

private theorem path_add {T : ℝ} (j : Fin 3) (h : ℝ) (u v : Path State T) :
    path j h (u+v) = path j h u + path j h v := ContinuousMap.ext (fun t => (translate j h).map_add (u t) (v t))

private theorem kernel_translate (j : Fin 3) (h t : ℝ) (x y : State) :
    translate j h (kernel.eval t x y) = kernel.eval t (translate j h x) (translate j h y) := by
  change translate j h (gainState t (product x y)) = gainState t (product (translate j h x) (translate j h y))
  rw [product_translate]
  apply ext_modes
  intro k
  exact smul_comm (character j h k) (LocalH3.gainFactor t k) ((product x y : Hilbert) k)

theorem path_product {T : ℝ} (hT : 0 ≤ T) (j : Fin 3) (h : ℝ) (u v : Path State T) :
    path j h (integrate hT kernel u v) = integrate hT kernel (path j h u) (path j h v) := by
  apply ContinuousMap.ext
  intro t
  change translate j h (∫ z in (0:ℝ)..1, integrand hT kernel u v t z) = _
  rw [← (translate j h).intervalIntegral_comp_comm (integrable hT kernel u v t)]
  change (∫ z in (0:ℝ)..1, _) = ∫ z in (0:ℝ)..1, integrand hT kernel (path j h u) (path j h v) t z
  apply intervalIntegral.integral_congr
  intro z _
  simp only [integrand,map_smul,kernel_translate,path,ContinuousMap.coe_mk]

private theorem path_free (j : Fin 3) (h T : ℝ) (a : State) :
    path j h (free a T) = free (translate j h a) T := by
  apply ContinuousMap.ext
  intro t
  apply ext_modes
  intro k
  change character j h k • (LocalH3.heatFactor (t:ℝ) k • (a:Hilbert) k) =
    LocalH3.heatFactor (t:ℝ) k • (character j h k • (a:Hilbert) k)
  exact smul_comm ..

private theorem free_sub (T : ℝ) (a b : State) : free (a-b) T = free a T-free b T := by
  apply ContinuousMap.ext
  intro t
  apply ext_modes
  intro k
  exact smul_sub (LocalH3.heatFactor (t:ℝ) k) ((a:Hilbert) k) ((b:Hilbert) k)

private theorem sub_left {T : ℝ} (hT : 0 ≤ T) (u v w : Path State T) :
    integrate hT kernel (u-v) w = integrate hT kernel u w - integrate hT kernel v w := by
  apply ContinuousMap.ext
  intro t
  change (∫ z in (0:ℝ)..1, integrand hT kernel (u-v) w t z) =
    (∫ z in (0:ℝ)..1, integrand hT kernel u w t z) - ∫ z in (0:ℝ)..1, integrand hT kernel v w t z
  rw [← intervalIntegral.integral_sub (integrable hT kernel u w t) (integrable hT kernel v w t)]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [integrand,ContinuousMap.sub_apply,←smul_sub]
  congr 1
  change gainState _ (product (_-_) _) = gainState _ _-gainState _ _
  rw [bounded_product.map_sub_left]
  exact Subtype.ext (map_sub _ _ _)

private theorem sub_right {T : ℝ} (hT : 0 ≤ T) (u v w : Path State T) :
    integrate hT kernel u (v-w) = integrate hT kernel u v - integrate hT kernel u w := by
  apply ContinuousMap.ext
  intro t
  change (∫ z in (0:ℝ)..1, integrand hT kernel u (v-w) t z) =
    (∫ z in (0:ℝ)..1, integrand hT kernel u v t z) - ∫ z in (0:ℝ)..1, integrand hT kernel u w t z
  rw [← intervalIntegral.integral_sub (integrable hT kernel u v t) (integrable hT kernel u w t)]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [integrand,ContinuousMap.sub_apply,←smul_sub]
  congr 1
  change gainState _ (product _ (_-_)) = gainState _ _-gainState _ _
  rw [bounded_product.map_sub_right]
  exact Subtype.ext (map_sub _ _ _)

/-- Subtract the mild equation only after shifting both of its ordered inputs. -/
private theorem first_equation {T : ℝ} (hT : 0 ≤ T) (j : Fin 3) (h : ℝ)
    {a : State} {u : Path State T} (mild : u = free a T + integrate hT kernel u u) :
    path j h u - u = free (difference j h a) T +
      (integrate hT kernel (path j h u-u) (path j h u) + integrate hT kernel u (path j h u-u)) := by
  rw [sub_left,sub_right,difference,free_sub,←path_free,←path_product]
  have shifted := congrArg (path j h) mild
  rw [path_add] at shifted
  abel_nf at shifted mild ⊢
  abel_nf
  linear_combination (norm := abel) shifted - mild

private theorem second_equation {T : ℝ} (hT : 0 ≤ T) (j : Fin 3) (h : ℝ)
    {a : State} {u : Path State T} (mild : u = free a T + integrate hT kernel u u) :
    let w := path j h u-u
    let z := path j h w-w
    z = free (difference j h (difference j h a)) T +
      ((integrate hT kernel z (path j h (path j h u)) + integrate hT kernel u z) +
        (integrate hT kernel w (path j h w) + integrate hT kernel w (path j h w))) := by
  let w := path j h u - u
  let p := path (T := T) j h
  let Q := integrate hT kernel
  let f := free (difference j h a) T
  have one : w = f + (Q w (p u)+Q u w) := first_equation hT j h mild
  have shifted := congrArg p one
  change p w = path j h (_+_) at shifted
  rw [path_add,path_add,path_product,path_product] at shifted
  change p w - w = _ at ⊢
  change p w = p f + (Q (p w) (p (p u))+Q (p u) (p w)) at shifted
  have pw : p (p u)-p u = p w := (path_sub j h _ _).symm
  have e₁ : Q (p w-w) (p (p u)) = Q (p w) (p (p u)) - Q w (p (p u)) := sub_left ..
  have e₂ : Q u (p w-w) = Q u (p w)-Q u w := sub_right ..
  have e₃ : Q w (p w) = Q (p u) (p w)-Q u (p w) := sub_left ..
  have e₄ : Q w (p w) = Q w (p (p u))-Q w (p u) := by rw [←pw]; exact sub_right ..
  have f₂ : free (difference j h (difference j h a)) T = p f-f := by rw [difference,free_sub,←path_free]
  change p w - w = _ + ((Q (p w-w) (p (p u))+Q u (p w-w))+(Q w (p w)+Q w (p w)))
  rw [f₂,e₁,e₂]
  calc p w-w = (p f + (Q (p w) (p (p u))+Q (p u) (p w))) - (f + (Q w (p u)+Q u w)) := congrArg₂ (·-·) shifted one
       _ = _ := by
         rw [congrArg₂ (·+·) e₃ e₄]
         abel


private theorem coefficient_size (s : ℕ) (a : State) (k : Lattice) :
    profile (3+s) (raw a) k = length k^s * ‖(a:Hilbert) k‖ := by
  rw [←raw_modes a k,norm_weighted,profile,profile,pow_add]
  ring

private theorem opening_first (j : Fin 3) (h : ℝ) (a : State) (reg : regular 4 (raw a)) :
    ‖difference j h a‖ ≤ |h| * sizeAt 4 (raw a) := by
  let A := pack 4 (raw a) reg
  have modes (k) := norm_weighted 4 (raw a) k
  have eq : ‖A‖ = sizeAt 4 (raw a) := weighted_norm _ (fun _ => rfl)
  change ‖(difference j h a:Hilbert)‖ ≤ _
  calc _ ≤ ‖h • A‖ := by
            apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
            intro k
            change ‖(difference j h a:Hilbert) k‖ ≤ ‖h • weighted 4 (raw a) k‖
            rw [difference_mode,norm_smul,norm_smul,modes,coefficient_size 1,Real.norm_eq_abs,pow_one]
            exact (mul_le_mul_of_nonneg_right (character_difference j h k) (norm_nonneg _)).trans_eq (mul_assoc ..)
       _ = _ := by rw [norm_smul,Real.norm_eq_abs,eq]

private theorem opening_second (j : Fin 3) (h : ℝ) (a : State) (reg : regular 5 (raw a)) :
    ‖difference j h (difference j h a)‖ ≤ h^2 * sizeAt 5 (raw a) := by
  let A := pack 5 (raw a) reg
  have eq : ‖A‖ = sizeAt 5 (raw a) := weighted_norm _ (fun _ => rfl)
  change ‖(difference j h (difference j h a):Hilbert)‖ ≤ _
  calc _ ≤ ‖(h^2) • A‖ := by
            apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
            intro k
            change ‖(difference j h (difference j h a):Hilbert) k‖ ≤ ‖h^2 • weighted 5 (raw a) k‖
            rw [difference_sq_mode,norm_smul,norm_pow,norm_smul,norm_weighted,coefficient_size 2,
              Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h)]
            have sq := pow_le_pow_left₀ (norm_nonneg _) (character_difference j h k) 2
            rw [mul_pow,sq_abs] at sq
            exact (mul_le_mul_of_nonneg_right sq (norm_nonneg _)).trans_eq (mul_assoc ..)
       _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h),eq]

/-- The two linear response terms can absorb at most half the unknown norm.
This applies to the original path, a translated path and a twice translated path. -/
private theorem response {B : ℝ} (hB : 0 ≤ B) (u v z : Path State (LocalH3.time B))
    (hu : ‖u‖ ≤ 2*(1+B)) (hv : ‖v‖ ≤ 2*(1+B)) :
    ‖integrate (LocalH3.time_pos hB).le kernel z v + integrate (LocalH3.time_pos hB).le kernel u z‖ ≤
      (1/2:ℝ)*‖z‖ := by
  let c := 64*Real.sqrt (LocalH3.time B)
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  calc _ ≤ _ := norm_add_le _ _
       _ ≤ c*‖z‖*‖v‖ + c*‖u‖*‖z‖ := add_le_add (integrate_estimate ..) (integrate_estimate ..)
       _ ≤ c*‖z‖*(2*(1+B)) + c*(2*(1+B))*‖z‖ := by gcongr
       _ = c*(2*(1+B)+2*(1+B))*‖z‖ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (LocalH3.picard_budget hB).2 (norm_nonneg _)

private theorem path_first_bound {B : ℝ} (hB : 0 ≤ B) (j : Fin 3) (h : ℝ)
    {a : State} (reg : regular 4 (raw a)) {u : Path State (LocalH3.time B)} (hu : ‖u‖ ≤ 2*(1+B))
    (mild : u = free a _ + integrate (LocalH3.time_pos hB).le kernel u u) :
    ‖path j h u-u‖ ≤ |h| * (2*sizeAt 4 (raw a)) := by
  let w := path j h u-u
  let Q := integrate (LocalH3.time_pos hB).le kernel
  have one : w = free (difference j h a) _ + (Q w (path j h u)+Q u w) := first_equation _ j h mild
  have n := (congrArg norm one).le.trans (norm_add_le ..)
  have small := response hB u (path j h u) w hu ((path_bound ..).trans hu)
  have op := (free_bound (difference j h a) (LocalH3.time B)).trans (opening_first j h a reg)
  change ‖w‖ ≤ _
  linarith

/-- Every spatial second difference of the same mild solution carries an h² price.
Its constant can depend on the higher norm of the opening datum, its interval cannot. -/
theorem differences {B : ℝ} (hB : 0 ≤ B) {a : State} (reg : regular 5 (raw a))
    {u : Path State (LocalH3.time B)} (hu : ‖u‖ ≤ 2*(1+B))
    (mild : u = free a _ + integrate (LocalH3.time_pos hB).le kernel u u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j h, ‖path j h (path j h u-u)-(path j h u-u)‖ ≤ h^2*C := by
  let A := 2*sizeAt 4 (raw a)
  let D := sizeAt 5 (raw a)
  let c := 64*Real.sqrt (LocalH3.time B)
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have D0 : 0 ≤ D := Real.sqrt_nonneg _
  have A0 : 0 ≤ A := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine ⟨2*D+4*c*A^2,by positivity,?_⟩
  intro j h
  let w := path j h u-u
  let z := path j h w-w
  let Q := integrate (LocalH3.time_pos hB).le kernel
  let lin := Q z (path j h (path j h u)) + Q u z
  let cross := Q w (path j h w)
  have two : z = free (difference j h (difference j h a)) _ + (lin+(cross+cross)) :=
    second_equation _ j h mild
  have nw : ‖w‖ ≤ |h| * A := path_first_bound hB j h (lower_order (raw_admissible a).1 (by decide) reg) hu mild
  have nz : ‖lin‖ ≤ (1/2:ℝ)*‖z‖ := response hB _ _ _ hu ((path_bound ..).trans ((path_bound ..).trans hu))
  have nc : ‖cross‖ ≤ h^2*(c*A^2) := by
    calc _ ≤ c*‖w‖*‖path j h w‖ := integrate_estimate ..
         _ ≤ c*(|h| * A)*(|h| * A) := by gcongr; exact (path_bound ..).trans nw
         _ = _ := by rw [←sq_abs h]; ring
  have nf := (free_bound (difference j h (difference j h a)) (LocalH3.time B)).trans (opening_second j h a reg)
  have n := (congrArg norm two).le.trans (norm_add_le ..)
  have n₂ := norm_add_le lin (cross+cross)
  have n₃ := norm_add_le cross cross
  change ‖z‖ ≤ _
  linarith


private def quotient (j : Fin 3) (h : ℝ) (k : Lattice) : ℂ :=
  (h:ℂ)⁻¹ * (character j h k - 1)

private theorem quotient_limit (j : Fin 3) (k : Lattice) :
    Tendsto (fun h => quotient j h k) (𝓝[≠] (0:ℝ)) (𝓝 (I * (coordinate j k:ℂ))) := by
  have hc := (((hasDerivAt_id (0:ℂ)).mul_const (coordinate j k:ℂ)).const_mul I).cexp
  have hr : HasDerivAt (fun h : ℝ => character j h k) (I*(coordinate j k:ℂ)) 0 := by
    simpa [character] using hc.comp_ofReal (z := (0:ℝ))
  have lim := hasDerivAt_iff_tendsto_slope.mp hr
  change Tendsto (fun h => slope (fun h => character j h k) 0 h) _ _ at lim
  simpa [slope_def_module,quotient,character,Complex.real_smul] using lim

private def divided (j : Fin 3) (h : ℝ) (x : State) : Hilbert :=
  (h^2)⁻¹ • (difference j h (difference j h x) : Hilbert)

private theorem divided_mode (j : Fin 3) (h : ℝ) (x : State) (k : Lattice) :
    divided j h x k = (quotient j h k)^2 • (x:Hilbert) k := by
  change ((h^2)⁻¹:ℝ) • ((difference j h (difference j h x):Hilbert) k) = _
  rw [difference_sq_mode]
  change (((h^2)⁻¹:ℝ):ℂ) • ((character j h k-1)^2 • (x:Hilbert) k) = _
  simp only [quotient,smul_smul,mul_pow,Complex.ofReal_inv,Complex.ofReal_pow,inv_pow]

private theorem axis_patch {x : State} {C : ℝ} (j : Fin 3)
    (bounded : ∀ h, ‖difference j h (difference j h x)‖ ≤ h^2*C) (S : Finset Lattice) :
    ∑ k ∈ S, ((coordinate j k)^2*‖(x:Hilbert) k‖)^2 ≤ C^2 := by
  have bound : ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ), ‖divided j h x‖ ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : h ≠ 0 := hh
    have hp : 0 < h^2 := sq_pos_of_ne_zero hn
    rw [divided,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
    change (h^2)⁻¹ * ‖difference j h (difference j h x)‖ ≤ C
    exact (mul_le_mul_of_nonneg_left (bounded h) (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)
  let f (k : Lattice) := (I*(coordinate j k:ℂ))^2 • (x:Hilbert) k
  have lim : Tendsto (fun h k => divided j h x k) (𝓝[≠](0:ℝ)) (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro k
    simpa only [divided_mode,f] using ((quotient_limit j k).pow 2).smul
      (tendsto_const_nhds (x := (x:Hilbert) k))
  have patch := lp.sum_rpow_le_of_tendsto (by norm_num : (2:ENNReal) ≠ ⊤) bound lim S
  simpa only [f,norm_smul,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,ENNReal.toReal_ofNat,Real.rpow_two] using patch

/-- Uniform boundedness of coordinate differences on a time interval is enough to
recover H⁵ on the same interval. Each finite patch passes to its own genuine Fourier
limit before summability is concluded. -/
theorem recover {x : State} {C : ℝ} (C0 : 0 ≤ C)
    (bounded : ∀ j h, ‖difference j h (difference j h x)‖ ≤ h^2*C) :
    regular 5 (raw x) ∧ sizeAt 5 (raw x) ≤ 3*C := by
  let f (j : Fin 3) (k : Lattice) := (coordinate j k)^2*‖(x:Hilbert) k‖
  have per (k) : profile 5 (raw x) k ^ 2 ≤ 3*((f 0 k)^2+(f 1 k)^2+(f 2 k)^2) := by
    have eq : length k^2 = (coordinate 0 k)^2 + (coordinate 1 k)^2 + (coordinate 2 k)^2 := by
      simpa [length,coordinate,Fin.sum_univ_three] using EuclideanSpace.real_norm_sq_eq (vector k)
    rw [coefficient_size 2,eq]
    change ((coordinate 0 k ^ 2 + coordinate 1 k ^ 2 + coordinate 2 k ^ 2) * ‖(x:Hilbert) k‖)^2 ≤ _
    dsimp [f]
    nlinarith only [sq_nonneg ((coordinate 0 k^2-coordinate 1 k^2)*‖(x:Hilbert) k‖),
      sq_nonneg ((coordinate 0 k^2-coordinate 2 k^2)*‖(x:Hilbert) k‖),
      sq_nonneg ((coordinate 1 k^2-coordinate 2 k^2)*‖(x:Hilbert) k‖)]
  have patch (S : Finset Lattice) : ∑ k ∈ S, profile 5 (raw x) k ^ 2 ≤ (3*C)^2 := by
    have h := Finset.sum_le_sum (s := S) (fun k _ => per k)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
    have bound (j : Fin 3) : ∑ k ∈ S, (f j k)^2 ≤ C^2 := axis_patch j (bounded j) S
    linarith [bound 0,bound 1,bound 2]
  exact ⟨summable_of_sum_le (fun k => sq_nonneg _) patch,
    Real.sqrt_le_iff.mpr ⟨by positivity,Real.tsum_le_of_sum_le (fun k => sq_nonneg _) patch⟩⟩

/-- The concrete, full unforced mild solution on the uniform H³ interval propagates
the extra regularity of an H⁵ datum. No higher-order bound enters its duration. -/
theorem persistence {B : ℝ} (hB : 0 ≤ B) {a : State} (reg : regular 5 (raw a))
    {u : Path State (LocalH3.time B)} (hu : ‖u‖ ≤ 2*(1+B))
    (mild : u = free a _ + integrate (LocalH3.time_pos hB).le kernel u u) :
    ∃ C : ℝ, ∀ t, regular 5 (raw (u t)) ∧ sizeAt 5 (raw (u t)) ≤ C := by
  obtain ⟨C,C0,hC⟩ := differences hB reg hu mild
  refine ⟨3*C,fun t => recover C0 (fun j h => ?_)⟩
  let w := path j h u - u
  let z := path j h w - w
  exact (z.norm_coe_le_norm t).trans (hC j h)

end
end Toromi.H5Translation
