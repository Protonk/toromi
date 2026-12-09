import Toromi.TorusSeries
import Toromi.EndpointConversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Toromi.TorusExtraction
open Sobolev TorusSeries MeasureTheory Real Complex Filter
noncomputable section

/-- Coordinates on the periodic cover in the order used by the normalized integrals. -/
def point (x y z : ℝ) : Point := ![x,y,z]

private def ch (n : ℤ) (t : ℝ) : ℂ := Complex.exp (((n:ℂ)*I)*(t:ℂ))
private def delta (n : ℤ) : ℂ := if n=0 then 1 else 0

private theorem norm_ch (n : ℤ) (t : ℝ) : ‖ch n t‖=1 := by
  have eq : ((n:ℂ)*I)*(t:ℂ) = I*((n*t:ℝ):ℂ) := by push_cast; ring
  rw [ch,eq]
  exact norm_exp_I_mul_ofReal _

private theorem mean_char (n : ℤ) : Interpretation.mean1 (ch n) = delta n := by
  by_cases h : n = 0
  · subst n
    simp [Interpretation.mean1,ch,delta,Real.pi_ne_zero]
  · have hn : (n:ℂ)*I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) I_ne_zero
    have period : (n:ℂ)*I*(2*(π:ℂ))=n*(2*π*I) := by ring
    simp [Interpretation.mean1,ch,delta,h,integral_exp_mul_complex hn,period,
      Complex.exp_int_mul_two_pi_mul_I]

private theorem mean_series (a : Lattice → ℂ) (n : Lattice → ℤ) (ha : Summable (fun p => ‖a p‖)) :
    Interpretation.mean1 (fun t => ∑' p, a p*ch (n p) t) = ∑' p, a p*delta (n p) := by
  let f (p : Lattice) (t : ℝ) := a p*ch (n p) t
  have normf (p t) : ‖f p t‖=‖a p‖ := by simp only [f,norm_mul,norm_ch,mul_one]
  have cf (p : Lattice) : Continuous (f p) := by dsimp [f,ch]; fun_prop
  have sum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 2*π) (F := f) (f := fun t => ∑' p, f p t) (fun p _ => ‖a p‖)
    (fun p => (cf p).aestronglyMeasurable)
    (fun p => .of_forall fun t _ => (normf p t).le)
    (.of_forall fun _ _ => ha) intervalIntegrable_const
    (.of_forall fun t _ => (ha.of_norm_bounded (fun p => (normf p t).le)).hasSum)
  rw [Interpretation.mean1,←sum.tsum_eq,div_eq_mul_inv,←tsum_mul_right]
  apply tsum_congr
  intro p
  have h := mean_char (n p)
  rw [Interpretation.mean1,div_eq_mul_inv] at h
  dsimp only [f]
  rw [intervalIntegral.integral_const_mul,mul_assoc,h]

private theorem split_character (p k : Lattice) (x y z : ℝ) :
    character p (point x y z) * Complex.exp (-(Interpretation.angle (EndpointConversion.wave k) x y z:ℂ)*I) =
      ch (p.1-k.1) x * ch (p.2.1-k.2.1) y * ch (p.2.2-k.2.2) z := by
  simp only [character,ch,←Complex.exp_add]
  congr 1
  simp [TorusSeries.angle,Interpretation.angle,EndpointConversion.wave,point,vector,Fin.sum_univ_three]
  ring

private theorem times_delta {a : Lattice → ℂ} (ha : Summable (fun p => ‖a p‖)) (n : Lattice → ℤ) :
    Summable (fun p => ‖a p * delta (n p)‖) := by
  apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _ ha
  intro p
  by_cases zero : n p=0 <;> simp [delta,zero]

/-- Three normalized 2π-period integrals recover every coefficient of an absolutely
summable periodic Fourier series in the fixed positive-exponent convention. -/
theorem extract (a : Lattice → ℂ) (ha : Summable (fun p => ‖a p‖)) (k : Lattice) :
    Interpretation.fourierCoeff (fun x y z => series a (point x y z)) (EndpointConversion.wave k) = a k := by
  let nx (p : Lattice) := p.1-k.1
  let ny (p : Lattice) := p.2.1-k.2.1
  let nz (p : Lattice) := p.2.2-k.2.2
  have demod (x y z : ℝ) : series a (point x y z) *
      Complex.exp (-((Interpretation.angle (EndpointConversion.wave k) x y z:ℂ)*I)) =
      ∑' p, a p * ch (nx p) x * ch (ny p) y * ch (nz p) z := by
    rw [series,←tsum_mul_right]
    apply tsum_congr
    intro p
    rw [←neg_mul]
    simpa only [nx,ny,nz,mul_assoc,mul_left_comm,mul_comm] using
      congrArg (fun q : ℂ => a p*q) (split_character p k x y z)
  have zmean (x y : ℝ) : (Interpretation.mean1 fun z =>
      ∑' p, a p * ch (nx p) x * ch (ny p) y * ch (nz p) z) =
      ∑' p, a p * delta (nz p) * ch (nx p) x * ch (ny p) y := by
    rw [mean_series (fun p => a p * ch (nx p) x * ch (ny p) y) nz
      (by simpa only [norm_mul,norm_ch,mul_one] using ha)]
    exact tsum_congr (fun _ => by ring)
  have ymean (x : ℝ) : (Interpretation.mean1 fun y =>
      ∑' p, a p * delta (nz p) * ch (nx p) x * ch (ny p) y) =
      ∑' p, a p * delta (nz p) * delta (ny p) * ch (nx p) x := by
    rw [mean_series (fun p => a p * delta (nz p) * ch (nx p) x) ny
      (by simpa only [norm_mul,norm_ch,mul_one] using times_delta ha nz)]
    exact tsum_congr (fun _ => by ring)
  rw [Interpretation.fourierCoeff]
  simp_rw [demod,zmean,ymean]
  rw [mean_series _ nx (times_delta (times_delta ha nz) ny),tsum_eq_single k]
  · simp [nx,ny,nz,delta]
  · intro p neq
    have diff : p.1 ≠ k.1 ∨ p.2.1 ≠ k.2.1 ∨ p.2.2 ≠ k.2.2 := by
      by_contra! same
      exact neq (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))
    rcases diff with d|d|d <;> simp [delta,nx,ny,nz,sub_eq_zero,d]

theorem extract_velocity (u : PeriodicStability.Coeffs) (hu : Summable (profile 0 u))
    (k : Lattice) (j : Fin 3) :
    Interpretation.fourierCoeff (fun x y z => velocity u j (point x y z)) (EndpointConversion.wave k) = u k j := by
  apply extract
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hu
  intro p
  simpa only [profile,pow_zero,one_mul] using PiLp.norm_apply_le (u p) j

private theorem finite_summable (u : Poly) (j : Fin 3) (x : Point) :
    Summable (fun k => character k x * EndpointConversion.coefficients u k j) := by
  classical
  apply summable_of_ne_finset_zero (s := (u.map fun m => EndpointConversion.seat m.k).toFinset)
  intro k hk
  have outside : EndpointConversion.wave k ∉ u.map Mode.k := by
    intro mem
    obtain ⟨m,hm,key⟩ := List.mem_map.mp mem
    apply hk
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,by rw [key]; rfl⟩)
  rw [EndpointConversion.coefficients_zero _ _ (coeff_outside _ _ outside)]
  simp

/-- Finite reference tables retain their original synthesis, including repeated keys. -/
theorem finite_synthesis (u : Poly) (j : Fin 3) (x y z : ℝ) :
    velocity (EndpointConversion.coefficients u) j (point x y z) = Interpretation.synth u j x y z := by
  induction u with
  | nil =>
    have empty (k) : EndpointConversion.coefficients [] k = 0 := EndpointConversion.coefficients_zero _ _ rfl
    simp [velocity,series,empty,Interpretation.synth]
  | cons m ms ih =>
    let p := EndpointConversion.seat m.k
    let χ (k) := character k (point x y z)
    let c := EndpointConversion.packed m.v j
    have expand (k : Lattice) : χ k * EndpointConversion.coefficients (m::ms) k j =
        (if k=p then χ p*c else 0) + χ k * EndpointConversion.coefficients ms k j := by
      rw [EndpointConversion.coefficients_cons]
      by_cases h : k=p
      · subst k
        simp [p,c,mul_add]
      · simp [h,show k ≠ EndpointConversion.seat m.k from h]
    change (∑' k, χ k * EndpointConversion.coefficients (m::ms) k j) = _
    simp_rw [expand]
    rw [(summable_of_ne_finset_zero (s := {p}) (fun k hk => if_neg (by simpa using hk))).tsum_add
      (finite_summable ms j (point x y z)),tsum_ite_eq]
    change χ p*c + velocity (EndpointConversion.coefficients ms) j (point x y z) = _
    rw [ih]
    change χ p*c + _ = Interpretation.embed (Interpretation.component j m.v) *
      Complex.exp ((Interpretation.angle m.k x y z:ℂ)*I) + _
    congr 1
    change character (EndpointConversion.seat m.k) (point x y z) *
      Interpretation.embed (Interpretation.component j m.v) = _
    rw [mul_comm]
    congr 2
    simp [character,TorusSeries.angle,point,EndpointConversion.seat,Interpretation.angle,vector,Fin.sum_univ_three,mul_comm]

private theorem cosine_pair (t : ℝ) :
    (1/2:ℂ) * Complex.exp (-((t:ℂ)*I)) + (1/2:ℂ) * Complex.exp ((t:ℂ)*I) = (Real.cos t : ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos]
  ring_nf

/-- The original normalized six coefficient rows are precisely these three real cosines. -/
theorem original_velocity (x y z : ℝ) :
    velocity (EndpointConversion.coefficients (ThreeShear.input 2)) 0 (point x y z) = (Real.cos (2*z):ℂ) ∧
    velocity (EndpointConversion.coefficients (ThreeShear.input 2)) 1 (point x y z) = (Real.cos x:ℂ) ∧
    velocity (EndpointConversion.coefficients (ThreeShear.input 2)) 2 (point x y z) = (Real.cos y:ℂ) := by
  simp only [finite_synthesis]
  refine ⟨?_,?_,?_⟩
  all_goals rw [←cosine_pair]
  all_goals
    have zc : (⟨0,0⟩:ℂ)=0 := rfl
    have hc : (⟨1/2,0⟩:ℂ)=1/2 := by apply Complex.ext <;> norm_num
    norm_num [ThreeShear.input,ThreeShear.realVec,Interpretation.synth,Interpretation.component,Interpretation.angle]
    all_goals rw [zc,hc]; ring_nf

end
end Toromi.TorusExtraction
