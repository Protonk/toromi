import Toromi.StrongFourier
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv

namespace Toromi.TorusSeries
open Sobolev PeriodicStability Complex Finset
open scoped InnerProductSpace
noncomputable section

abbrev Point := Fin 3 → ℝ
def angle (k : Lattice) (x : Point) := ∑ j, vector k j * x j
def character (k : Lattice) (x : Point) := Complex.exp (I * (angle k x : ℝ))
def line (x : Point) (i : Fin 3) (s : ℝ) : Point := fun j => x j + if j = i then s else 0
def dx (i : Fin 3) (f : Point → ℂ) (x : Point) := deriv (fun t => f (line x i t)) 0
def series (a : Lattice → ℂ) (x : Point) := ∑' k, character k x * a k
def symbol (i : Fin 3) (k : Lattice) : ℂ := I * (vector k i : ℝ)
def velocity (u : Coeffs) (j : Fin 3) := series (fun k => u k j)

theorem unit (k : Lattice) (x : Point) : ‖character k x‖ = 1 := norm_exp_I_mul_ofReal _

theorem periodic (k : Lattice) (x : Point) (j : Fin 3) :
    character k (line x j (2 * Real.pi)) = character k x := by
  have shift (i : Fin 3) (h : ℝ) : angle k (line x i h) = angle k x + vector k i*h := by
    simp [angle,line,mul_add,Finset.sum_add_distrib,mul_ite]
  obtain ⟨n,hn⟩ : ∃ n : ℤ, vector k j = (n:ℝ) := by
    obtain ⟨a,b,c⟩ := k
    fin_cases j
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩
  unfold character
  rw [shift,hn,Complex.ofReal_add,mul_add,Complex.exp_add]
  have phase : I * (((n:ℝ)*(2*Real.pi) : ℝ) : ℂ) = (n:ℂ)*(2*Real.pi*I) := by push_cast; ring
  rw [phase,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem series_period (a : Lattice → ℂ) (x : Point) (i : Fin 3) :
    series a (line x i (2*Real.pi)) = series a x :=
  tsum_congr fun k => congrArg (· * a k) (periodic k x i)

theorem character_add (p q : Lattice) (x : Point) : character (p+q) x = character p x * character q x := by
  have sum : vector (p+q) = vector p + vector q := by ext j; fin_cases j <;> simp [vector]
  simp [character,angle,sum,add_mul,Finset.sum_add_distrib,mul_add,Complex.exp_add]

theorem character_neg (k : Lattice) (x : Point) : character (-k) x = star (character k x) := by
  have neg : vector (-k) = -vector k := by ext j; fin_cases j <;> simp [vector]
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [←Complex.exp_conj]
  simp [angle,neg,Finset.sum_neg_distrib]

private theorem character_line (k : Lattice) (x : Point) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => character k (line x i s)) (character k (line x i t)*symbol i k) t := by
  have shift (h : ℝ) : angle k (line x i h) = angle k x + vector k i*h := by
    simp [angle,line,mul_add,Finset.sum_add_distrib,mul_ite]
  have der : HasDerivAt (fun s : ℝ => angle k x + vector k i*s) (vector k i) t := by
    simpa using (((hasDerivAt_id t).const_mul (vector k i)).const_add (angle k x))
  simpa only [character,shift,symbol] using (der.ofReal_comp.const_mul I).cexp

theorem absolute {a : Lattice → ℂ} (h : Summable (fun k => ‖a k‖)) (x : Point) :
    Summable (fun k => character k x * a k) :=
  .of_norm (by simpa only [norm_mul,unit,one_mul] using h)

theorem derivative {a : Lattice → ℂ} (i : Fin 3) (h : Summable (fun k => ‖a k‖))
    (d : Summable (fun k => ‖symbol i k * a k‖)) (x : Point) :
    dx i (series a) x = series (fun k => symbol i k*a k) x := by
  have diff k (t : ℝ) : HasDerivAt (fun s => character k (line x i s)*a k)
      (character k (line x i t)*(symbol i k*a k)) t := by
    simpa only [mul_assoc] using (character_line k x i t).mul_const (a k)
  have H := hasDerivAt_tsum d diff (fun k s => by simp only [norm_mul,unit,one_mul,le_refl])
    (absolute h (line x i 0)) 0
  have zero : line x i 0 = x := by ext j; simp [line]
  simpa only [dx,series,zero] using H.deriv

theorem component (v : Coeffs) (j : Fin 3) (h : Summable (profile 0 v)) :
    Summable (fun k => ‖v k j‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro k
  simpa only [profile,pow_zero,one_mul] using PiLp.norm_apply_le (v k) j

theorem first (v : Coeffs) (i j : Fin 3) (h : Summable (profile 1 v)) :
    Summable (fun k => ‖symbol i k * v k j‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro k
  simpa only [norm_mul,symbol,norm_I,one_mul,Complex.norm_real,profile,pow_one,length] using
    mul_le_mul (PiLp.norm_apply_le (vector k) i) (PiLp.norm_apply_le (v k) j) (norm_nonneg _) (norm_nonneg _)

theorem velocity_partial (v : Coeffs) (i j : Fin 3) (v0 : Summable (profile 0 v))
    (v1 : Summable (profile 1 v)) (x : Point) :
    dx i (velocity v j) x = series (fun k => symbol i k*v k j) x :=
  derivative i (component v j v0) (first v i j v1) x

def routes : (Lattice × Lattice) ≃ (Lattice × Lattice) where
  toFun a := (a.2,a.1-a.2)
  invFun a := (a.1+a.2,a.1)
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp

/-- Multiplication of the two synthesized Fourier functions is the complete
ordered convolution. Absolute summability justifies changing from (p,q) to (k,p). -/
theorem multiply (a b : Lattice → ℂ) (ha : Summable (fun k => ‖a k‖))
    (hb : Summable (fun k => ‖b k‖)) (x : Point) :
    series a x * series b x = series (fun k => ∑' p, a p * b (k-p)) x := by
  let f := fun z : Lattice × Lattice => (character z.1 x * a z.1) * (character z.2 x * b z.2)
  have h₁ : Summable (fun k => ‖character k x * a k‖) := by simpa only [norm_mul,unit,one_mul] using ha
  have h₂ : Summable (fun k => ‖character k x * b k‖) := by simpa only [norm_mul,unit,one_mul] using hb
  have hs : Summable f := summable_mul_of_summable_norm
    (f := fun p : Lattice => character p x*a p) (g := fun q : Lattice => character q x*b q) h₁ h₂
  have regroup : Summable (fun z => f (routes z)) := routes.summable_iff.mpr hs
  have row (k p : Lattice) : f (routes (k,p)) = character k x * (a p * b (k-p)) := by
    change (character p x * a p) * (character (k-p) x * b (k-p)) = _
    have kp : p+(k-p) = k := by abel
    have c := character_add p (k-p) x
    rw [kp] at c
    rw [c]
    ac_rfl
  calc series a x * series b x = ∑' z, f z := tsum_mul_tsum_of_summable_norm
         (f := fun p : Lattice => character p x*a p) (g := fun q : Lattice => character q x*b q) h₁ h₂
       _ = ∑' z, f (routes z) := (routes.tsum_eq f).symm
       _ = ∑' k, ∑' p, f (routes (k,p)) := regroup.tsum_prod
       _ = series (fun k => ∑' p, a p * b (k-p)) x := by
         apply tsum_congr
         intro k
         exact (tsum_congr (row k)).trans (tsum_mul_left (a := _) (f := fun p => a p*b (k-p)))

end
end Toromi.TorusSeries
