import Toromi.GlobalControlConvolution
import Toromi.ObservablePairing

namespace Toromi.GlobalControl
open Finset Sobolev TorusSeries TorusExtraction Real
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Squared Frobenius magnitude of the synthesized tensor, in the normalized
spatial convention. The entry index can be Fin 3 × Fin 3. -/
def matrixDensity (G : Lattice → EuclideanSpace ℂ ι) (x : Point) : ℝ :=
  ∑ i, ‖series (fun k => G k i) x‖^2

private def matrixCoefficient (G : Lattice → EuclideanSpace ℂ ι) (k : Lattice) : ℂ :=
  ∑ i, ∑' p, G p i*G (k-p) i

private theorem density_fourier (G : Lattice → EuclideanSpace ℂ ι)
    (abs : Summable (fun k => ‖G k‖)) (real : ∀ k i, G (-k) i = star (G k i)) :
    let d := matrixCoefficient G
    Summable (fun k => ‖d k‖) ∧
    (∀ x : Point,(matrixDensity G x : ℂ) = series d x) ∧
    (∀ k,d (-k)=star (d k)) ∧
    (∀ k, ‖d k‖ ≤ ∑' p,‖G p‖*‖G (k-p)‖) ∧
    d 0 = ((∑' k,‖G k‖^2 : ℝ) : ℂ) := by
  classical
  let prod (i : ι) (k p : Lattice) := G p i * G (k-p) i
  let row (i : ι) (k : Lattice) := ∑' p,prod i k p
  let d := matrixCoefficient G
  have comp (i : ι) : Summable (fun k => ‖G k i‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => PiLp.norm_apply_le (G k) i) abs
  have terms (i : ι) : Summable (fun z : Lattice × Lattice => ‖prod i z.1 z.2‖) :=
    routes.summable_iff.mpr (Summable.mul_norm (f := fun p => G p i) (g := fun p => G p i) (comp i) (comp i))
  have sr (i : ι) : Summable (fun k => ‖row i k‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => norm_tsum_le_tsum_norm ((terms i).prod_factor k)) (terms i).prod
  have sd : Summable (fun k => ‖d k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
    (summable_sum (fun i _ => sr i))
  have reorder (k : Lattice) : d k = ∑' p,∑ i,prod i k p :=
    (Summable.tsum_finsetSum (fun i _ => ((terms i).prod_factor k).of_norm)).symm
  refine ⟨sd,?_,?_,?_,?_⟩
  · intro x
    have eq (i : ι) : ((‖series (fun k => G k i) x‖^2 : ℝ) : ℂ) = series (row i) x := by
      rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
      change series _ x * star (series _ x) = _
      rw [TorusCalculus.conjugate_series _ (fun k => real k i)]
      exact multiply _ _ (comp i) (comp i) x
    change ((∑ i, ‖series (fun k => G k i) x‖^2 : ℝ) : ℂ) = series (fun k => ∑ i,row i k) x
    rw [Complex.ofReal_sum]
    simp_rw [eq]
    simp only [series,mul_sum]
    exact (Summable.tsum_finsetSum (fun i _ => absolute (sr i) x)).symm
  · intro k
    have sym (i : ι) : row i (-k) = star (row i k) := by
      change (∑' p,prod i (-k) p) = star (∑' p,prod i k p)
      rw [←(Equiv.neg Lattice).tsum_eq (prod i (-k)),tsum_star]
      apply tsum_congr
      intro p
      change G (-p) i*G (-k- -p) i = star (G p i * G (k-p) i)
      rw [show -k- -p = -(k-p) by abel,real,real,star_mul,mul_comm]
    change (∑ i,row i (-k)) = star (∑ i,row i k)
    simp only [sym,star_sum]
  · intro k
    change ‖d k‖ ≤ _
    rw [reorder]
    have norm (v : EuclideanSpace ℂ ι) : sqrt (∑ i,‖v i‖^2) = ‖v‖ := by
      rw [←PiLp.norm_sq_eq_of_L2,Real.sqrt_sq (norm_nonneg _)]
    have point (p : Lattice) : ‖∑ i,prod i k p‖ ≤ ‖G p‖*‖G (k-p)‖ := by
      apply (norm_sum_le ..).trans
      simp only [prod,norm_mul]
      simpa only [norm] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖G p i‖) (fun i => ‖G (k-p) i‖)
    have envs := routes.summable_iff.mpr (summable_mul_of_summable_norm (f := fun p => ‖G p‖) (g := fun p => ‖G p‖)
      (by simpa using abs) (by simpa using abs))
    have env : Summable (fun p => ‖G p‖*‖G (k-p)‖) := envs.prod_factor k
    have absrow := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) point env
    exact (norm_tsum_le_tsum_norm absrow).trans (absrow.tsum_le_tsum point env)
  · change d 0 = _
    rw [reorder,Complex.ofReal_tsum]
    apply tsum_congr
    intro p
    rw [PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    simp only [prod,zero_sub,real]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))

theorem matrix_l2 (G : Lattice → EuclideanSpace ℂ ι)
    (abs : Summable (fun k => ‖G k‖)) (real : ∀ k i, G (-k) i = star (G k i)) :
    ObservablePairing.mean (fun x => (matrixDensity G x : ℂ)) = ∑' k, ‖G k‖^2 := by
  obtain ⟨sd,synth,_,_,zero⟩ := density_fourier G abs real
  unfold ObservablePairing.mean
  simp_rw [synth]
  rw [extract _ sd,zero,Complex.ofReal_re]

private theorem scalar_square (a : Lattice → ℂ) (abs : Summable (fun k => ‖a k‖)) (real : ∀ k,a (-k)=star (a k)) :
    ObservablePairing.mean (fun x => series a x*series a x) = ∑' k,‖a k‖^2 := by
  let b (k : Lattice) := ∑' p,a p*a (k-p)
  have rows := routes.summable_iff.mpr (Summable.mul_norm (f := a) (g := a) abs abs)
  have s : Summable (fun k => ‖b k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_tsum_le_tsum_norm (rows.prod_factor k)) rows.prod
  unfold ObservablePairing.mean
  simp_rw [multiply a a abs abs]
  rw [extract _ s]
  change (∑' p,a p*a (0-p)).re = _
  have eq (k : Lattice) : a k*a (0-k) = ((‖a k‖^2 : ℝ) : ℂ) := by
    rw [zero_sub,real]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  simp_rw [eq]
  rw [←Complex.ofReal_tsum,Complex.ofReal_re]

/-- Normalized spatial L⁴ estimate for the full tensor. Its square has a
zeroth coefficient, which is included in Parseval and in the convolution bound. -/
theorem matrix_l4 (G : Lattice → EuclideanSpace ℂ ι) (mean : G 0 = 0)
    (support : ∀ k : Lattice,k.2.2%2≠0 → G k=0)
    (abs : Summable (fun k => ‖G k‖)) (real : ∀ k i, G (-k) i = star (G k i))
    (energy : Summable (fun k => length k^2*‖G k‖^2)) :
    ObservablePairing.mean (fun x => ((matrixDensity G x)^2 : ℝ)) ≤
      (∑' k,inverseFourth k)*(∑' p,length p^2*‖G p‖^2)^2 := by
  obtain ⟨sd,synth,sym,major,_⟩ := density_fourier G abs real
  let d := matrixCoefficient G
  have sq (x:Point) : (((matrixDensity G x)^2 : ℝ) : ℂ) = series d x*series d x := by
    rw [sq,Complex.ofReal_mul,synth]
  simp_rw [sq]
  rw [scalar_square _ sd sym]
  obtain ⟨s,h⟩ := convolution_square (fun k => ‖G k‖) (by simp [mean]) (fun k => norm_nonneg _)
    (fun k hk => by simp [support k hk]) energy
  have lp (k : Lattice) := pow_le_pow_left₀ (norm_nonneg _) (major k) 2
  have l := Summable.of_nonneg_of_le (fun k => sq_nonneg (‖d k‖)) lp s
  exact (l.tsum_le_tsum lp s).trans h

end
end Toromi.GlobalControl
