import Toromi.LifetimePolynomial
import Toromi.LifetimeProjection

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability Polynomial Set
noncomputable section

/-- Each supported key stores the real and imaginary rational time polynomial
of each Cartesian component. Decoding restores the Fourier constraints. -/
structure Table where
  support : Finset Lattice
  rows : (k : ↥support) → Fin 3 → Bool → Polynomial ℚ

def Table.raw (P : Table) (t : ℝ) (k : Lattice) : CVec :=
  if h : k ∈ P.support then WithLp.toLp 2 (fun j =>
    ⟨(realPoly (P.rows ⟨k,h⟩ j false)).eval t,(realPoly (P.rows ⟨k,h⟩ j true)).eval t⟩ : Fin 3 → ℂ) else 0

def Table.read (P : Table) (t : ℝ) := repair (P.raw t)

def Table.derivative (P : Table) : Table := ⟨P.support,fun k j b => (P.rows k j b).derivative⟩

theorem Table.legal (P : Table) (t : ℝ) : admissible (P.read t) := repair_legal _

theorem Table.off (P : Table) {k : Lattice} (hk : k ∉ P.support) (hn : -k ∉ P.support) (t : ℝ) :
    P.read t k = 0 := by simp [Table.read,repair,Table.raw,hk,hn]

private theorem Table.raw_diff (P : Table) (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => P.raw s k) (P.derivative.raw t k) t := by
  by_cases h : k ∈ P.support
  · let f (s : ℝ) (j : Fin 3) : ℂ :=
      ⟨(realPoly (P.rows ⟨k,h⟩ j false)).eval s,(realPoly (P.rows ⟨k,h⟩ j true)).eval s⟩
    let d (j : Fin 3) : ℂ :=
      ⟨(realPoly (P.rows ⟨k,h⟩ j false).derivative).eval t,(realPoly (P.rows ⟨k,h⟩ j true).derivative).eval t⟩
    have deriv (p : Polynomial ℚ) : HasDerivAt (realPoly p).eval ((realPoly p.derivative).eval t) t := by
      simpa [realPoly,derivative_map] using (realPoly p).hasDerivAt t
    have hd : HasDerivAt f d t := by
      apply hasDerivAt_pi.mpr
      intro j
      have a := (deriv (P.rows ⟨k,h⟩ j false)).ofReal_comp
      have b := (deriv (P.rows ⟨k,h⟩ j true)).ofReal_comp.mul_const Complex.I
      simpa only [f,d,Complex.mk_eq_add_mul_I,Pi.add_def] using a.add b
    have ds := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun s => WithLp.toLp 2 (f s)) (WithLp.toLp 2 d) t at ds
    simpa [Table.raw,Table.derivative,h,f,d] using ds
  · simpa [Table.raw,Table.derivative,h] using (hasDerivAt_const t (0:CVec))

theorem Table.read_diff (P : Table) (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => P.read s k) (P.derivative.read t k) t := by
  by_cases h : k = 0
  · simpa [Table.read,repair,h] using hasDerivAt_const t (0:CVec)
  have row (l : Lattice) := (projector l).hasFDerivAt.comp_hasDerivAt t (P.raw_diff t l)
  have mirror := conjugate.hasFDerivAt.comp_hasDerivAt t (row (-k))
  simpa only [Table.read,repair,h,if_false,Function.comp_def,Pi.smul_def,Pi.add_def] using ((row k).add mirror).const_smul (1/2:ℝ)

private def part (j : Fin 3) (imag : Bool) : CVec →L[ℝ] ℝ :=
  (if imag then Complex.imCLM else Complex.reCLM).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j)

private theorem parts_small {w : CVec} {ε : ℝ} (h : ∀ j b, |part j b w| < ε/8) (pos : 0 < ε) :
    ‖w‖ < ε := by
  have l1 : ‖w‖ ≤ ∑ j, ‖w j‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun j _ => norm_nonneg _),
      Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg (w j)⟩
  have point (j : Fin 3) : ‖w j‖ < ε/4 := by
    have a : |(w j).re| < ε/8 := h j false
    have b : |(w j).im| < ε/8 := h j true
    linarith [Complex.norm_le_abs_re_add_abs_im (w j)]
  rw [Fin.sum_univ_three] at l1
  linarith [point 0,point 1,point 2]

/-- A single finite rational time-polynomial table approximates every signed
row and its derivative uniformly, including all zero rows outside the cutoff. -/
theorem table_c1 {S : Finset Lattice} {u d : ℝ → Coeffs} {H ε : ℝ}
    (hH : 0 ≤ H) (pos : 0 < ε)
    (uok : ∀ t ∈ Icc 0 H, admissible (u t)) (dok : ∀ t ∈ Icc 0 H, admissible (d t))
    (off : ∀ t ∈ Icc 0 H, ∀ k ∉ S, u t k = 0 ∧ d t k = 0)
    (cu : ∀ k ∈ S, ContinuousOn (fun t => u t k) (Icc 0 H))
    (cd : ∀ k ∈ S, ContinuousOn (fun t => d t k) (Icc 0 H))
    (diff : ∀ t ∈ Ico 0 H, ∀ k ∈ S, HasDerivWithinAt (fun r => u r k) (d t k) (Ici t) t) :
    ∃ P : Table, P.support = S ∧ ∀ t ∈ Icc 0 H, ∀ k,
      ‖P.read t k-u t k‖ < ε ∧ ‖P.derivative.read t k-d t k‖ < ε := by
  classical
  have scalar (k : ↥S) (j : Fin 3) (b : Bool) := rational_c1 hH (show 0 < ε/8 by positivity)
    ((part j b).continuous.comp_continuousOn (cu k k.2)) ((part j b).continuous.comp_continuousOn (cd k k.2))
    (fun t ht => (part j b).hasFDerivAt.comp_hasDerivWithinAt t (diff t ht k k.2))
  choose ps near using scalar
  let P : Table := ⟨S,ps⟩
  refine ⟨P,rfl,fun t ht => ?_⟩
  have approx (k : Lattice) : ‖P.raw t k-u t k‖ < ε ∧ ‖P.derivative.raw t k-d t k‖ < ε := by
    by_cases m : k ∈ S
    · constructor
      · apply parts_small _ pos
        intro j b
        rw [map_sub]
        cases b
        · simpa [P,Table.raw,m,part,Function.comp_def] using (near ⟨k,m⟩ j false t ht).1
        · simpa [P,Table.raw,m,part,Function.comp_def] using (near ⟨k,m⟩ j true t ht).1
      · apply parts_small _ pos
        intro j b
        rw [map_sub]
        cases b
        · simpa [P,Table.derivative,Table.raw,m,part,Function.comp_def] using (near ⟨k,m⟩ j false t ht).2
        · simpa [P,Table.derivative,Table.raw,m,part,Function.comp_def] using (near ⟨k,m⟩ j true t ht).2
    · simpa [P,Table.raw,Table.derivative,m,(off t ht k m).1,(off t ht k m).2] using And.intro pos pos
  intro k
  exact ⟨repair_error (uok t ht) pos (fun l => (approx l).1) k,
    repair_error (dok t ht) pos (fun l => (approx l).2) k⟩

end
end Toromi.Lifetime.Approximation
