import Toromi.LifetimeTable

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability Polynomial EndpointConversion
noncomputable section

def Table.rawRat (P : Table) (time : ℚ) (k : Lattice) : Vec :=
  if h : k ∈ P.support then
    let q (j : Fin 3) : Gaussian := ⟨(P.rows ⟨k,h⟩ j false).eval time,(P.rows ⟨k,h⟩ j true).eval time⟩
    ⟨q 0,q 1,q 2⟩
  else .zero

def Table.readRat (P : Table) (time : ℚ) (k : Lattice) : Vec :=
  if k = 0 then .zero else
    ((leray (wave k) (P.rawRat time k)).plus ((leray (wave (-k)) (P.rawRat time (-k))).conj)).scale (1/2)

private theorem eval_rat (p : Polynomial ℚ) (r : ℚ) : (realPoly p).eval (r:ℝ) = ((p.eval r : ℚ):ℝ) :=
  Polynomial.eval_map_apply (algebraMap ℚ ℝ) r

private theorem packed_zero : packed Vec.zero = 0 := coefficients_zero [] 0 rfl

private theorem pack_conj (v : Vec) : packed v.conj = conjugate (packed v) := by
  change packed v.conj = conjVec (packed v)
  ext j; fin_cases j <;> apply Complex.ext <;>
    simp [packed,conjVec,Vec.conj,Gaussian.conj,Interpretation.component,Interpretation.embed]

private theorem pack_scale (v : Vec) (r : ℚ) : packed (v.scale r) = (r:ℝ) • packed v := by
  ext j; fin_cases j <;> apply Complex.ext <;>
    simp [packed,Vec.scale,Gaussian.scale,Interpretation.component,Interpretation.embed,Complex.real_smul]

theorem Table.raw_rat (P : Table) (time : ℚ) (k : Lattice) :
    packed (P.rawRat time k) = P.raw (time:ℝ) k := by
  by_cases h : k ∈ P.support
  · ext j
    fin_cases j <;> apply Complex.ext <;>
      simp [Table.rawRat,Table.raw,h,packed,Interpretation.component,Interpretation.embed,eval_rat,
        show (2:Fin 3) ≠ 0 by decide]
  · simp [Table.rawRat,Table.raw,h,packed_zero]

/-- At every rational clock the corrected polynomial evaluates to a signed
Gaussian rational vector, using Toromi's exact rational Fourier projection. -/
theorem Table.read_rat (P : Table) (time : ℚ) (k : Lattice) :
    packed (P.readRat time k) = P.read (time:ℝ) k := by
  by_cases h : k = 0
  · simp [Table.readRat,Table.read,repair,h,packed_zero]
  simp only [Table.readRat,Table.read,repair,h,if_false,pack_scale,packed_add,pack_conj,
    FiniteEvolution.packed_pressure,P.raw_rat,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rfl

end
end Toromi.Lifetime.Approximation
