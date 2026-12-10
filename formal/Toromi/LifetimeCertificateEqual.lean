import Toromi.LifetimeCertificateRows

namespace Toromi.Lifetime.Certificate

/-- Six signed unit input modes and twelve signed diagonal modes of the
ordered, projected convolution for three cyclic cosines of amplitude one. -/
theorem equal_shear_rows :
    let a := axes 1 1 1
    let c := Sparse.B a a
    a.length = 6 ∧ (a.map Mode.k).Nodup ∧
    (∀ m ∈ a, m.k.sq = 1 ∧ m.v.x.absSq+m.v.y.absSq+m.v.z.absSq = 1/4) ∧
    ProducedMode.majorant 0 a = 3 ∧
    c.length = 12 ∧ (c.map Mode.k).Nodup ∧
    (∀ m ∈ c, m.k.sq = 2 ∧ m.v.x.absSq+m.v.y.absSq+m.v.z.absSq = 1/16) ∧
    ProducedMode.majorant 0 c = 3 := by decide +kernel

open Sobolev PeriodicStability EndpointConversion GlobalControl Finset

private def signedKeys (U : Poly) := (U.map (fun m => seat m.k)).toFinset

private theorem exact_shell {U : Poly} {d f : ℚ}
    (rows : ∀ k ∈ signedKeys U, (coeff U (wave k)).absSq = d ∧ (wave k).sq = f) :
    minusOne (coefficients U) = (signedKeys U).card*(Real.sqrt (d:ℝ)/Real.sqrt (f:ℝ)) := by
  have outside (k : Lattice) (hk : k ∉ signedKeys U) : coefficients U k = 0 := by
    apply coefficients_zero _ _ (coeff_outside _ _ ?_)
    intro h
    obtain ⟨m,hm,e⟩ := List.mem_map.mp h
    exact hk (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,congrArg seat e⟩))
  rw [minusOne,tsum_eq_sum (s := signedKeys U) (fun k hk => by simp [negativeRow,outside k hk])]
  calc
    _ = ∑ _k ∈ signedKeys U, Real.sqrt (d:ℝ)/Real.sqrt (f:ℝ) := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨a,b⟩ := rows k hk
      rw [←a,←b,←coefficient_norm_sq,←frequency_sq,Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (show 0 ≤ length k from norm_nonneg _)]
      simp [negativeRow,div_eq_mul_inv,mul_comm]
    _ = _ := by simp

/-- Exact inverse-length masses of the datum and its nonlinear signed table. -/
theorem equal_shear_masses :
    let a := axes 1 1 1
    minusOne (coefficients a) = 3 ∧ minusOne (bilinear (coefficients a) (coefficients a)) = 3/Real.sqrt 2 := by
  let a := axes 1 1 1
  let c := Sparse.B a a
  have ha : (signedKeys a).card = 6 ∧ ∀ k ∈ signedKeys a, (coeff a (wave k)).absSq = 1/4 ∧ (wave k).sq = 1 := by decide +kernel
  have hc : (signedKeys c).card = 12 ∧ ∀ k ∈ signedKeys c, (coeff c (wave k)).absSq = 1/16 ∧ (wave k).sq = 2 := by decide +kernel
  have eq : bilinear (coefficients a) (coefficients a) = coefficients c :=
    funext (fun k => (FiniteEvolution.bilinear a a k).symm)
  change minusOne (coefficients a) = 3 ∧ minusOne (bilinear (coefficients a) (coefficients a)) = _
  rw [eq,exact_shell ha.2,exact_shell hc.2,ha.1,hc.1]
  norm_num [Real.sqrt_div]
  ring

/-- For the degree-256 taper, the coarse price already exceeds the entire
unit interval. Clipping the two-sided enclosure gives both endpoints exactly. -/
theorem equal_shear_clipped {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    let price : ℝ := 3*(3/257+(256/513)*3/Real.sqrt 2)
    (max 0 (p-price),min 1 (p+price)) = ((0:ℝ),1) := by
  dsimp only
  have h : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have lower : (1:ℝ)/2 ≤ (256/513)*3/Real.sqrt 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have price : (1:ℝ) ≤ 3*(3/257+(256/513)*3/Real.sqrt 2) := by linarith
  rw [max_eq_left (by linarith [hp.2]),min_eq_left (by linarith [hp.1])]

end Toromi.Lifetime.Certificate
