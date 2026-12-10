import Toromi.LifetimeComparisonTrial
import Toromi.LifetimeComparisonTables
import Toromi.LifetimeComparisonDensity
import Toromi.LifetimeComparisonEndpoints

namespace Toromi.Lifetime
open Set Sobolev PeriodicStability SuccessorProcedure GlobalControl MeasureTheory Approximation
noncomputable section

theorem prefix_density (a : State) {h : ℚ} (hh : 0 ≤ h) (life : before (PeriodicIVP.flow.limit a) h)
    {ε : ℝ} (he : 0 < ε) :
    ∃ P : Table, sizeAt 5 (P.read 0) ≤ sizeAt 5 a.val+ε ∧ P.price a h < ε ∧
      |P.multiplier h-Real.exp (-flowAction a h)| < ε ∧
      |minusOne (P.read h)-minusOne (PeriodicIVP.flow.value a h).val| < ε := by
  let H := (h:ℝ)
  have hH : 0 ≤ H := by dsimp [H]; exact_mod_cast hh
  let u := PeriodicIVP.flow.value a
  let U (t : ℝ) := wiener (u t).val
  have cU : ContinuousOn U (Icc 0 H) := (path_masses (PeriodicIVP.flow.continuous3 a H hH life)
    (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image cU
  have uk (t : ℝ) (ht : t ∈ Icc 0 H) : U t ≤ K := hK (mem_image_of_mem _ ht)
  have kn : 0 ≤ K := (tsum_nonneg (fun _ => norm_nonneg _)).trans (uk 0 ⟨le_rfl,hH⟩)
  obtain ⟨d,dp,weight⟩ := weight_tolerance a hH life he
  let R (s : ℝ) := 2*s + K*s+s^2/2
  let charge (s : ℝ) := 3*s+3*(H*R s)
  have cc : Continuous charge := by dsimp [charge,R]; fun_prop
  obtain ⟨δ,δp,small⟩ := Metric.continuousAt_iff.mp (cc.continuousAt (x := 0)) ε he
  let e := (min (min d ε) δ)/2
  have ep : 0 < e := half_pos (lt_min (lt_min dp he) δp)
  have lower : e < min (min d ε) δ := half_lt_self (lt_min (lt_min dp he) δp)
  have ed := lower.trans_le ((min_le_left _ _).trans (min_le_left d ε))
  have ee := lower.trans_le ((min_le_left _ _).trans (min_le_right d ε))
  have eδ := lower.trans_le (min_le_right _ _)
  have cheap : charge e < ε := by
    have hs := small (x := e) (by simpa [Real.dist_eq,abs_of_pos ep] using eδ)
    simpa only [Real.dist_eq,show charge 0 = 0 by simp [charge,R],sub_zero,
      abs_of_nonneg (show 0 ≤ charge e by dsimp [charge,R]; positivity)] using hs
  obtain ⟨P,initial,near⟩ := uniform_table_approximation a hH life ep
  let A (t : ℝ) := wiener (P.read t)
  have cA : ContinuousOn A (Icc 0 H) := (path_masses P.hilbert_continuous.continuousOn
    (fun t _ => (P.legal t).1) (fun _ _ _ => rfl)).2.1
  have rn (t : ℝ) := minusOne_nonneg (P.defect t)
  have pn (t : ℝ) := (pathWeight_pos A t).le
  have p1 (t : ℝ) (ht : t ∈ Icc 0 H) : P.multiplier t ≤ 1 := by
    change pathWeight A t ≤ 1
    simpa only [pathWeight_zero] using pathWeight_antitone cA ⟨le_rfl,hH⟩ ht ht.1
  have X (t : ℝ) (ht : t ∈ Icc 0 H) : minusOne (P.read t-(u t).val) < e :=
    (minusOne_le_wiener (stateDifference (P.state t) (u t))).trans_lt (near t ht).1
  have residual (t : ℝ) (ht : t ∈ Icc 0 H) : P.rate t ≤ R e := by
    have sf := field_difference (P.state t) (u t)
    have ds := (summable_masses (P.derivative.legal t).1
      (lower_order (P.derivative.legal t).1 (by decide : 3≤5) (P.derivative.regular 5 t))).1
    have err := negative_sub_sum (negative_sub_sum ds (field_mass (u t))).1 sf.1
    have eq : (P.derivative.read t-vectorField 1 (u t).val) -
        (vectorField 1 (P.state t).val-vectorField 1 (u t).val) = P.defect t := by
      dsimp [Table.defect,Table.state]; abel
    rw [eq] at err
    obtain ⟨ey,ez,ef⟩ := near t ht
    let y := wiener (P.read t-(u t).val)
    have yn : 0 ≤ y := tsum_nonneg (fun _ => norm_nonneg _)
    have yb : y ≤ e := ey.le
    have uy := mul_le_mul (uk t ht) yb yn kn
    have sq := pow_le_pow_left₀ yn yb 2
    have sfBound := sf.2
    change minusOne (vectorField 1 (P.read t)-vectorField 1 (u t).val) ≤
      plusOne (P.read t-(u t).val)+U t*y+y^2/2 at sfBound
    change plusOne (P.read t-(u t).val) < e at ez
    change minusOne (P.derivative.read t-vectorField 1 (u t).val) < e at ef
    have eeq := err.2
    change minusOne (P.defect t) ≤ minusOne (P.derivative.read t-vectorField 1 (u t).val) +
      minusOne (vectorField 1 (P.read t)-vectorField 1 (u t).val) at eeq
    dsimp only [Table.rate,R]
    linarith only [eeq,sfBound,ef,ez,uy,sq]
  have x0 := X 0 ⟨le_rfl,hH⟩
  have rev : minusOne (a.val-P.read 0) = minusOne (P.read 0-a.val) := by
    apply tsum_congr
    intro k; simp only [negativeRow,Pi.sub_apply,norm_sub_rev (a.val k)]
  have xstart : minusOne (a.val-P.read 0) < e := by
    simpa only [rev,u,PeriodicIVP.flow.initial] using x0
  have dc := (pathWeight_regular hH cA).1
  have int := intervalIntegral.integral_mono_on (μ := volume) hH
    ((dc.mul P.rate_continuous.continuousOn).intervalIntegrable_of_Icc hH)
    (continuous_const.intervalIntegrable 0 H) (g := fun _ => R e)
    (fun t ht => (mul_le_of_le_one_left (rn t) (p1 t ht)).trans (residual t ht))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at int
  change (∫ t in 0..H, P.multiplier t*P.rate t) ≤ H*R e at int
  refine ⟨P,initial.trans (add_le_add le_rfl ee.le),?_,?_,?_⟩
  · change 3*minusOne (a.val-P.read 0)+3*(∫ t in 0..H,P.multiplier t*P.rate t) < ε
    apply lt_of_le_of_lt _ cheap
    change _ ≤ 3*e+3*(H*R e)
    linarith only [xstart,int]
  · exact weight A cA (fun t ht => ⟨tsum_nonneg (fun _ => norm_nonneg _),
      (wiener_gap (P.state t) (u t)).trans ((near t ht).1.le.trans ed.le)⟩)
  · have s (z : State) := (summable_masses z.property.1.1
      (lower_order z.property.1.1 (by decide : 3≤5) z.property.2)).1
    exact (negative_gap (s (P.state H)) (s (u H)) (s (stateDifference (P.state H) (u H)))).trans_lt
      ((X H ⟨hH,le_rfl⟩).trans ee)

theorem finite_completeness (a : State) {ε : ℝ} (he : 0 < ε) :
    ∃ (P : Table) (h : ℚ), 0 < h ∧ sizeAt 5 (P.read 0) ≤ sizeAt 5 a.val+ε ∧
      let p := P.multiplier h
      let C := P.price a h
      let l := max 0 (p*(1-3*minusOne (P.read h))-C)
      let u := min 1 (p+C)
      observable a ∈ Icc l u ∧ u-l < ε := by
  have finish (h : ℚ) (hp : 0 < h) (life : before (PeriodicIVP.flow.limit a) h)
      (cheap : Real.exp (-flowAction a h) < ε/4 ∨ minusOne (PeriodicIVP.flow.value a h).val < ε/12) :
      ∃ P : Table, sizeAt 5 (P.read 0) ≤ sizeAt 5 a.val+ε ∧
        observable a ∈ Icc (max 0 (P.multiplier h*(1-3*minusOne (P.read h))-P.price a h))
          (min 1 (P.multiplier h+P.price a h)) ∧
        min 1 (P.multiplier h+P.price a h)-max 0 (P.multiplier h*(1-3*minusOne (P.read h))-P.price a h) < ε := by
    obtain ⟨P,init,price,weight,mass⟩ := prefix_density a hp.le life (show 0 < ε/12 by positivity)
    have h0 : 0 ≤ (h:ℝ) := by exact_mod_cast hp.le
    have p0 := (pathWeight_pos (fun t => wiener (P.read t)) (h:ℝ)).le
    have cA := (path_masses (P.hilbert_continuous.continuousOn (s := Icc 0 (h:ℝ)))
      (fun t _ => (P.legal t).1) (fun _ _ _ => rfl)).2.1
    have p1 : P.multiplier h ≤ 1 := by
      change pathWeight (fun t => wiener (P.read t)) h ≤ 1
      simpa only [pathWeight_zero] using pathWeight_antitone cA ⟨le_rfl,h0⟩ ⟨h0,le_rfl⟩ h0
    refine ⟨P,by linarith,observable_enclosure a (P.state h) p0 (P.receipt a h0),
      enclosure_width p0 p1 (minusOne_nonneg _) (by linarith) ?_⟩
    rcases cheap with w|x
    · exact Or.inl (by linarith [(abs_lt.mp weight).2])
    · exact Or.inr (by linarith [(abs_lt.mp mass).2])
  cases life : PeriodicIVP.flow.limit a with
  | none =>
    obtain ⟨h,hpos,small⟩ := rational_small_global a life (show 0 < ε/12 by positivity)
    obtain ⟨P,init,mem,width⟩ := finish h hpos (by simp [before,life]) (Or.inr small)
    exact ⟨P,h,hpos,init,mem,width⟩
  | some m =>
    obtain ⟨h,hpos,live,small⟩ := rational_small_breakdown a life (show 0 < ε/4 by positivity)
    obtain ⟨P,init,mem,width⟩ := finish h hpos (by simp [before,life,live]) (Or.inl small)
    exact ⟨P,h,hpos,init,mem,width⟩

/-- There is room for strictly outward rational endpoints at every requested
accuracy. This is an existence statement about the actual finite path charges. -/
theorem rational_enclosures (a : State) {ε : ℝ} (he : 0 < ε) :
    ∃ (P : Table) (h l u : ℚ), 0 < h ∧
      (l:ℝ) < max 0 (P.multiplier h*(1-3*minusOne (P.read h))-P.price a h) ∧
      min 1 (P.multiplier h+P.price a h) < (u:ℝ) ∧
      observable a ∈ Icc (l:ℝ) (u:ℝ) ∧ (u:ℝ)-(l:ℝ) < ε := by
  obtain ⟨P,h,hp,_,mem,width⟩ := finite_completeness a (half_pos he)
  let L := max 0 (P.multiplier h*(1-3*minusOne (P.read h))-P.price a h)
  let U := min 1 (P.multiplier h+P.price a h)
  change observable a ∈ Icc L U at mem
  change U-L < ε/2 at width
  obtain ⟨l,l0,l1⟩ := exists_rat_btwn (show L-ε/4 < L by linarith)
  obtain ⟨u,u0,u1⟩ := exists_rat_btwn (show U < U+ε/4 by linarith)
  exact ⟨P,h,l,u,hp,l1,u0,⟨l1.le.trans mem.1,mem.2.trans u0.le⟩,by linarith⟩

end
end Toromi.Lifetime
