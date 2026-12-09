import Toromi.MildRegularity
import Toromi.HeatGenerator
import Toromi.StrongRestart
import Toromi.H5Translation

namespace Toromi.MildStrongTime
open Sobolev PeriodicStability MildRegularity MildEquation LocalH3 MildState MildRestart TimeDuhamel
open Filter Set Real MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def average (F : ℝ → Hilbert) (t h : ℝ) :=
  ∫ z in (0:ℝ)..1, heatMap (h*(1-z)) (F (t+h*z))

private theorem integrand_continuous {F : ℝ → Hilbert} (hF : Continuous F) (t : ℝ) :
    Continuous (fun p : ℝ × ℝ => heatMap (p.1*(1-p.2)) (F (t+p.1*p.2))) := by
  apply HeatGenerator.joint.comp (f := fun p : ℝ × ℝ => (p.1*(1-p.2),F (t+p.1*p.2)))
  exact (continuous_fst.mul (continuous_const.sub continuous_snd)).prodMk
    (hF.comp (continuous_const.add (continuous_fst.mul continuous_snd)))

theorem average_continuous {F : ℝ → Hilbert} (hF : Continuous F) (t : ℝ) :
    Continuous (average F t) := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (integrand_continuous hF t) _ _

theorem average_zero (F : ℝ → Hilbert) (t : ℝ) : average F t 0 = F t := by
  simp [average,heatMap_zero]

private theorem exponential_lag {t h : ℝ} (k : Lattice) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    heatFactor (h*(1-z)) k = Real.exp (-(t+h)*length k^2) * Real.exp ((t+h*z)*length k^2) := by
  rw [heatFactor,max_eq_left (mul_nonneg hh (sub_nonneg.mpr hz.2)),←Real.exp_add]
  congr 1
  ring

private theorem average_mode {F : ℝ → Hilbert} (hF : Continuous F) (t h : ℝ) (hp : 0 ≤ h) (k : Lattice) :
    (h • average F t h : Hilbert) k = Real.exp (-(t+h)*length k^2) •
      ∫ s in t..t+h, Real.exp (s*length k^2) • F s k := by
  let E : Hilbert →L[ℝ] CVec := lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k
  let f (s : ℝ) := Real.exp (s*length k^2) • F s k
  have pairMap : Continuous (fun z : ℝ => (h,z)) := continuous_const.prodMk continuous_id
  have hc := (integrand_continuous hF t).comp pairMap
  change Continuous (fun z : ℝ => heatMap (h*(1-z)) (F (t+h*z))) at hc
  have eq : (average F t h) k = Real.exp (-(t+h)*length k^2) • ∫ z in (0:ℝ)..1, f (t+h*z) := by
    change E (∫ z in (0:ℝ)..1, _) = _
    rw [←E.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1),←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro z hz
    change heatFactor (h*(1-z)) k • F (t+h*z) k = _
    rw [exponential_lag k z (by simpa only [uIcc_of_le zero_le_one] using hz) hp]
    exact mul_smul ..
  change h • (average F t h) k = _
  rw [eq,smul_comm h (Real.exp _),intervalIntegral.smul_integral_comp_add_mul]
  simp [f]

/-- Restart the same mild solution at an interior physical time by splitting its
integral. The transformed last integral has a continuous H³ forcing integrand. -/
theorem shifted {T : ℝ} (hT : 0 ≤ T) (a : State) (u : Path State T)
    (mild : u = free a T + integrate hT kernel u u) (t h : ℝ) (ht : t ∈ Icc 0 T)
    (hh : 0 ≤ h) (endTime : t+h ≤ T) (F : ℝ → Hilbert) (hF : Continuous F)
    (mode : ∀ s k, F s k = force k (atTime hT u s)) :
    (atTime hT u (t+h)).val = heatMap h (atTime hT u t).val + h • average F t h := by
  apply lp.ext
  funext k
  let f (s : ℝ) := Real.exp (s*length k^2) • force k (atTime hT u s)
  have cf : Continuous f := (Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
    ((continuous_force k).comp (continuous_atTime hT u))
  have lt : t+h ∈ Icc 0 T := ⟨add_nonneg ht.1 hh,endTime⟩
  have left := variation hT a u mild k lt
  have earlier := variation hT a u mild k ht
  change evaluation k (atTime hT u (t+h)) =
    heatFactor h k • evaluation k (atTime hT u t) + (h • average F t h : Hilbert) k
  rw [left,earlier,average_mode hF t h hh k,heatFactor,max_eq_left hh]
  simp_rw [mode]
  rw [smul_smul,←Real.exp_add,show -h*length k^2 + -t*length k^2 = -(t+h)*length k^2 by ring, ←smul_add]
  congr 1
  change evaluation k a + (∫ s in (0:ℝ)..t+h, f s) =
    (evaluation k a + (∫ s in (0:ℝ)..t, f s)) + ∫ s in t..t+h, f s
  rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 t)
    (cf.intervalIntegrable t (t+h))]

/-- On a path with continuous H³ nonlinearity, the complete differential equation
in the Hilbert norm follows at each time where its Laplacian belongs to H³. -/
theorem time_derivative {T : ℝ} (hT : 0 ≤ T) (a : State) (u : Path State T)
    (mild : u = free a T + integrate hT kernel u u) {t : ℝ} (ht : t ∈ Ico 0 T)
    (F : ℝ → Hilbert) (hF : Continuous F) (mode : ∀ s k, F s k = force k (atTime hT u s))
    (D : Hilbert) (lap : ∀ k, D k = (-(length k)^2 : ℝ) • (atTime hT u t).val k) :
    HasDerivWithinAt (fun y => (atTime hT u y).val) (D+F t) (Ici t) t := by
  let X := (atTime hT u t).val
  have step : Tendsto (fun y : ℝ => y-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have d : Continuous (fun y : ℝ => y-t) := continuous_id.sub continuous_const
      simpa only [sub_self] using (d.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : t < y)
      exact sub_pos.mpr hy
  have avg := ((average_continuous hF t).tendsto 0).comp (step.mono_right nhdsWithin_le_nhds)
  rw [average_zero] at avg
  have limit := ((HeatGenerator.right X D lap).comp step).add avg
  have rem : Ici t \ {t} = Ioi t := by ext s; change (t ≤ s ∧ s ≠ t) ↔ t < s; exact ⟨fun h => h.1.lt_of_ne' h.2,fun h => ⟨h.le,h.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,rem]
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with y (hpos : t < y) (hy : y < T)
  let h := y-t
  have pos : 0 < h := sub_pos.mpr hpos
  have ty : t+h = y := by dsimp [h]; ring
  have sh := shifted hT a u mild t h ⟨ht.1,ht.2.le⟩ pos.le (ty.le.trans hy.le) F hF mode
  rw [ty] at sh
  change h⁻¹ • (heatMap h X - X) + average F t h = slope _ t y
  rw [slope_def_module,sh]
  change _ = h⁻¹ • ((heatMap h X + h • average F t h)-X)
  rw [add_sub_right_comm,smul_add,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]

private theorem norm_four_continuous {u : ℝ → State} (hu : Continuous u) {C : ℝ}
    (high : ∀ t, regular 5 (raw (u t)) ∧ sizeAt 5 (raw (u t)) ≤ C) :
    Continuous (fun t => sizeAt 4 (raw (u t))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (fourth_continuous hu high t)
  intro s
  have four (x) := lower_order (raw_admissible (u x)).1 (by decide : 4 ≤ 5) (high x).1
  let X := pack 4 _ (four s)
  let Y := pack 4 _ (four t)
  have d (k : Lattice) : (X-Y) k = weighted 4 (raw (u s-u t)) k := by
    change weighted 4 (raw (u s)) k-weighted 4 (raw (u t)) k=_
    rw [raw_sub]
    exact (smul_sub ..).symm
  change ‖sizeAt 4 (raw (u s)) - sizeAt 4 (raw (u t))‖ ≤ _
  rw [←weighted_norm X (fun _ => rfl),←weighted_norm Y (fun _ => rfl),←weighted_norm _ d,Real.norm_eq_abs]
  exact abs_norm_sub_norm_le ..

theorem strong_law {T : ℝ} (hT : 0 ≤ T) (a : State) (u : Path State T)
    (mild : u = free a T + integrate hT kernel u u) {C : ℝ}
    (high : ∀ x, regular 5 (raw (u x)) ∧ sizeAt 5 (raw (u x)) ≤ C) {t : ℝ} (ht : t ∈ Ico 0 T) :
    StrongRestart.law (fun s => (atTime hT u s).val) t := by
  let Y := atTime hT u
  have cy : Continuous Y := continuous_atTime hT u
  have hy (s : ℝ) : regular 5 (raw (Y s)) ∧ sizeAt 5 (raw (Y s)) ≤ C := high _
  have hr (s : ℝ) := lower_order (raw_admissible (Y s)).1 (by decide : 4 ≤ 5) (hy s).1
  let F (s : ℝ) := MildRegularity.nonlinear (Y s) (Y s) (hr s)
  have cF : Continuous F := continuous_nonlinear cy hy
  let D := -pack 5 (raw (Y t)) (hy t).1
  have lap (k) : D k = (-(length k)^2 : ℝ) • (Y t).val k := by
    change -(length k^5 • raw (Y t) k) = _
    rw [←raw_modes (Y t),weighted,smul_smul,neg_mul,neg_smul]
    congr 2
    ring
  have forceEq (s k) : F s k = force k (Y s) := nonlinear_mode _ _ _ _
  have der := time_derivative hT a u mild ht F cF forceEq D lap
  refine ⟨(continuous_subtype_val.comp cy).continuousAt,?_,⟨?_⟩⟩
  · exact (norm_four_continuous cy hy).continuousAt
  · exact {
      legal := raw_admissible (Y t), spatial := (hy t).1
      mode := fun k => (raw_modes _ _).symm
      du := D + F t, right := der
      equation := fun k => by
        change D k + F t k = length k^3 • ((1:ℝ) • ((-(length k)^2 : ℝ) • raw (Y t) k) +
          bilinear (raw (Y t)) (raw (Y t)) k)
        rw [lap,forceEq,force_mode,one_smul,smul_add]
        apply congrArg (fun x : CVec => x + weighted 3 (bilinear (raw (Y t)) (raw (Y t))) k)
        rw [←raw_modes (Y t) k,weighted,smul_comm (length k^3) (-(length k)^2)] }

private theorem translated {U : ℝ → Hilbert} {t s : ℝ} (old : StrongRestart.law U (t-s)) :
    StrongRestart.law (fun y => U (y-s)) t := by
  have shift : Continuous (fun y : ℝ => y-s) := continuous_id.sub continuous_const
  obtain ⟨cont,cont4,⟨st⟩⟩ := old
  refine ⟨cont.comp (f := fun y => y-s) shift.continuousAt,
    cont4.comp (f := fun y => y-s) shift.continuousAt,⟨?_⟩⟩
  exact { legal := st.legal, spatial := st.spatial, mode := st.mode
          du := st.du, equation := st.equation
          right := by
            have d : HasDerivWithinAt (fun y : ℝ => y-s) 1 (Ici t) t :=
              ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
            have hd := st.right.scomp t d (fun y (hy : t ≤ y) => sub_le_sub_right hy s)
            rw [one_smul] at hd
            exact hd }

/-- Two spatial derivatives persist throughout the H³ existence time. -/
def Persistence := ∀ {B : ℝ} (a : State) (hB : ‖a‖ ≤ B), regular 5 (raw a) →
    ∀ u : Path State (time B), ‖u‖ ≤ 2*(1+B) →
    u = free a (time B) + integrate (time_pos ((norm_nonneg a).trans hB)).le kernel u u →
    ∃ C : ℝ, ∀ t, regular 5 (raw (u t)) ∧ sizeAt 5 (raw (u t)) ≤ C

theorem uniform_from_persistence (persists : Persistence) : StrongRestart.UniformLocal := by
  intro B hB start v data bound
  let a : State := packed _ (lower_order data.1.1 (by decide : 3 ≤ 5) data.2.1) data.1
  have eq : a.val=v := lp.ext (funext fun k => (data.2.2 k).symm)
  have rawEq : raw a = StrongRestart.field v := by rw [←eq]; rfl
  have aB : ‖a‖ ≤ B := by change ‖a.val‖ ≤ B; rw [eq]; exact bound
  obtain ⟨u,⟨budget,mild⟩,_⟩ := local_solution a aB
  obtain ⟨C,hi⟩ := persists a aB (rawEq ▸ data.2.1) u budget mild
  let Y (s : ℝ) := (atTime (time_pos hB).le u s).val
  refine ⟨fun s => Y (s-start),?_,?_⟩
  · change Y (start-start)=v
    rw [sub_self]
    change (u (projIcc 0 _ (time_pos hB).le 0)).val = v
    rw [projIcc_of_mem _ (show (0:ℝ) ∈ Icc 0 (time B) from ⟨le_rfl,(time_pos hB).le⟩),
      initial a hB u mild,eq]
  · intro t ht
    apply translated
    exact strong_law (time_pos hB).le a u mild hi ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩

/-- The required uniform restart time for the actual unforced strong Fourier law. -/
theorem uniform_local : StrongRestart.UniformLocal :=
  uniform_from_persistence fun a hB reg _u hu mild =>
    H5Translation.persistence ((norm_nonneg a).trans hB) reg hu mild

end
end Toromi.MildStrongTime
