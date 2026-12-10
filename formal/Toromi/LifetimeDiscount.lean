import Toromi.LifetimeComparison
import Toromi.GlobalControlTime

namespace Toromi.Lifetime
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem abs_right {f : ℝ → ℝ} {c d t : ℝ}
    (h : HasDerivWithinAt f (-c*f t+d) (Ici t) t) :
    ∃ v, HasDerivWithinAt (fun s => |f s|) v (Ici t) t ∧ v ≤ -c*|f t|+|d| := by
  rcases lt_trichotomy (f t) 0 with hn | hz | hp
  · refine ⟨_,h.neg.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici,?_⟩
    · filter_upwards [h.continuousWithinAt.eventually_lt continuousWithinAt_const hn] with s hs
      exact abs_of_neg hs
    · rw [abs_of_neg hn]
      linarith [neg_le_abs d]
  · have dh : HasDerivWithinAt f d (Ioi t) t := by simpa [hz] using h.Ioi_of_Ici
    have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp dh
    refine ⟨|d|,HasDerivWithinAt.Ici_of_Ioi ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mpr ?_),by simp [hz]⟩
    apply lim.abs.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    simp [slope_def_field,hz,abs_div,abs_of_pos (sub_pos.mpr hs)]
  · refine ⟨_,h.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici,?_⟩
    · filter_upwards [continuousWithinAt_const.eventually_lt h.continuousWithinAt hp] with s hs
      exact abs_of_pos hs
    · rw [abs_of_pos hp]
      linarith [le_abs_self d]

/-- A right differentiable upper support suffices even where the mass itself
has only an integral inequality. -/
private theorem integrate_support {a b : ℝ} (ab : a ≤ b) {f g : ℝ → ℝ}
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (touch : ∀ t ∈ Ico a b, ∃ (F : ℝ → ℝ) (v : ℝ),
      F t = f t ∧ (∀ s ∈ Icc t b, f s ≤ F s) ∧ HasDerivWithinAt F v (Ici t) t ∧ v ≤ g t) :
    f b ≤ f a + ∫ t in a..b, g t := by
  let G := IccExtend ab (fun r : Icc a b => g r)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have agree (s : ℝ) (hs : s ∈ Icc a b) : G s = g s := IccExtend_of_mem ab _ hs
  let B (s : ℝ) := f a + ∫ r in a..s, G r
  have dB (s : ℝ) : HasDerivAt B (G s) s :=
    (intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable a s)
      cG.stronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt).const_add _
  have fence := image_le_of_liminf_slope_right_le_deriv_boundary (B := B) (B' := G)
    cf (by simp [B]) (continuous_iff_continuousAt.mpr (fun s => (dB s).continuousAt)).continuousOn
    (fun t _ => (dB t).hasDerivWithinAt) (by
      intro t ht r hr
      obtain ⟨F,v,eqt,bd,der,dle⟩ := touch t ht
      rw [agree t ⟨ht.1,ht.2.le⟩] at hr
      have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp der.Ioi_of_Ici
      apply Filter.Eventually.frequently
      filter_upwards [lim.eventually_lt_const (lt_of_le_of_lt dle hr),self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs (gt : t < s) (ltb : s < b)
      apply lt_of_le_of_lt _ hs
      rw [slope_def_field,slope_def_field,eqt]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (bd s ⟨gt.le,ltb.le⟩) _) (sub_nonneg.mpr gt.le))
    (show b ∈ Icc a b from ⟨ab,le_rfl⟩)
  change f b ≤ f a + ∫ s in a..b, G s at fence
  rwa [intervalIntegral.integral_congr (g := g) (by rw [uIcc_of_le ab]; exact agree)] at fence

/-- The stopped, discounted comparison on one attained prefix. The input
mass estimate is integrated on subintervals; no differentiability of the
infinite Wiener mass at a zero is presumed. -/
theorem stopped_discount {T : ℝ} (hT : 0 ≤ T) (A U x y z r p q : ℝ → ℝ)
    (cA : ContinuousOn A (Icc 0 T)) (cx : ContinuousOn x (Icc 0 T))
    (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (cr : ContinuousOn r (Icc 0 T)) (cp : ContinuousOn p (Icc 0 T)) (cq : ContinuousOn q (Icc 0 T))
    (initP : p 0 = 1) (initQ : q 0 = 1)
    (nn : ∀ s ∈ Icc 0 T, 0 ≤ A s ∧ 0 ≤ U s ∧ 0 ≤ x s ∧ 0 ≤ y s ∧ 0 ≤ z s ∧ 0 ≤ p s)
    (interp : ∀ s ∈ Icc 0 T, y s^2 ≤ x s*z s ∧ |U s-A s| ≤ y s ∧ x s ≤ 1/3)
    (dp : ∀ s ∈ Ico 0 T, HasDerivWithinAt p (-(A s)^2*p s) (Ici s) s)
    (dq : ∀ s ∈ Ico 0 T, HasDerivWithinAt q (-(U s)^2*q s) (Ici s) s)
    (increment : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      x t + (∫ w in s..t, z w) ≤ x s + ∫ w in s..t, A w*y w+y w^2/2+r w) :
    |p T-q T|+3*p T*x T ≤ 3*x 0 + ∫ t in 0..T, 3*p t*r t := by
  let g (s : ℝ) := A s*y s+y s^2/2+r s-z s
  have cg : ContinuousOn g (Icc 0 T) := (((cA.mul cy).add ((cy.pow 2).div_const 2)).add cr).sub cz
  let G := IccExtend hT (fun s : Icc 0 T => g s)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have agree (s : ℝ) (hs : s ∈ Icc 0 T) : G s = g s := IccExtend_of_mem hT _ hs
  let D (s : ℝ) := |p s-q s|
  let f (s : ℝ) := D s+3*p s*x s
  have cf : ContinuousOn f (Icc 0 T) := (cp.sub cq).abs.add ((continuousOn_const.mul cp).mul cx)
  have est := integrate_support (f := f) (g := fun t => 3*p t*r t) hT cf
    ((continuousOn_const.mul cp).mul cr) (by
    intro s hs
    have mem : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
    obtain ⟨na,nu,nx,ny,nz,np⟩ := nn s mem
    obtain ⟨hi,gap,cap⟩ := interp s mem
    have hd : HasDerivWithinAt (fun t => p t-q t)
        (-(U s)^2*(p s-q s)+p s*(U s^2-A s^2)) (Ici s) s := by
      have e : -(U s)^2*(p s-q s)+p s*(U s^2-A s^2) = -(A s)^2*p s - (-(U s)^2*q s) := by ring
      rw [e]
      exact (dp s hs).sub (dq s hs)
    obtain ⟨d,dd,bd⟩ := abs_right hd
    have diff : |U s^2-A s^2| ≤ y s*(2*A s+y s) := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg nu na)]
      rw [mul_comm (U s+A s)]
      apply mul_le_mul gap _ (add_nonneg nu na) ny
      linarith [(abs_le.mp gap).2]
    have db : d ≤ p s*(2*A s*y s+y s^2) := by
      rw [abs_mul,abs_of_nonneg np] at bd
      nlinarith only [bd,mul_le_mul_of_nonneg_left diff np,
        mul_nonneg (sq_nonneg (U s)) (abs_nonneg (p s-q s))]
    let X (t : ℝ) := x s+∫ w in s..t, G w
    have Xs : X s = x s := by simp [X]
    have dX : HasDerivWithinAt X (g s) (Ici s) s := by
      rw [←agree s mem]
      exact ((intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable s s)
        cG.stronglyMeasurable.stronglyMeasurableAtFilter cG.continuousAt).const_add _).hasDerivWithinAt
    have dom (t : ℝ) (ht : t ∈ Icc s T) : x t ≤ X t := by
      have subI : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
      have eqg : (∫ w in s..t, G w) = ∫ w in s..t, g w := intervalIntegral.integral_congr (by
        rw [uIcc_of_le ht.1]; exact fun w hw => agree w (subI hw))
      simp only [X,eqg,g]
      rw [intervalIntegral.integral_sub (f := fun w => A w*y w+y w^2/2+r w) (g := z)
        (((((cA.mul cy).add ((cy.pow 2).div_const 2)).add cr).mono subI).intervalIntegrable_of_Icc ht.1)
        ((cz.mono subI).intervalIntegrable_of_Icc ht.1)]
      linarith only [increment s t hs.1 ht.1 ht.2]
    refine ⟨fun t => D t+3*p t*X t,_,by simp [f,Xs],?_,dd.add (((dp s hs).const_mul 3).mul dX),?_⟩
    · intro t ht
      exact add_le_add (le_refl (D t)) (mul_le_mul_of_nonneg_left (dom t ht)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (nn t ⟨hs.1.trans ht.1,ht.2⟩).2.2.2.2.2))
    · rw [Xs]
      dsimp only [g]
      have absb := comparison_absorption na ny nx nz hi cap
      nlinarith only [db,mul_le_mul_of_nonneg_left absb np,mul_nonneg np nz])
  simpa [f,D,initP,initQ] using est

end
end Toromi.Lifetime
