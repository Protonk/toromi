import Toromi.CollectiveShell
import Toromi.FlowEnergy

namespace Toromi.CollectiveShell
open Sobolev PeriodicStability FixedReceiver SignedObservable SuccessorProcedure Finset Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

def annulus (K : ℝ) : Finset Lattice :=
  (cube ⌈2*K⌉₊).filter (fun k => K ≤ length k ∧ length k < 2*K)

theorem mem_annulus {k : Lattice} {K : ℝ} : k ∈ annulus K ↔ K ≤ length k ∧ length k < 2*K := by
  rw [annulus,mem_filter]
  refine ⟨And.right,fun h => ⟨(mem_cube k _).mpr ?_,h⟩⟩
  exact_mod_cast (radius_le k).trans (h.2.le.trans (Nat.le_ceil _))

theorem no_two_low {J : Finset Lattice} {L : ℝ} (cap : ∀ p ∈ J, length p ≤ L)
    (f : Coeffs) {k : Lattice} (gap : 2*L < length k) : bilinear (low J f) (low J f) k = 0 := by
  have tr (a b : Lattice) : length (a+b) ≤ length a+length b := by
    have eq : vector (a+b) = vector a+vector b := by ext i; fin_cases i <;> simp [vector]
    simpa only [length,eq] using norm_add_le (vector a) (vector b)
  have each (p : Lattice) : advectTerm (low J f) (low J f) k p = 0 := by
    by_cases hp : p ∈ J
    · have out : k-p ∉ J := by
        intro h
        have sum := (tr (k-p) p).trans (add_le_add (cap _ h) (cap _ hp))
        rw [sub_add_cancel] at sum
        linarith only [sum,gap]
      simp [advectTerm,low,out]
    · simp [advectTerm,low,hp]
  simp [bilinear,each,projection]

/-- At the borderline output, two low inputs must have the same frequency.
Transversality then kills each ordered advective route before projection. -/
theorem no_two_low_closed {J : Finset Lattice} {L : ℝ} (cap : ∀ p ∈ J, length p ≤ L)
    (f : Coeffs) (trans : ∀ p, inner ℂ (freq p) (f p) = 0)
    {k : Lattice} (gap : 2*L ≤ length k) : bilinear (low J f) (low J f) k = 0 := by
  have same {p q : Lattice} (hp : length p ≤ L) (hq : length q ≤ L) (reach : 2*L ≤ length (p+q)) : p = q := by
    have plus : vector (p+q) = vector p+vector q := by ext i; fin_cases i <;> simp [vector]
    have minus : vector (p-q) = vector p-vector q := by ext i; fin_cases i <;> simp [vector]
    have identity : length (p+q)^2 + length (p-q)^2 = 2*(length p^2 + length q^2) := by
      simpa only [length,plus,minus] using parallelogram_law_with_norm ℝ (vector p) (vector q)
    by_contra ne
    have L0 := (norm_nonneg (vector p)).trans hp
    have spaced := pow_le_pow_left₀ zero_le_one (frequency_gap (sub_ne_zero.mpr ne)) 2
    have p2 : length p^2 ≤ L^2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have q2 : length q^2 ≤ L^2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have k2 : (2*L)^2 ≤ length (p+q)^2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) L0) reach 2
    nlinarith only [identity,spaced,p2,q2,k2]
  have each (p : Lattice) : advectTerm (low J f) (low J f) k p = 0 := by
    by_cases hp : p ∈ J
    · by_cases hq : k-p ∈ J
      · have eq := same (cap _ hq) (cap _ hp) (by simpa only [sub_add_cancel] using gap)
        simp [advectTerm,eq,low,hp,trans]
      · simp [advectTerm,low,hq]
    · simp [advectTerm,low,hp]
  simp [bilinear,each,projection]

theorem split_source (J : Finset Lattice) (symm : ∀ k : Lattice, -k ∈ J ↔ k ∈ J)
    {L : ℝ} (cap : ∀ p ∈ J, length p ≤ L) (f : State) {k : Lattice} (gap : 2*L < length k) :
    bilinear f.val f.val k = mixed (low J f.val) (high J f.val) k +
      bilinear (high J f.val) (high J f.val) k := by
  let w := low J f.val
  let v := high J f.val
  have lw := low_legal J symm f.property.1
  have lv := high_legal J symm f.property.1
  have regs := regular_split J f.property.2
  have piece {x y : Coeffs} (lx : admissible x) (ly : admissible y) (sx : regular 5 x) (sy : regular 5 y) :
      converges x y := convolution_converges (lower_order lx.1 (by decide : 0 ≤ 5) sx) (lower_order ly.1 (by decide : 1 ≤ 5) sy)
  have expansion := subtract_vector_fields w v (piece lw lw regs.1 regs.1) (piece lw lv regs.1 regs.2)
    (piece lv lw regs.2 regs.1) (piece lv lv regs.2 regs.2) k
  have ev : w+v = f.val := by funext p; by_cases hp : p ∈ J <;> simp [w,v,low,high,hp]
  simpa only [ev,w,v,mixed,no_two_low cap f.val gap,sub_zero] using expansion

def heatBlock (S : Finset Lattice) (t : ℝ) (f : Coeffs) : Block S :=
  block S (fun k => Real.exp (-t*length k^2) • f k)

theorem heat_contract {S : Finset Lattice} {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (lower : ∀ k ∈ S, K ≤ length k) (f : Coeffs) :
    ‖heatBlock S t f‖ ≤ Real.exp (-t*K^2)*‖block S f‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [heatBlock,block_sq,mul_pow,block_sq,mul_sum]
  apply sum_le_sum
  intro k hk
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (Real.exp_pos _).le _ 2
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hK (lower k hk) 2) (neg_nonpos.mpr ht))

def increment (S : Finset Lattice) (h : ℝ) (F : ℝ → Coeffs) : Block S :=
  ∫ s in (0:ℝ)..h, heatBlock S (h-s) (F s)

theorem priced_increment {S : Finset Lattice} {K h A : ℝ} (hK : 0 < K) (hh : 0 ≤ h)
    (lower : ∀ k ∈ S, K ≤ length k) (F : ℝ → Coeffs)
    (price : ∀ s ∈ Icc 0 h, ‖block S (F s)‖ ≤ A) :
    ‖increment S h F‖ ≤ A/K^2*(1-Real.exp (-h*K^2)) := by
  let g (s : ℝ) := Real.exp (-(h-s)*K^2)*A
  have gc : Continuous g := by unfold g; fun_prop
  have pay := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => heatBlock S (h-s) (F s)) hh
    (Filter.Eventually.of_forall (fun s (hs : s ∈ Ioc 0 h) =>
      (heat_contract hK.le (sub_nonneg.mpr hs.2) lower (F s)).trans
      (mul_le_mul_of_nonneg_left (price s ⟨hs.1.le,hs.2⟩) (Real.exp_pos _).le))) (gc.intervalIntegrable (μ := volume) ..)
  have deriv (s : ℝ) : HasDerivAt (fun x => Real.exp (-(h-x)*K^2)*(A/K^2)) (g s) s := by
    convert! (((((hasDerivAt_id s).const_sub h).neg.mul_const (K^2)).exp).mul_const (A/K^2)) using 1
    simp [g]
    field_simp
  change ‖increment S h F‖ ≤ ∫ s in (0:ℝ)..h, g s at pay
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s) (gc.intervalIntegrable (μ := volume) ..)] at pay
  simpa only [sub_self,neg_zero,zero_mul,Real.exp_zero,one_mul,sub_zero,mul_sub,mul_one,mul_comm,mul_zero] using pay

/-- Direct increments on an existing flow prefix, with its full L² energy envelope. -/
theorem fixed_low {K h b E : ℝ} (hK : 0 < K) (hh : 0 ≤ h) (J : Finset Lattice)
    (symm : ∀ k : Lattice, -k ∈ J ↔ k ∈ J) (u : ℝ → State)
    (energy : ∀ s ∈ Icc 0 h, (l2 (u (b+s)).val)^2 ≤ E) :
    ‖increment (annulus K) h (fun s => mixed (low J (u (b+s)).val) (high J (u (b+s)).val))‖ ≤
      Real.sqrt J.card*E/K*(1-Real.exp (-h*K^2)) := by
  let F s := mixed (low J (u (b+s)).val) (high J (u (b+s)).val)
  have q := priced_increment hK hh (S := annulus K) (fun _ hk => (mem_annulus.mp hk).1) F
    (A := K*Real.sqrt J.card*E) (fun s hs => (source_bound _ J symm hK.le (fun _ hk => (mem_annulus.mp hk).2.le) _).trans
      (mul_le_mul_of_nonneg_left (energy s hs) (mul_nonneg hK.le (Real.sqrt_nonneg _))))
  convert q using 2
  field_simp

/-- Both constants use the mass at the actual left endpoint of this same strong path. -/
theorem direct_on_flow (v : State) {K b h : ℝ} (hK : 0 < K) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (live : before (PeriodicIVP.flow.limit v) (b+h))
    (J : Finset Lattice) (symm : ∀ k : Lattice, -k ∈ J ↔ k ∈ J) :
    let u := fun s => (PeriodicIVP.flow.value v s).val
    let D := increment (annulus K) h (fun s => mixed (low J (u (b+s))) (high J (u (b+s))))
    let E := (l2 (u b))^2
    ‖D‖ ≤ Real.sqrt J.card*E/K*(1-Real.exp (-h*K^2)) ∧ K*‖D‖^2 ≤ J.card*E^2/K := by
  dsimp only
  let u := PeriodicIVP.flow.value v
  let E := (l2 (u b).val)^2
  let D := increment (annulus K) h (fun s => mixed (low J (u (b+s)).val) (high J (u (b+s)).val))
  have energy (s : ℝ) (hs : s ∈ Icc 0 h) : (l2 (u (b+s)).val)^2 ≤ E :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (FlowEnergy.nonincrease_from v hb (le_add_of_nonneg_right hs.1)
      (fun m hm => (add_le_add le_rfl hs.2).trans_lt (live m hm))) 2
  have bound := fixed_low hK hh J symm u energy
  refine ⟨bound,?_⟩
  have price0 : 0 ≤ Real.sqrt J.card*E/K := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hK.le
  have coarse : ‖D‖ ≤ Real.sqrt J.card*E/K := bound.trans (mul_le_of_le_one_right price0 (by linarith only [Real.exp_pos (-h*K^2)]))
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) coarse 2) hK.le
  change K*‖D‖^2 ≤ J.card*E^2/K
  apply q.trans_eq
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

private theorem mixed_finite (J : Finset Lattice) (f : Coeffs) (k : Lattice) :
    mixed (low J f) (high J f) k =
      projection k (∑ p ∈ J, advectTerm (low J f) (high J f) k p) +
      projection k (∑ p ∈ J, advectTerm (high J f) (low J f) k (k-p)) := by
  simp only [mixed,bilinear]
  congr 2
  · exact tsum_eq_sum (fun p hp => by simp [advectTerm,low,hp])
  · have swap := (Equiv.subLeft k).tsum_eq (fun p => advectTerm (high J f) (low J f) k p)
    rw [←swap]
    exact tsum_eq_sum (fun p hp => by simp [advectTerm,low,hp])

private theorem coefficient_continuous (v : State) {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (life : before (PeriodicIVP.flow.limit v) (b+h)) (k : Lattice) :
    ContinuousOn (fun s => (PeriodicIVP.flow.value v (b+s)).val k) (Icc 0 h) := by
  let eval := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
  have h1 := (eval.continuous.comp_continuousOn (PeriodicIVP.flow.continuous3 v _ (add_nonneg hb hh) life))
  apply (OpeningWeight.shifted_continuous hb h1).congr
  intro s _
  exact (PeriodicL2.unweight_modes (PeriodicIVP.flow.value v (b+s)).property.1.1 (fun _ => rfl) k).symm

private theorem mixed_continuous (J : Finset Lattice) {u : ℝ → Coeffs} {I : Set ℝ}
    (ucont : ∀ k, ContinuousOn (fun s => u s k) I) (k : Lattice) :
    ContinuousOn (fun s => mixed (low J (u s)) (high J (u s)) k) I := by
  have w (p : Lattice) : ContinuousOn (fun s => low J (u s) p) I := by
    by_cases h : p ∈ J <;> simp only [low,h,if_true,if_false] <;> first | exact ucont p | exact continuousOn_const
  have v (p : Lattice) : ContinuousOn (fun s => high J (u s) p) I := by
    by_cases h : p ∈ J <;> simp only [high,h,if_true,if_false] <;> first | exact ucont p | exact continuousOn_const
  have adv {a b : ℝ → Coeffs} (ac : ∀ i, ContinuousOn (fun s => a s i) I)
      (bc : ∀ i, ContinuousOn (fun s => b s i) I) (p : Lattice) :
      ContinuousOn (fun s => advectTerm (a s) (b s) k p) I :=
    (continuousOn_const.mul (continuousOn_const.inner (𝕜 := ℂ) (ac p))).smul (bc _)
  have pc : Continuous (projection k) := by unfold projection; fun_prop
  simp_rw [mixed_finite J]
  exact (pc.comp_continuousOn (continuousOn_finsetSum _ (fun p _ => adv w v p))).add
    (pc.comp_continuousOn (continuousOn_finsetSum _ (fun p _ => adv v w (k-p))))

private theorem heat_continuous {S : Finset Lattice} {h : ℝ} {F : ℝ → Coeffs}
    (hc : ∀ k ∈ S, ContinuousOn (fun s => F s k) (Icc 0 h)) :
    ContinuousOn (fun s => heatBlock S (h-s) (F s)) (Icc 0 h) := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro k
  exact (Continuous.continuousOn (by fun_prop : Continuous (fun s : ℝ => Real.exp (-(h-s)*length k.val^2)))).smul (hc k.val k.property)

theorem remaining_continuous (a : State) {K L b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (live : before (PeriodicIVP.flow.limit a) (b+h)) (J : Finset Lattice)
    (symm : ∀ i : Lattice, -i ∈ J ↔ i ∈ J) (cap : ∀ i ∈ J, length i ≤ L)
    (gap : 2*L < K) {i : Lattice} (hi : i ∈ annulus K) :
    let v := fun s => high J (PeriodicIVP.flow.value a (b+s)).val
    ContinuousOn (fun s => bilinear (v s) (v s) i) (Icc 0 h) := by
  intro v
  have cf := OpeningWeight.shifted_continuous hb (OpeningWeight.force_continuous _ a i (add_nonneg hb hh) live)
  have cm := mixed_continuous J (coefficient_continuous a hb hh live) i
  apply (cf.sub cm).congr
  intro s _
  simp only [Pi.sub_apply]
  rw [split_source J symm cap _ (gap.trans_le (mem_annulus.mp hi).1),add_sub_cancel_left]

theorem read_increment {S : Finset Lattice} {h : ℝ} (hh : 0 ≤ h) (F : ℝ → Coeffs)
    (hc : ∀ k ∈ S, ContinuousOn (fun s => F s k) (Icc 0 h)) (i : S) (test : CVec) :
    quadrature test (increment S h F i) =
      ∫ s in (0:ℝ)..h, Real.exp (-(h-s)*length i.val^2)*quadrature test (F s i.val) := by
  let read := (quadrature test).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : S => CVec) i)
  have eq := read.intervalIntegral_comp_comm ((heat_continuous hc).intervalIntegrable_of_Icc (μ := volume) hh)
  apply eq.symm.trans
  apply intervalIntegral.integral_congr
  intro s _
  change quadrature test (Real.exp (-(h-s)*length i.val^2) • F s i.val) = _
  rw [map_smul,smul_eq_mul]

/-- Fourier Duhamel on the original path, with both mixed orders and the complete remaining convolution. -/
theorem account (a : State) {K L b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (live : before (PeriodicIVP.flow.limit a) (b+h)) (J : Finset Lattice)
    (symm : ∀ i : Lattice, -i ∈ J ↔ i ∈ J) (cap : ∀ i ∈ J, length i ≤ L) (gap : 2*L < K) :
    let u := fun s => (PeriodicIVP.flow.value a s).val
    let w := fun s => low J (u (b+s))
    let v := fun s => high J (u (b+s))
    block (annulus K) (u (b+h)) = heatBlock (annulus K) h (u b) +
      increment (annulus K) h (fun s => mixed (w s) (v s)) +
      increment (annulus K) h (fun s => bilinear (v s) (v s)) := by
  intro u w v
  let S := annulus K
  have piece (i : S) (s : ℝ) := split_source J symm cap (PeriodicIVP.flow.value a (b+s))
    (k := i.val) (gap.trans_le (mem_annulus.mp i.property).1)
  have cm (i : Lattice) := mixed_continuous J (coefficient_continuous a hb hh live) i
  have cr (i : S) := remaining_continuous a hb hh live J symm cap gap i.property
  have mc := heat_continuous (S := S) (F := fun s => mixed (w s) (v s)) (fun i _ => cm i)
  have im := mc.intervalIntegrable_of_Icc (μ := volume) hh
  have rc := heat_continuous (S := S) (F := fun s => bilinear (v s) (v s)) (fun i hi => cr ⟨i,hi⟩)
  have ir := rc.intervalIntegrable_of_Icc (μ := volume) hh
  apply PiLp.ext
  intro i
  let ev := PiLp.proj (𝕜 := ℝ) 2 (fun _ : S => CVec) i
  change u (b+h) i.val = Real.exp (-h*length i.val^2) • u b i.val +
    ev (∫ s in (0:ℝ)..h, heatBlock S (h-s) (mixed (w s) (v s))) +
    ev (∫ s in (0:ℝ)..h, heatBlock S (h-s) (bilinear (v s) (v s)))
  have ie1 : IntervalIntegrable (fun s => ev (heatBlock S (h-s) (mixed (w s) (v s)))) volume 0 h :=
    (ev.continuous.comp_continuousOn mc).intervalIntegrable_of_Icc hh
  have ie2 : IntervalIntegrable (fun s => ev (heatBlock S (h-s) (bilinear (v s) (v s)))) volume 0 h :=
    (ev.continuous.comp_continuousOn rc).intervalIntegrable_of_Icc hh
  rw [←ev.intervalIntegral_comp_comm im,←ev.intervalIntegral_comp_comm ir,add_assoc,
    ←intervalIntegral.integral_add ie1 ie2]
  have form := OpeningWeight.duhamel_from _ a i.val hb hh live
  apply form.trans
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change _ = Real.exp (-(h-s)*length i.val^2) • mixed (w s) (v s) i.val +
    Real.exp (-(h-s)*length i.val^2) • bilinear (v s) (v s) i.val
  exact (congrArg (fun z : CVec => Real.exp (-(h-s)*length i.val^2) • z) (piece i s)).trans (smul_add ..)

end
end Toromi.CollectiveShell
