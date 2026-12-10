import Toromi.OpeningWeightFlow

namespace Toromi.OpeningWeight
open Sobolev PeriodicStability EndpointConversion SuccessorProcedure SuccessorBudget
open SameSolution Finset Set Real MeasureTheory
noncomputable section

private theorem initial (S : Finset Lattice) (N : ℕ) :
    (∑ k ∈ S, weightedRow N original.val k) ≤ 8 := by
  let a := ThreeShear.input 2
  let keys₀ := ((keys a).map seat).toFinset
  let m (k : Lattice) : ℚ := 2^(l1Length k) * ThreeShear.mass (coeff a (wave k))
  have outside (k : Lattice) (hk : k ∉ keys₀) : coefficients a k = 0 := by
    apply coefficients_zero _ _ (coeff_outside _ _ ?_)
    intro h
    obtain ⟨w,mem,keyeq⟩ := List.mem_map.mp h
    apply hk
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨w.k,?_,?_⟩
    · simp only [keys,List.mem_reverse,List.mem_dedup,List.mem_flatMap]
      exact ⟨w,mem,.head _⟩
    · rw [keyeq]; rfl
  have numer : (∑ k ∈ keys₀, m k) = 8 := by decide +kernel
  have row (k : Lattice) : weightedRow N original.val k ≤ if k ∈ keys₀ then (m k : ℝ) else 0 := by
    change cap N k * ‖coefficients a k‖ ≤ _
    split
    · have c : cap N k ≤ (2:ℝ)^l1Length k := pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
      dsimp only [m]; push_cast
      exact mul_le_mul c (packed_mass _) (norm_nonneg _) (by positivity)
    · rename_i hk; simp [outside k hk]
  have nonneg (k) : 0 ≤ (m k : ℝ) := (by
    dsimp [m]; push_cast; exact mul_nonneg (by positivity) ((norm_nonneg _).trans (packed_mass _)))
  calc _ ≤ ∑ k ∈ S, if k ∈ keys₀ then (m k : ℝ) else 0 := Finset.sum_le_sum (fun k _ => row k)
       _ = ∑ k ∈ S.filter (· ∈ keys₀), (m k : ℝ) := (Finset.sum_filter ..).symm
       _ ≤ ∑ k ∈ keys₀, (m k : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
             (fun _ h => (mem_filter.mp h).2) (fun k _ _ => nonneg k)
       _ = 8 := by exact_mod_cast numer

private def power (x : ℝ) := x ^ (-(1/2):ℝ)

private theorem kernel_int (B T : ℝ) :
    IntervalIntegrable (fun s => (B^2/2)*power (T-s)) volume 0 T ∧
    (∫ s in (0:ℝ)..T, (B^2/2)*power (T-s)) = B^2*sqrt T := by
  have pi : IntervalIntegrable power volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (-(1/2):ℝ))
  have h : IntervalIntegrable (fun s => power (T-s)) volume 0 T := by
    simpa using (pi.comp_sub_left T).symm
  refine ⟨h.const_mul _,?_⟩
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero,power]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.sqrt_eq_rpow]
  ring

private theorem actual_summable (N : ℕ) (v : State) : Summable (weightedRow N v.val) := by
  have eq : (fun k => PeriodicL2.unweight (hilbert3 v) k) = v.val :=
    funext (PeriodicL2.unweight_modes v.property.1.1 (fun _ => rfl))
  rw [←eq]
  exact cap_summable N _

/-- On an interval where the cap stays below B, all ordered nonlinear fibers cost
at most B²√T in addition to the actual capped reading at the physical starting time. -/
private theorem spend (M : MaximalIVP) (v : State) (N : ℕ) {start T A B : ℝ} (ha : 0 ≤ start) (t0 : 0 ≤ T)
    (life : before (M.limit v) (start+T)) (anchor : amount N (M.value v start).val ≤ A)
    (bounded : ∀ s ∈ Icc 0 T, amount N (M.value v (start+s)).val ≤ B) :
    amount N (M.value v (start+T)).val ≤ A+B^2*sqrt T := by
  let u (s : ℝ) := (M.value v (start+s)).val
  let conv (k : Lattice) (s : ℝ) := exp (-(T-s)*length k^2) • bilinear (u s) (u s) k
  let g (k : Lattice) (s : ℝ) := cap N k * ‖conv k s‖
  have gc (k : Lattice) : ContinuousOn (g k) (Icc 0 T) := by
    have scalar : Continuous (fun s : ℝ => exp (-(T-s)*length k^2)) := by fun_prop
    have c := scalar.continuousOn.smul (shifted_continuous ha (force_continuous M v k (add_nonneg ha t0) life))
    exact continuousOn_const.mul c.norm
  have per (k : Lattice) : weightedRow N (u T) k ≤ weightedRow N (M.value v start).val k + ∫ s in (0:ℝ)..T, g k s := by
    have raw := duhamel_from M v k ha t0 life
    have small : exp (-T*length k^2) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t0) (sq_nonneg _))
    have free : ‖exp (-T*length k^2) • (M.value v start).val k‖ ≤ ‖(M.value v start).val k‖ := by
      rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) small
    have bound := (norm_add_le (exp (-T*length k^2) • (M.value v start).val k) (∫ s in (0:ℝ)..T, conv k s)).trans
      (add_le_add free (intervalIntegral.norm_integral_le_integral_norm t0))
    change u T k = _ + ∫ s in (0:ℝ)..T, conv k s at raw
    rw [←raw] at bound
    simpa only [weightedRow,g,mul_add,intervalIntegral.integral_const_mul] using
      mul_le_mul_of_nonneg_left bound (cap_nonneg N k)
  have patch (S : Finset Lattice) : (∑ k ∈ S, weightedRow N (u T) k) ≤ A+B^2*sqrt T := by
    have summed := Finset.sum_le_sum (s := S) (fun k _ => per k)
    rw [Finset.sum_add_distrib,←intervalIntegral.integral_finsetSum
      (fun k (_ : k ∈ S) => (gc k).intervalIntegrable_of_Icc t0)] at summed
    have anchorPatch := (actual_summable N (M.value v start)).sum_le_tsum S
      (fun k _ => mul_nonneg (cap_nonneg N k) (norm_nonneg _))
    apply summed.trans (add_le_add (anchorPatch.trans anchor) ?_)
    rw [← (kernel_int B T).2]
    apply intervalIntegral.integral_mono_on_of_le_Ioo t0
      ((continuousOn_finsetSum S (fun k _ => gc k)).intervalIntegrable_of_Icc t0) (kernel_int B T).1
    intro s hs
    let lag := T-s
    have pos : 0 < lag := sub_pos.mpr hs.2
    have reg := lower_order (M.value v (start+s)).property.1.1 (by decide : 0 ≤ 5) (M.value v (start+s)).property.2
    have factor : power lag = 1/sqrt lag := by rw [power,Real.rpow_neg pos.le,←Real.sqrt_eq_rpow,one_div]
    have perMode (k : Lattice) : g k s ≤ (power lag/2)*(cap N k*LocalH3.envelope (u s) (u s) k) := by
      have bk := LocalH3.pointwise reg reg (M.value v (start+s)).property.1.2.2 k
      have hk := SuccessorBudget.heat_gain pos (length k)
      have env : 0 ≤ LocalH3.envelope (u s) (u s) k :=
        tsum_nonneg (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      change cap N k * ‖exp (-lag*length k^2) • bilinear (u s) (u s) k‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,factor,div_div, mul_comm (sqrt lag) 2]
      rw [←neg_mul] at hk
      have e := mul_le_mul_of_nonneg_left bk (exp_pos (-lag*length k^2)).le
      calc _ ≤ cap N k * (exp (-lag*length k^2) * (length k * LocalH3.envelope (u s) (u s) k)) :=
                 mul_le_mul_of_nonneg_left e (cap_nonneg N k)
           _ = (length k * exp (-lag*length k^2)) * (cap N k * LocalH3.envelope (u s) (u s) k) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hk (mul_nonneg (cap_nonneg N k) env)
    have total := (Finset.sum_le_sum (s := S) fun k _ => perMode k).trans_eq (Finset.mul_sum ..).symm
    have av := envelope_patch N (u s) (actual_summable N (M.value v (start+s))) S
    have bound := pow_le_pow_left₀ (amount_nonneg N (u s)) (bounded s ⟨hs.1.le,hs.2.le⟩) 2
    have pn : 0 ≤ power lag/2 := by rw [factor]; positivity
    exact total.trans ((mul_le_mul_of_nonneg_left (av.trans bound) pn).trans_eq (by dsimp [lag]; ring))
  exact Real.tsum_le_of_sum_le (fun k => mul_nonneg (cap_nonneg N k) (norm_nonneg _)) patch

private theorem earlier {l : Option ℝ} {a b : ℝ} (h : before l b) (ab : a ≤ b) : before l a :=
  fun m hm => ab.trans_lt (h m hm)

private theorem first_contact (M : MaximalIVP) (v : State) (N : ℕ) {start T A B : ℝ}
    (ha : 0 ≤ start) (t0 : 0 ≤ T) (life : before (M.limit v) (start+T))
    (anchor : amount N (M.value v start).val ≤ A) (startRoom : A < B) (budget : A+B^2*sqrt T < B) :
    amount N (M.value v (start+T)).val ≤ B := by
  let F (s : ℝ) := amount N (M.value v (start+s)).val
  have cont : ContinuousOn F (Icc 0 T) := shifted_continuous ha (capped_path M v N (add_nonneg ha t0) life)
  have opening : F 0 ≤ A := by simpa [F] using anchor
  by_contra! exceeds
  change B < F T at exceeds
  have cross {x : ℝ} (hx : x ∈ Icc 0 T) (above : B ≤ F x) : ∃ z ∈ Icc 0 x, F z = B :=
    intermediate_value_Icc hx.1 (cont.mono (Icc_subset_Icc le_rfl hx.2)) ⟨by linarith,above⟩
  let C := Icc 0 T ∩ F ⁻¹' ({B} : Set ℝ)
  have compact : IsCompact C := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x,hx,hx'⟩ := cross ⟨t0,le_rfl⟩ exceeds.le
  have nonempty : C.Nonempty := ⟨x,hx,hx'⟩
  obtain ⟨s,hs,hmin⟩ := compact.exists_isMinOn nonempty continuousOn_id
  have sh : s ∈ Icc 0 T := hs.1
  have eq : F s = B := hs.2
  have beforeB (x : ℝ) (hx : x ∈ Icc 0 s) : F x ≤ B := by
    by_contra! large
    obtain ⟨z,hz,hit⟩ := cross ⟨hx.1,hx.2.trans sh.2⟩ large.le
    have min : s ≤ z := hmin (show z ∈ C from ⟨⟨hz.1,hz.2.trans (hx.2.trans sh.2)⟩,hit⟩)
    have same : z = x := le_antisymm hz.2 (hx.2.trans min)
    exact large.ne' (same ▸ hit)
  have spent := spend M v N ha sh.1 (earlier life (add_le_add le_rfl sh.2)) anchor beforeB
  change F s ≤ _ at spent
  have cost := mul_le_mul_of_nonneg_left (sqrt_le_sqrt sh.2) (sq_nonneg B)
  linarith

private theorem time_budget {s : ℝ} (t : s ≤ 2*tau) : sqrt s ≤ 1/128 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [tau] at t ⊢; exact t⟩

theorem capped_bound (M : MaximalIVP) (N : ℕ) {T : ℝ} (t0 : 0 ≤ T) (hT : T ≤ 2*tau)
    (life : before (M.limit original) T) : amount N (M.value original T).val ≤ 16 := by
  have start : amount N (M.value original 0).val ≤ 8 := by
    rw [M.initial]
    exact Real.tsum_le_of_sum_le (fun k => mul_nonneg (cap_nonneg N k) (norm_nonneg _)) (fun S => initial S N)
  simpa only [zero_add] using first_contact M original N (start := 0) le_rfl t0 (by simpa using life) start
    (by norm_num : (8:ℝ) < 16) (by linarith [time_budget hT])

/-- Every signed finite patch is eventually uncapped. -/
private theorem uncap (v : State) {B : ℝ} (caps : ∀ N, amount N v.val ≤ B) :
    Summable (EndpointConversion.weighted v.val) ∧ (∑' k, EndpointConversion.weighted v.val k) ≤ B := by
  have nn (k : Lattice) : 0 ≤ EndpointConversion.weighted v.val k := mul_nonneg (by positivity) (norm_nonneg _)
  have patch (S : Finset Lattice) : (∑ k ∈ S, EndpointConversion.weighted v.val k) ≤ B := by
    let N := S.sup l1Length
    have eq := Finset.sum_congr (s₁ := S) (s₂ := S) (g := weightedRow N v.val) rfl
      (fun k hk => show EndpointConversion.weighted v.val k = _ by
        simp only [EndpointConversion.weighted,weightedRow,cap,min_eq_left (show l1Length k ≤ N from le_sup hk)])
    rw [eq]
    exact ((actual_summable N v).sum_le_tsum S (fun k _ => mul_nonneg (cap_nonneg N k) (norm_nonneg _))).trans
      (caps N)
  exact ⟨summable_of_sum_le nn patch,Real.tsum_le_of_sum_le nn patch⟩

theorem on_prefix (M : MaximalIVP) {T : ℝ} (t0 : 0 ≤ T) (hT : T ≤ 2*tau)
    (life : before (M.limit original) T) :
    Summable (EndpointConversion.weighted (M.value original T).val) ∧
      (∑' k, EndpointConversion.weighted (M.value original T).val k) ≤ 16 :=
  uncap _ (fun N => capped_bound M N t0 hT life)

private theorem analytic_h3 (v : Coeffs) {B : ℝ} (w : Summable (EndpointConversion.weighted v))
    (norm : (∑' k, EndpointConversion.weighted v k) ≤ B) : sizeAt 3 v ≤ 4*B := by
  have nn (k : Lattice) : 0 ≤ profile 3 v k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have point (k : Lattice) : profile 3 v k ≤ 4 * EndpointConversion.weighted v k := by
    let m := l1Length k
    have rat : ratio m ≤ 4 := by
      by_cases hm : 4 ≤ m
      · exact (ratio_le 4 m (by decide) hm).trans (by norm_num [ratio])
      · interval_cases m <;> norm_num [ratio]
    have cmp := (div_le_iff₀ (show 0 < (2:ℝ)^m by positivity)).mp rat
    have freq := (pow_le_pow_left₀ (show 0 ≤ length k from norm_nonneg _) (euclidean_le_l1 k) 3).trans cmp
    simpa only [profile,EndpointConversion.weighted,m,mul_assoc] using mul_le_mul_of_nonneg_right freq (norm_nonneg (v k))
  have summ := Summable.of_nonneg_of_le nn point (w.mul_left 4)
  have bound := summ.tsum_le_tsum point (w.mul_left 4)
  rw [tsum_mul_left] at bound
  have h : (∑' k, profile 3 v k) ≤ 4*B := by linarith
  apply Real.sqrt_le_iff.mpr ⟨(tsum_nonneg nn).trans h,?_⟩
  apply Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (fun S => ?_)
  exact (sum_sq_le_sq_sum_of_nonneg (fun k (_ : k ∈ S) => nn k)).trans
    (pow_le_pow_left₀ (sum_nonneg fun k _ => nn k) ((summ.sum_le_tsum S (fun k _ => nn k)).trans h) 2)

private theorem close_window (M : MaximalIVP) (v : State) {start H B : ℝ} (ha : 0 ≤ start)
    (aliveStart : before (M.limit v) start) (prior : ∀ t ∈ Icc 0 H, before (M.limit v) (start+t) →
      Summable (EndpointConversion.weighted (M.value v (start+t)).val) ∧
      (∑' k, EndpointConversion.weighted (M.value v (start+t)).val k) ≤ B) :
    before (M.limit v) (start+H) ∧ ∀ t ∈ Icc 0 H,
      Summable (EndpointConversion.weighted (M.value v (start+t)).val) ∧
      (∑' k, EndpointConversion.weighted (M.value v (start+t)).val k) ≤ B := by
  have alive : before (M.limit v) (start+H) := by
    intro m hm
    by_contra! early
    obtain ⟨s,hs,huge⟩ := M.alternative v m hm start ha (aliveStart m hm) (4*B)
    have atTime : before (M.limit v) s := by
      intro n hn
      have same := Option.some.inj (hm.symm.trans hn)
      exact same ▸ hs.2
    have span : s-start ∈ Icc 0 H := ⟨sub_nonneg.mpr hs.1,by linarith [hs.2]⟩
    have timeEq : start+(s-start)=s := by ring
    have h := prior (s-start) span (timeEq.symm ▸ atTime)
    rw [timeEq] at h
    have cap3 := analytic_h3 _ h.1 h.2
    have eq : ‖hilbert3 (M.value v s)‖ = sizeAt 3 (M.value v s).val :=
      weighted_norm _ (fun _ => rfl)
    linarith
  exact ⟨alive,fun t ht => prior t ht (earlier alive (add_le_add le_rfl ht.2))⟩

/-- The original maximal solution outlives the closed opening interval and supplies its weighted bound. -/
theorem original_interval (M : MaximalIVP) : before (M.limit original) (2*tau) ∧
    ∀ t ∈ Icc 0 (2*tau), Summable (EndpointConversion.weighted (M.value original t).val) ∧
      (∑' k, EndpointConversion.weighted (M.value original t).val k) ≤ 16 := by
  simpa only [zero_add] using close_window M original (start := 0) (H := 2*tau) (B := 16) le_rfl
    (M.positive original) (fun t ht life => by simpa using on_prefix M ht.1 ht.2 (by simpa using life))

/-- Price an analytic-mass restart for every compatible state. The capped
first-contact estimate and the strong continuation alternative pay for existence. -/
theorem restart_budget (M : MaximalIVP) (v : State) {a H A B : ℝ} (ha : 0 ≤ a)
    (life : before (M.limit v) a) (w : Summable (EndpointConversion.weighted (M.value v a).val))
    (start : (∑' k, EndpointConversion.weighted (M.value v a).val k) ≤ A)
    (room : A < B) (cost : A+B^2*sqrt H < B) :
    before (M.limit v) (a+H) ∧ ∀ s ∈ Icc 0 H,
      Summable (EndpointConversion.weighted (M.value v (a+s)).val) ∧
      (∑' k, EndpointConversion.weighted (M.value v (a+s)).val k) ≤ B := by
  apply close_window M v ha life
  intro s hs onPath
  apply uncap
  intro N
  have c (k : Sobolev.Lattice) : weightedRow N (M.value v a).val k ≤ EndpointConversion.weighted (M.value v a).val k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (min_le_left (l1Length k) N)) (norm_nonneg _)
  have anchor := ((actual_summable N (M.value v a)).tsum_le_tsum c w).trans start
  apply first_contact M v N ha hs.1 onPath anchor room
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs.2) (sq_nonneg B))).trans_lt cost

/-- At any existing physical time of a maximal strong path, an incoming analytic norm ≤16
guarantees the norm ≤32 for the next 2τ of that same path. -/
theorem restart_from (M : MaximalIVP) (v : State) {a : ℝ} (ha : 0 ≤ a) (life : before (M.limit v) a)
    (w : Summable (EndpointConversion.weighted (M.value v a).val))
    (start : (∑' k, EndpointConversion.weighted (M.value v a).val k) ≤ 16) :
    before (M.limit v) (a+2*tau) ∧ ∀ s ∈ Icc 0 (2*tau),
      Summable (EndpointConversion.weighted (M.value v (a+s)).val) ∧
      (∑' k, EndpointConversion.weighted (M.value v (a+s)).val k) ≤ 32 :=
  restart_budget M v ha life w start (by norm_num) (by linarith [time_budget (s := 2*tau) le_rfl])

/-- A fresh representative of the joint record receives the outgoing exponential enclosure. -/
theorem incoming_interval (M : MaximalIVP) (v : State) (packet : JoinedInteraction.Incoming tau v.val) :
    before (M.limit v) (2*tau) ∧ ∀ s ∈ Icc 0 (2*tau),
      Summable (EndpointConversion.weighted (M.value v s).val) ∧
      (∑' k, EndpointConversion.weighted (M.value v s).val k) ≤ 32 := by
  simpa only [zero_add] using restart_from M v (a := 0) le_rfl (M.positive v)
    (by simpa [M.initial] using packet.weightSummable) (by simpa [M.initial] using packet.analyticBound)

/-- The original six-mode path carries an exponential bound on the whole paid physical interval. -/
theorem original_through_three (M : MaximalIVP) : before (M.limit original) (3*tau) ∧
    ∀ t ∈ Icc 0 (3*tau), Summable (EndpointConversion.weighted (M.value original t).val) ∧
      (∑' k, EndpointConversion.weighted (M.value original t).val k) ≤ 32 := by
  obtain ⟨life,first⟩ := original_interval M
  have pos : 0 < tau := by norm_num [tau]
  have ht : tau ≤ 2*tau := by linarith
  obtain ⟨sum,weight⟩ := first tau ⟨pos.le,ht⟩
  obtain ⟨endLife,second⟩ := restart_from M original pos.le (earlier life ht) sum weight
  refine ⟨by rwa [show tau+2*tau=3*tau by ring] at endLife,?_⟩
  intro t interval
  by_cases early : t ≤ tau
  · obtain ⟨summable,cap⟩ := first t ⟨interval.1,early.trans ht⟩
    exact ⟨summable,cap.trans (by norm_num)⟩
  · have span : t-tau ∈ Icc 0 (2*tau) := ⟨by linarith,by linarith [interval.2]⟩
    simpa only [add_sub_cancel] using second (t-tau) span

end
end Toromi.OpeningWeight
