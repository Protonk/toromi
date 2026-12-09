import Toromi.SuccessorProcedure
import Toromi.PhysicalInteraction

namespace Toromi.SameSolution
open Sobolev FixedReceiver JoinedInteraction SuccessorProcedure SuccessorBudget PeriodicStability
open Set Filter
open scoped Topology
noncomputable section

/-- Inputs from the local Cauchy theory. A finite maximal endpoint has unbounded
H³ norm in every final neighborhood. The functions representing coefficients are
only interpreted as solutions before that endpoint. -/
structure MaximalIVP where
  value : State → ℝ → State
  limit : State → Option ℝ
  positive : ∀ v, before (limit v) 0
  initial : ∀ v, value v 0 = v
  continuous3 : ∀ v T, 0 ≤ T → before (limit v) T →
    ContinuousOn (fun t => hilbert3 (value v t)) (Icc 0 T)
  equation : ∀ v t, 0 ≤ t → before (limit v) t →
    SuccessorStrong.ExactAt (fun x => (value v x).val) (fun x => hilbert3 (value v x)) t
  alternative : ∀ v m, limit v = some m → ∀ a, 0 ≤ a → a < m →
    ∀ C : ℝ, ∃ s ∈ Ico a m, C < ‖hilbert3 (value v s)‖

private theorem earlier {l : Option ℝ} {a b : ℝ} (hb : before l b) (le : a ≤ b) : before l a :=
  fun m hm => le.trans_lt (hb m hm)

private theorem l2_distance (x : State) : ‖PeriodicL2.unweight (hilbert3 x-center3)‖ = distance2 x.val := by
  apply PeriodicL2.unweight_norm (a := x.val-JoinedInteraction.center)
    (SuccessorStrong.admissible_sub x.property.1 FiniteEvolution.reference_admissible).1
  intro k
  change weighted 3 x.val k-weighted 3 JoinedInteraction.center k = weighted 3 (x.val-JoinedInteraction.center) k
  simp [weighted,smul_sub]

/-- Derive the Procedure's analytic laws from one maximal IVP. Its inputs contain
neither an error inequality nor a certificate duration or a receiver verdict. -/
def laws (M : MaximalIVP) : PrefixLaws where
  value := M.value
  limit := M.limit
  positive := M.positive
  initial := M.initial
  alternative v m h := M.alternative v m h 0 le_rfl (M.positive v m h)
  continuous3 v b hb alive := by
    simp_rw [← norm_distance]
    exact ((M.continuous3 v b hb alive).sub continuousOn_const).norm
  slope3 v t ht alive := by
    simp_rw [← norm_distance]
    let s := SuccessorStrong.constantStrongPair (M.equation v t ht alive)
    have h := strong_norm_slope s (by norm_num : (0:ℝ) ≤ 1) SuccessorStrong.estimates.1
      SuccessorStrong.estimates.2.1 SuccessorStrong.estimates.2.2
    simpa [rhsBound,Handoff.growth,center3] using h
  continuous2 v b hb alive := by
    simp_rw [← l2_distance]
    exact (PeriodicL2.unweight.continuous.comp_continuousOn
      ((M.continuous3 v b hb alive).sub continuousOn_const)).norm.pow 2
  energy2 v t ht alive := by
    apply PhysicalInteraction.energy_at (M.equation v t ht alive)
    exact Filter.Eventually.of_forall (fun x => congrArg (·^2) (l2_distance (M.value v x)).symm)

private def massRow (k : Wave) := 2^(ThreeShear.length₁ k) * ThreeShear.mass (coeff ProducedMode.reference k)

theorem center_weight : Summable (EndpointConversion.weighted JoinedInteraction.center) ∧
    (∑' k, EndpointConversion.weighted JoinedInteraction.center k) ≤ 9 := by
  let S := ((keys ProducedMode.reference).map EndpointConversion.seat).toFinset
  have off (k : Lattice) (hk : k ∉ S) : EndpointConversion.weighted JoinedInteraction.center k = 0 := by
    have hc : coeff ProducedMode.reference (EndpointConversion.wave k) = Vec.zero := by
      apply coeff_outside
      intro mem
      obtain ⟨m,h,hm⟩ := List.mem_map.mp mem
      apply hk
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨m.k,?_,?_⟩
      · simp only [keys,List.mem_reverse,List.mem_dedup,List.mem_flatMap]
        exact ⟨m,h,.head _⟩
      · rw [hm]; rfl
    simp [EndpointConversion.weighted,JoinedInteraction.center,EndpointConversion.coefficients_zero _ _ hc]
  have total : HasSum (EndpointConversion.weighted JoinedInteraction.center)
      (∑ k ∈ S, EndpointConversion.weighted JoinedInteraction.center k) := hasSum_sum_of_ne_finset_zero off
  have rat : (∑ k ∈ S, massRow (EndpointConversion.wave k)) ≤ 9 := by
    dsimp only [S]
    decide +kernel
  refine ⟨total.summable,total.tsum_eq.trans_le ?_⟩
  have point (k : Lattice) : EndpointConversion.weighted JoinedInteraction.center k ≤
      (massRow (EndpointConversion.wave k) : ℝ) := by
    unfold EndpointConversion.weighted massRow
    push_cast
    exact mul_le_mul_of_nonneg_left (EndpointConversion.packed_mass _) (by positivity)
  exact (Finset.sum_le_sum (fun k _ => point k)).trans (by exact_mod_cast rat)

/-- The box has a concrete realization independently of constructing the original
solution. Its center is used solely to witness nonemptiness. -/
theorem realized : ∃ v : State, Incoming tau v.val := by
  refine ⟨⟨JoinedInteraction.center,FiniteEvolution.reference_admissible,
    EndpointConversion.finite_square_summable 5 _⟩, receive _ FiniteEvolution.reference_admissible
      center_weight.1 (center_weight.2.trans (by norm_num)) ?_⟩
  simp [distance2,l2,totalSize,epsilon,tau]

def procedure (M : MaximalIVP) :=
  SuccessorProcedure.procedure (laws M) realized

/-- Every fresh incoming field can advance. The same value function that spends
the new lifespan supplies both signed readings, with no access to the old path. -/
theorem record_uniform (M : MaximalIVP) (v : State) (packet : Incoming tau v.val) :
    before (M.limit v) (2*tau) ∧
    ∀ s ∈ Icc 0 duration, s*tau^2/64 ≤ read ((M.value v s).val key) -
      Real.exp (-9*s)*read (v.val key) ∧ tau^2/10 ≤ pairReading (M.value v s).val := by
  have horizon := through_horizon (laws M) v (a := 0) (b := 2*tau) le_rfl
    (by simp) (by simpa [h3Radius] using packet.h3Bound)
  have hd := earlier horizon (show duration ≤ 2*tau by norm_num [duration,tau])
  have h := PhysicalInteraction.strong_interval (fun t => (M.value v t).val)
    (fun t => hilbert3 (M.value v t)) le_rfl (by simpa [M.initial] using packet)
    (M.continuous3 v duration clock.1.le hd) (fun t ht => M.equation v t ht.1 (earlier hd ht.2))
  exact ⟨horizon,by simpa only [M.initial] using h⟩

/-- Time translation of the strong equation changes only the origin of its clock. -/
private def shifted {u : ℝ → Field} {U : ℝ → Hilbert} {a s : ℝ}
    (h : SuccessorStrong.ExactAt u U (a+s)) :
    SuccessorStrong.ExactAt (fun t => u (a+t)) (fun t => U (a+t)) s where
  legal := h.legal
  spatial := h.spatial
  mode := h.mode
  du := h.du
  equation := h.equation
  right := by
    have d : HasDerivWithinAt (fun t : ℝ => a+t) 1 (Ici s) s :=
      ((hasDerivAt_id s).const_add a).hasDerivWithinAt
    simpa only [Function.comp_def,one_smul] using h.right.scomp s d (fun t ht => by
      change a+s ≤ a+t
      linarith [show s ≤ t from ht])

private theorem shifted_cont (M : MaximalIVP) (v : State) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (alive : before (M.limit v) (a+b)) :
    ContinuousOn (fun s => hilbert3 (M.value v (a+s))) (Icc 0 b) := by
  apply (M.continuous3 v (a+b) (add_nonneg ha hb) alive).comp (continuous_const.add continuous_id).continuousOn
  intro t ht
  change 0 ≤ a+t ∧ a+t ≤ a+b
  exact ⟨add_nonneg ha ht.1,by linarith [ht.2]⟩

def original : State := by
  let A := ThreeShear.input 2
  refine ⟨EndpointConversion.coefficients A,FiniteEvolution.admissible A ?_ ?_ ?_,
    EndpointConversion.finite_square_summable 5 A⟩ <;> decide +kernel

/-- The original datum occurs once. All conclusions use its own path at τ+s,
including the lifespan beyond the certified opening interval. The input bounds
are precisely those supplied by the opening physical proof. -/
theorem original_solution (M : MaximalIVP)
    (openingLife : before (M.limit original) (2*tau))
    (series : Summable (EndpointConversion.weighted (M.value original tau).val))
    (analytic : (∑' k, EndpointConversion.weighted (M.value original tau).val k) ≤ 16)
    (error : distance2 (M.value original tau).val ≤ epsilon) :
    before (M.limit original) (3*tau) ∧ Incoming tau (M.value original tau).val ∧
    ∀ s ∈ Icc 0 duration, s*tau^2/64 ≤ read ((M.value original (tau+s)).val key) -
      Real.exp (-9*s)*read ((M.value original tau).val key) ∧
      tau^2/10 ≤ pairReading (M.value original (tau+s)).val := by
  have tauPos : 0 < tau := by norm_num [tau]
  have packet := receive _ (M.value original tau).property.1 series analytic error
  let u (s : ℝ) := (M.value original (tau+s)).val
  let U (s : ℝ) := hilbert3 (M.value original (tau+s))
  have initial : ‖U 0-SuccessorStrong.centerH‖ ≤ h3Radius 0 := by
    simpa only [U,add_zero,h3Radius,mul_zero] using
      (norm_distance (M.value original tau)).trans_le packet.h3Bound
  have exactOn {s : ℝ} (hs : 0 ≤ s) (alive : before (M.limit original) (tau+s)) :
      SuccessorStrong.ExactAt u U s := shifted (M.equation original (tau+s) (add_nonneg tauPos.le hs) alive)
  have life : before (M.limit original) (3*tau) := by
    intro m hm
    by_contra! early
    have past := openingLife m hm
    obtain ⟨t,ht,large⟩ := M.alternative original m hm tau (le_of_lt tauPos) (by linarith) (11+h3Radius (2*tau))
    let b := t-tau
    have b0 : 0 ≤ b := sub_nonneg.mpr ht.1
    have last : tau+b = t := by dsimp [b]; ring
    have alive : before (M.limit original) (tau+b) := by
      intro n hn
      rw [last,← Option.some.inj (hm.symm.trans hn)]
      exact ht.2
    have bound := SuccessorStrong.prefix_bound (a := 0) (u := u) (U := U) le_rfl (T := b)
      (by dsimp [b]; linarith [ht.2]) (shifted_cont M original tauPos.le b0 alive) initial
      (fun s hs => exactOn hs.1 (earlier alive (by linarith [hs.2])))
      b ⟨b0,le_rfl⟩
    change ‖hilbert3 (M.value original (tau+b))-center3‖ ≤ _ at bound
    rw [last] at bound
    have tri := norm_le_insert' (hilbert3 (M.value original t)) center3
    have vc : ‖center3‖ ≤ 11 := (weighted_norm (s := 3) (a := JoinedInteraction.center)
      center3 (fun _ => rfl)).trans_le EndpointConversion.reference_estimates.2.2.1
    unfold h3Radius at bound large
    dsimp only [b] at bound
    linarith [ht.2]
  have hd := earlier openingLife (show tau+duration ≤ 2*tau by norm_num [tau,duration])
  have gain := PhysicalInteraction.strong_interval u U le_rfl (by simpa [u] using packet)
    (shifted_cont M original tauPos.le clock.1.le hd)
    (fun s hs => exactOn hs.1 (earlier hd (by linarith [hs.2])))
  exact ⟨life,packet,by simpa [u] using gain⟩

end
end Toromi.SameSolution
