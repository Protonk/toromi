import Toromi.LifetimeSmoothingSpend
import Toromi.LifetimeGlobal
import Toromi.TorusSmooth

namespace Toromi.Lifetime
open Sobolev PeriodicStability SuccessorProcedure GlobalControl Real Set Smoothing
noncomputable section

private theorem capped_bound (a : State) (n : ℕ) {T B : ℝ} (hT : 0 ≤ T)
    (live : before (PeriodicIVP.flow.limit a) T) (start : wiener a.val < B)
    (budget : wiener a.val+2*B^2*sqrt T < B) :
    Smoothing.mass n T (PeriodicIVP.flow.value a T).val ≤ B := by
  let F (s : ℝ) := Smoothing.mass n s (PeriodicIVP.flow.value a s).val
  have c := mass_cont a n hT live
  have at0 : F 0 = wiener a.val := by simp only [F,PeriodicIVP.flow.initial,mass_zero]
  by_contra! bad
  change B < F T at bad
  have cross {x : ℝ} (hx : x ∈ Icc 0 T) (hit : B ≤ F x) : ∃ z ∈ Icc 0 x, F z = B :=
    intermediate_value_Icc hx.1 (c.mono (Icc_subset_Icc_right hx.2)) ⟨at0.le.trans start.le,hit⟩
  let C := Icc 0 T ∩ F ⁻¹' {B}
  have compact : IsCompact C := isCompact_Icc.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x,hx,hit⟩ := cross ⟨hT,le_rfl⟩ bad.le
  obtain ⟨s,hs⟩ := compact.exists_isLeast (show C.Nonempty from ⟨x,hx,hit⟩)
  have st : s ∈ Icc 0 T := hs.1.1
  have eq : F s = B := hs.1.2
  have cap (r : ℝ) (hr : r ∈ Icc 0 s) : F r ≤ B := by
    by_contra! big
    obtain ⟨z,hz,eqz⟩ := cross ⟨hr.1,hr.2.trans st.2⟩ big.le
    have min := hs.2 (show z ∈ C from ⟨⟨hz.1,hz.2.trans (hr.2.trans st.2)⟩,eqz⟩)
    have same : z = r := le_antisymm hz.2 (hr.2.trans min)
    exact big.ne' (same ▸ eqz)
  have paid := spend a n st.1 (fun m hm => st.2.trans_lt (live m hm)) cap
  change F s ≤ _ at paid
  linarith only [paid,eq,budget,mul_le_mul_of_nonneg_left (sqrt_le_sqrt st.2) (show 0 ≤ 2*B^2 by positivity)]

theorem uncap {u : State} {t B : ℝ} (ht : 0 ≤ t) (h : ∀ n, Smoothing.mass n t u.val ≤ B) :
    Summable (fun k => exp (t*length k/2)*‖u.val k‖) := by
  apply summable_of_sum_le (fun k => mul_nonneg (exp_pos _).le (norm_nonneg _))
  intro S
  obtain ⟨N,hN⟩ := exists_nat_ge (∑ k ∈ S, length k)
  have eq (k : Lattice) (hk : k ∈ S) : min (length k) (N:ℝ) = length k :=
    min_eq_left ((Finset.single_le_sum (fun k _ => show 0 ≤ length k from norm_nonneg _) hk).trans hN)
  have sum := (mass_summable N ht u).sum_le_tsum S (fun k _ => mul_nonneg (weight_pos ..).le (norm_nonneg _))
  calc
    _ = ∑ k ∈ S, Smoothing.weight N t k*‖u.val k‖ :=
      Finset.sum_congr rfl (fun k hk => by simp [Smoothing.weight,eq k hk])
    _ ≤ B := sum.trans (h N)

theorem exponential_moments {u : Coeffs} {t : ℝ} (ht : 0 < t)
    (sm : Summable (fun k => exp (t*length k/2)*‖u k‖)) (n : ℕ) : Summable (profile n u) := by
  let c := (n.factorial:ℝ)/(t/2)^n
  have positive : 0 < (t/2)^n := pow_pos (half_pos ht) n
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) _ (sm.mul_left c)
  intro k
  have lk : 0 ≤ length k := norm_nonneg _
  have b := Real.pow_div_factorial_le_exp ((t/2)*length k) (mul_nonneg (half_pos ht).le lk) n
  have nf : 0 < (n.factorial:ℝ) := by positivity
  have b' := (div_le_iff₀ nf).mp b
  rw [mul_pow] at b'
  have pw : length k^n ≤ c*exp (t*length k/2) := by
    rw [show c*exp (t*length k/2) = (exp ((t/2)*length k)*n.factorial)/(t/2)^n by
      dsimp [c]; rw [show (t/2)*length k = t*length k/2 by ring]; ring]
    exact (le_div_iff₀ positive).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right pw (norm_nonneg _)).trans_eq (mul_assoc ..)

def SpatiallySmooth (a : State) : Prop :=
  ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (TorusSeries.velocity a.val j)

/-- All Cartesian components of the actual periodic velocity are smooth at
each strictly positive attained time. Restart shortly before the target so its
capped moment budget depends only on a compact attained prefix. -/
theorem smooth_at (a : State) {T : ℝ} (tp : 0 < T) (alive : before (PeriodicIVP.flow.limit a) T) :
    SpatiallySmooth (PeriodicIVP.flow.value a T) := by
  let u := PeriodicIVP.flow.value a
  have cu := PeriodicIVP.flow.continuous3 a T tp.le alive
  have c := (path_masses cu (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image c
  have ub (x : ℝ) (hx : x ∈ Icc 0 T) : wiener (u x).val ≤ K := hK (mem_image_of_mem _ hx)
  have kp : 0 ≤ K := (tsum_nonneg (fun _ => norm_nonneg _)).trans (ub 0 ⟨le_rfl,tp.le⟩)
  let B := K+1
  have bp : 0 < B := by dsimp [B]; linarith
  let s := 1/(4*B^2)
  have sp : 0 < s := by dsimp [s]; positivity
  let r := min T (s^2)
  have rp : 0 < r := lt_min tp (sq_pos_of_pos sp)
  let b := T-r
  have hb : b ∈ Icc 0 T := ⟨sub_nonneg.mpr (min_le_left ..),sub_le_self _ rp.le⟩
  have clock : b+r = T := sub_add_cancel ..
  have liveb : before (PeriodicIVP.flow.limit a) b := fun m h => hb.2.trans_lt (alive m h)
  have old : before (PeriodicIVP.flow.limit a) (b+r) := clock.symm ▸ alive
  have fresh := (restart_domain a hb.1 liveb rp.le).mpr old
  have agree := MaximalFourier.restart_agrees MildStrongTime.uniform_local a hb.1 rp.le old fresh
  change PeriodicIVP.flow.value (u b) r = u (b+r) at agree
  rw [clock] at agree
  have rt : sqrt r ≤ s := (sqrt_le_sqrt (min_le_right T (s^2))).trans_eq (sqrt_sq sp.le)
  have bs : 2*B^2*s = 1/2 := by dsimp [s]; field_simp; ring
  have room : wiener (u b).val < B := by dsimp [B]; linarith [ub b hb]
  have bd : wiener (u b).val+2*B^2*sqrt r < B := by
    dsimp only [B] at *
    linarith only [ub b hb,mul_le_mul_of_nonneg_left rt (show (0:ℝ) ≤ 2*(K+1)^2 by positivity),bs]
  have weighted := uncap rp.le (fun n => capped_bound (u b) n rp.le fresh room bd)
  rw [agree] at weighted
  exact TorusSmooth.velocity_of_moments (exponential_moments rp weighted)

theorem smooth_attained (a : State) :
    ∃ t : ℝ, 0 < t ∧ before (PeriodicIVP.flow.limit a) t ∧ SpatiallySmooth (PeriodicIVP.flow.value a t) := by
  have first : ∃ d : ℝ, 0 < d ∧ before (PeriodicIVP.flow.limit a) d := by
    cases life : PeriodicIVP.flow.limit a with
    | none => exact ⟨1,zero_lt_one,by simp [before]⟩
    | some m =>
      have mp := PeriodicIVP.flow.positive a m life
      exact ⟨m/2,half_pos mp,by simp [before,half_lt_self mp]⟩
  obtain ⟨t,tp,live⟩ := first
  exact ⟨t,tp,live,smooth_at a tp live⟩

theorem smooth_breakdown_iff :
    (∃ (a : State) (m : ℝ), SpatiallySmooth a ∧ PeriodicIVP.flow.limit a = some m) ↔
    ∃ (a : State) (m : ℝ), PeriodicIVP.flow.limit a = some m := by
  constructor
  · rintro ⟨a,m,_,life⟩
    exact ⟨a,m,life⟩
  · rintro ⟨a,m,life⟩
    obtain ⟨t,tp,live,smooth⟩ := smooth_attained a
    have rest := observable_restart a ⟨tp.le,live⟩
    rw [zero_of_breakdown a life] at rest
    have z := (mul_eq_zero.mp rest.symm).resolve_left (exp_pos _).ne'
    obtain ⟨n,hn⟩ := (observable_zero_iff_breakdown _).mp z
    exact ⟨_,n,smooth,hn⟩

end
end Toromi.Lifetime
