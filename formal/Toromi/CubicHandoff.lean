import Toromi.CubicScale
import Toromi.CubicFlow
import Toromi.CubicStep

namespace Toromi.CubicHandoff
open Sobolev SuccessorProcedure PeriodicStability SuccessorBudget CubicClock CubicReference
open ThirdInput EndpointConversion FixedReceiver CubicFlow Set
noncomputable section

theorem production (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (close : l2 (v.val-ref t) ≤ 391*t^4) : t^3/32 ≤ rateAt v.val ∧ rateAt v.val ≤ 3*t^3/8 := by
  refine ⟨rate_from_error v ht close,?_⟩
  have diff := (abs_le.mp (rate_error v ht close)).2
  rw [reference_rate] at diff
  have small := ht.2.trans end_small
  have cube := pow_le_pow_left₀ ht.1 small 3
  have lead : (43:ℝ)/216+7/4*t^3 ≤ 5/24 := by norm_num at cube ⊢; linarith only [cube]
  have budget : 5083*t ≤ 1/6 := by linarith only [small]
  nlinarith only [diff,mul_le_mul_of_nonneg_right lead (pow_nonneg ht.1 3),
    mul_le_mul_of_nonneg_right budget (pow_nonneg ht.1 3),pow_nonneg ht.1 4,pow_nonneg ht.1 5]

/-- The heat term is paid from the observed velocity band, uniformly. -/
theorem diffusion {t m : ℝ} {v : State} (ht : t ∈ Icc 0 endTime) (packet : Enclosure t m v) :
    12*measured v ≤ 36*t*rateAt v.val := by
  have gain := (production v ht packet.close).1
  nlinarith only [packet.signed.2,mul_le_mul_of_nonneg_left gain ht.1]

private theorem restart_cost {m h : ℝ} (m0 : 0 < m) (cap : h ≤ 1/(64*m^2)) :
    m+(2*m)^2*Real.sqrt h < 2*m := by
  have square : 1/(64*m^2) = (1/(8*m))^2 := by field_simp; ring
  have root : Real.sqrt h ≤ 1/(8*m) := Real.sqrt_le_iff.mpr ⟨by positivity,cap.trans_eq square⟩
  have charge := mul_le_mul_of_nonneg_left root (sq_nonneg (2*m))
  have cost : (2*m)^2*(1/(8*m)) = m/2 := by field_simp; ring
  linarith only [charge,cost,m0]

/-- The whole incoming field evolves on the stated partial IVP. The constants
are uniform over the packet, including realizations other than the opening history. -/
theorem advance {a m h : ℝ} {v : State} (packet : Enclosure a m v) (a0 : 0 ≤ a)
    (m0 : 0 < m) (_h0 : 0 ≤ h) (window : a+h ≤ endTime) (cap : h ≤ 1/(64*m^2)) :
    before (PeriodicIVP.flow.limit v) h ∧ ∀ s ∈ Icc 0 h,
      Enclosure (a+s) (2*m) (PeriodicIVP.flow.value v s) ∧
      (a+s)^3/32 ≤ rateAt (PeriodicIVP.flow.value v s).val := by
  obtain ⟨live,mass⟩ := OpeningWeight.restart_budget PeriodicIVP.flow v (a := 0) (H := h) (A := m)
    le_rfl (PeriodicIVP.flow.positive v) (by simpa only [PeriodicIVP.flow.initial] using packet.summable)
    (by simpa only [PeriodicIVP.flow.initial] using packet.analytic) (by linarith : m < 2*m)
    (restart_cost m0 cap)
  simp only [zero_add] at live mass
  have time {s : ℝ} (hs : s ∈ Icc 0 h) : a+s ∈ Icc 0 endTime :=
    ⟨add_nonneg a0 hs.1,(add_le_add_right hs.2 a).trans window⟩
  have life {s : ℝ} (hs : s ≤ h) : before (PeriodicIVP.flow.limit v) s := fun k hk => hs.trans_lt (live k hk)
  have close {s : ℝ} (hs : s ∈ Icc 0 h) := shifted_l2 v a0 hs.1 (time hs).2 (life hs.2) packet.close
  refine ⟨live,?_⟩
  intro s hs
  have p := production _ (time hs) (close hs)
  refine ⟨⟨(mass s hs).1,(mass s hs).2,close hs,?_⟩,p.1⟩
  exact propagate v a0 hs.1 ((time hs).2.trans (end_small.trans (by norm_num))) (life hs.2) packet.signed
    (fun r hr => let sub : r ∈ Icc 0 h := ⟨hr.1,hr.2.trans hs.2⟩; production _ (time sub) (close sub))

private theorem clock_cast : (CubicStep.finish : ℝ) = endTime := by
  norm_num [CubicStep.finish,ProducedMode.tau,endTime,tau,duration]

/-- The executable rational rule returns a positive duration and the same type
of information. All choices precede disclosure of the incoming state. -/
theorem step {p : CubicStep.Clock} (ok : CubicStep.legal p) (window : p.time < CubicStep.finish) :
    0 < CubicStep.duration p ∧ CubicStep.legal (CubicStep.next p) ∧
    ∀ v : State, Enclosure p.time p.mass v →
      before (PeriodicIVP.flow.limit v) (CubicStep.duration p) ∧
      Enclosure (CubicStep.next p).time (CubicStep.next p).mass
        (PeriodicIVP.flow.value v (CubicStep.duration p)) := by
  refine ⟨CubicStep.positive ok window,CubicStep.next_legal ok,?_⟩
  intro v packet
  obtain ⟨hn,span,cap⟩ := CubicStep.budget ok
  have m : (0:ℚ) < p.mass := by linarith only [ok.2.2]
  have live := advance packet (by exact_mod_cast ok.1) (by exact_mod_cast m)
    (h := (CubicStep.duration p : ℝ)) (by exact_mod_cast hn)
    (by rw [←clock_cast]; exact_mod_cast span) (by exact_mod_cast cap)
  refine ⟨live.1,?_⟩
  simpa only [CubicStep.next,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] using
    (live.2 _ ⟨by exact_mod_cast hn,le_rfl⟩).1

/-- Every legal clock has a witness: the actual trajectory from the doubled shear. -/
theorem realizes {a m : ℝ} (time : a ∈ Icc 0 endTime) (mass : 16 ≤ m) :
    Enclosure a m (DoubledShear.u a) := by
  have span : endTime ≤ 2*tau := by norm_num [endTime,duration,tau]
  have w := (OpeningWeight.original_interval PeriodicIVP.flow).2 a ⟨time.1,time.2.trans span⟩
  refine ⟨w.1,w.2.trans mass,original_l2 time,?_⟩
  have zero : SameSolution.original.val n = 0 := coefficients_zero _ _ CubicData.empty_receiver.1
  have init : (0:ℝ)^4/256 ≤ measured SameSolution.original ∧
      measured SameSolution.original ≤ 3*(0:ℝ)^4/32 := by simp [measured,zero]
  have h := propagate SameSolution.original (a := 0) le_rfl time.1
    (by simpa only [zero_add] using time.2.trans (end_small.trans (by norm_num : (1:ℝ)/32760 ≤ 1/3)))
    (original_life time.2) init (fun r hr => by
      have t : r ∈ Icc 0 endTime := ⟨hr.1,hr.2.trans time.2⟩
      simpa only [zero_add,DoubledShear.u] using production _ t (original_l2 t))
  simpa only [zero_add,DoubledShear.u] using h

theorem attained {p : CubicStep.Clock} (ok : CubicStep.legal p) :
    ∃ v, Enclosure p.time p.mass v := by
  refine ⟨DoubledShear.u p.time,realizes ⟨by exact_mod_cast ok.1,?_⟩ (by exact_mod_cast ok.2.2)⟩
  rw [←clock_cast]; exact_mod_cast ok.2.1

theorem same_history {a s : ℝ} (a0 : 0 ≤ a) (s0 : 0 ≤ s) (time : a+s ≤ endTime)
    (fresh : before (PeriodicIVP.flow.limit (DoubledShear.u a)) s) :
    PeriodicIVP.flow.value (DoubledShear.u a) s = DoubledShear.u (a+s) :=
  MaximalFourier.restart_agrees MildStrongTime.uniform_local SameSolution.original a0 s0 (original_life time) fresh

/-- A single call from the first receipt reaches the same terminal clock,
with just one doubling of the incoming mass ceiling. -/
theorem one_call {v : State} (packet : Enclosure (tau/2) 16 v) :
    let h := tau/2+duration
    before (PeriodicIVP.flow.limit v) h ∧
      Enclosure endTime 32 (PeriodicIVP.flow.value v h) := by
  let h := tau/2+duration
  have stop : tau/2+h = endTime := by unfold h endTime; ring
  have h0 : 0 ≤ h := by norm_num [h,tau,duration]
  have result := advance packet (h := h) (by norm_num [tau]) (by norm_num) h0 stop.le
    (by norm_num [h,tau,duration])
  exact ⟨result.1,by simpa only [stop,show 2*(16:ℝ)=32 by norm_num] using
    (result.2 h ⟨h0,le_rfl⟩).1⟩

/-- Three fresh uses of the same rule. Each receives the preceding output budget. -/
theorem three_receipts {v : State} (packet : Enclosure CubicStep.first.time CubicStep.first.mass v) :
    let p := CubicStep.first
    let v₁ := PeriodicIVP.flow.value v (CubicStep.duration p)
    let v₂ := PeriodicIVP.flow.value v₁ (CubicStep.duration (CubicStep.next p))
    let v₃ := PeriodicIVP.flow.value v₂ (CubicStep.duration (CubicStep.next (CubicStep.next p)))
    Enclosure (CubicStep.next p).time (CubicStep.next p).mass v₁ ∧
    Enclosure (CubicStep.next (CubicStep.next p)).time (CubicStep.next (CubicStep.next p)).mass v₂ ∧
    Enclosure (CubicStep.next (CubicStep.next (CubicStep.next p))).time
      (CubicStep.next (CubicStep.next (CubicStep.next p))).mass v₃ := by
  have one := step CubicStep.concrete.1 (by decide +kernel)
  have two := step one.2.1 (by decide +kernel)
  have three := step two.2.1 (by decide +kernel)
  have h₁ := (one.2.2 v packet).2
  have h₂ := (two.2.2 _ h₁).2
  exact ⟨h₁,h₂,(three.2.2 _ h₂).2⟩

/-- For every first-packet realization, the three certified intervals splice
to the same full trajectory from that field. The direct and restarted domains
are paid separately before uniqueness is used. -/
theorem consecutive_agree {v : State} (packet : Enclosure (tau/2) 16 v) :
    let q := tau/4
    let v₁ := PeriodicIVP.flow.value v q
    let v₂ := PeriodicIVP.flow.value v₁ q
    PeriodicIVP.flow.value v₂ duration = PeriodicIVP.flow.value v (q+(q+duration)) := by
  let q := tau/4
  let v₁ := PeriodicIVP.flow.value v q
  let v₂ := PeriodicIVP.flow.value v₁ q
  have clock : 0 ≤ q := by norm_num [q,tau]
  have d0 : 0 ≤ duration := by norm_num [duration,tau]
  have first := advance packet (h := q+(q+duration)) (by norm_num [tau]) (by norm_num)
    (by positivity) (by norm_num [q,tau,duration,endTime]) (by norm_num [q,tau,duration])
  have sub : q ∈ Icc 0 (q+(q+duration)) := ⟨clock,by linarith⟩
  have nextPacket : Enclosure (tau/2+q) (2*16) v₁ := (first.2 q sub).1
  have a0 : 0 ≤ tau/2 := by norm_num [tau]
  have second := advance nextPacket (h := q+duration) (add_nonneg a0 clock) (by norm_num) (add_nonneg clock d0)
    (by norm_num [q,tau,duration,endTime]) (by norm_num [q,tau,duration])
  have thirdPacket : Enclosure (tau/2+q+q) (2*(2*16)) v₂ :=
    (second.2 q ⟨clock,by linarith⟩).1
  have third := advance thirdPacket (h := duration) (add_nonneg (add_nonneg a0 clock) clock) (by norm_num) d0
    (by norm_num [q,tau,duration,endTime]) (by norm_num [duration,tau])
  exact (MaximalFourier.restart_agrees MildStrongTime.uniform_local v₁ clock d0 second.1 third.1).trans
    (MaximalFourier.restart_agrees MildStrongTime.uniform_local v clock (add_nonneg clock d0) first.1 second.1)

end
end Toromi.CubicHandoff
