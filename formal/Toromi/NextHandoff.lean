import Toromi.NextReceiver
import Toromi.NextDifferentialFlip
import Toromi.NextTestFlow
import Toromi.CubicHandoff

namespace Toromi.NextHandoff
open Sobolev PeriodicStability FixedReceiver SuccessorProcedure CubicReference NextReceiver Set
noncomputable section

/-- The extra incoming information for the complete, unmodified sine rate. -/
structure LowerReceipt (t : ℝ) (v : State) : Prop where
  tube : l2 (v.val-ref t) ≤ 27*t^4
  lower : 1151/16128*t^4-642*t^5 ≤ linear v.val

/-- The attribution upper comparison can be supplied independently of the lower receipt. -/
def FlipUpper (t : ℝ) (v : State) : Prop :=
  linear (flip v.val) ≤ -(2875/48384)*t^4+642*t^5

/-- Results for the actual solution elapsed time h after receipt at absolute clock b. -/
structure Output (b h : ℝ) (v : State) : Prop where
  receipt : LowerReceipt (b+h) (PeriodicIVP.flow.value v h)
  rate_lower : (b+h)^4/20 ≤ rate (PeriodicIVP.flow.value v h).val
  heat_relative : ((b+h)^5-b^5)/200 ≤ Y ((PeriodicIVP.flow.value v h).val m) -
    Real.exp (-17*h)*Y (v.val m)
  absolute : b^5/200 ≤ Y (v.val m) → (b+h)^5/200 ≤ Y ((PeriodicIVP.flow.value v h).val m)
  diagnostic : FlipUpper b v → FlipUpper (b+h) (PeriodicIVP.flow.value v h) ∧
    rate (flip (PeriodicIVP.flow.value v h).val) ≤ -(b+h)^4/1024

private theorem pair_plus (v : State) : weakPair (NextData.signedW true) v.val = linear v.val :=
  (signed_linear true v.val v.property.1 v.property.2).symm

private theorem pair_minus (v : State) : weakPair (NextData.signedW false) v.val = linear (flip v.val) :=
  (signed_linear false v.val v.property.1 v.property.2).symm

private theorem plus_beta : (NextData.beta true : ℝ) = 1151/16128 := by norm_num [NextData.beta]
private theorem minus_beta : (NextData.beta false : ℝ) = -(2875/48384) := by norm_num [NextData.beta]

private theorem lower_shift {b h : ℝ} {v : State} (incoming : LowerReceipt b v)
    (b0 : 0 ≤ b) (h0 : 0 ≤ h) (window : b+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h) :
    LowerReceipt (b+h) (PeriodicIVP.flow.value v h) := by
  refine ⟨NextEstimates.shifted b0 h0 window life incoming.tube,?_⟩
  have prop := (advance_comparison v true b0 h0 window life incoming.tube).1
  simpa only [plus_beta,pair_plus] using prop (by simpa only [plus_beta,pair_plus] using incoming.lower)

/-- The observational propagation alone applies on any verified lifespan. -/
theorem on_lifespan {b h : ℝ} {v : State} (incoming : LowerReceipt b v)
    (b0 : 0 ≤ b) (h0 : 0 ≤ h) (window : b+h ≤ endTime) (life : before (PeriodicIVP.flow.limit v) h) :
    Output b h v := by
  have rates (r : ℝ) (hr : r ∈ Icc 0 h) : (b+r)^4/20 ≤ rate (PeriodicIVP.flow.value v r).val := by
    have stop := (add_le_add_right hr.2 b).trans window
    have receipt := lower_shift incoming b0 hr.1 stop (fun k hk => hr.2.trans_lt (life k hk))
    exact fresh_lower _ ⟨add_nonneg b0 hr.1,stop⟩ receipt.tube receipt.lower
  have receipt := lower_shift incoming b0 h0 window life
  refine ⟨receipt,rates h ⟨h0,le_rfl⟩,heat_increment v b0 h0 window life rates,
    fun initial => absolute_reading v b0 h0 window life initial rates,?_⟩
  intro flipIn
  have prop := (advance_comparison v false b0 h0 window life incoming.tube).2
  have out : FlipUpper (b+h) (PeriodicIVP.flow.value v h) := by
    simpa only [minus_beta,pair_minus,FlipUpper] using
      prop (by simpa only [minus_beta,pair_minus,FlipUpper] using flipIn)
  exact ⟨out,flipped_upper _ ⟨add_nonneg b0 h0,window⟩ receipt.tube out⟩

/-- A fresh packet retains the old record and lifespan rule. Every intermediate
state receives the tighter tube and the one-sided comparison on the original clock. -/
theorem advance {b h mass : ℝ} {v : State} (old : CubicHandoff.Enclosure b mass v)
    (incoming : LowerReceipt b v) (b0 : 0 ≤ b) (mass0 : 0 < mass) (h0 : 0 ≤ h)
    (window : b+h ≤ endTime) (cap : h ≤ 1/(64*mass^2)) :
    before (PeriodicIVP.flow.limit v) h ∧ ∀ r ∈ Icc 0 h,
      CubicHandoff.Enclosure (b+r) (2*mass) (PeriodicIVP.flow.value v r) ∧ Output b r v := by
  obtain ⟨life,oldOut⟩ := CubicHandoff.advance old b0 mass0 h0 window cap
  refine ⟨life,fun r hr => ⟨(oldOut r hr).1,?_⟩⟩
  exact on_lifespan incoming b0 hr.1 ((add_le_add_right hr.2 b).trans window)
    (fun k hk => hr.2.trans_lt (life k hk))

/-- The two-sided comparisons and the absolute sine reading on the single opening history. -/
structure OriginalOutput (t : ℝ) : Prop where
  old : CubicHandoff.Enclosure t 16 (DoubledShear.u t)
  receipt : LowerReceipt t (DoubledShear.u t)
  bands : ∀ s : Bool, |weakPair (NextData.signedW s) (DoubledShear.u t).val -
    (NextData.beta s : ℝ)*t^4| ≤ 642*t^5
  rate_lower : t^4/20 ≤ rate (DoubledShear.u t).val
  flip_upper : rate (flip (DoubledShear.u t).val) ≤ -t^4/1024
  reading : t^5/200 ≤ Y ((DoubledShear.u t).val m)

theorem original {t : ℝ} (time : t ∈ Icc 0 endTime) : OriginalOutput t := by
  let v := SameSolution.original
  have initial : v.val = ref 0 := ref_zero.symm
  have tube : l2 (v.val-ref 0) ≤ 27*(0:ℝ)^4 := by
    rw [initial,sub_self]
    simp [l2,totalSize]
  have lin0 : linear v.val = 0 := initial ▸ linear_ref 0
  have receipt : LowerReceipt 0 v := ⟨tube,by simp [lin0]⟩
  have window : 0+t ≤ endTime := by simpa using time.2
  have life := CubicFlow.original_life time.2
  have out := on_lifespan receipt (by norm_num) time.1 window life
  have read0 : Y (v.val m) = 0 := by
    rw [initial,ref_zero,Y_row]
    have empty : coeff CubicData.C0 NextData.m = Vec.zero := NextData.empty_m 0
    simp [empty,NextData.Y,Vec.zero,Gaussian.zero]
  have band (s : Bool) :
      |weakPair (NextData.signedW s) (DoubledShear.u t).val -
        (NextData.beta s : ℝ)*t^4| ≤ 642*t^5 := by
    have prop := advance_comparison v s (b := 0) (by norm_num) time.1 window life tube
    have w0 : weakPair (NextData.signedW s) v.val = 0 := initial ▸ reference_pair s 0
    have lo := prop.1 (by simp [w0])
    have hi := prop.2 (by simp [w0])
    simp only [zero_add] at lo hi
    change |weakPair (NextData.signedW s) (PeriodicIVP.flow.value v t).val - _| ≤ _
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  have flip0 : FlipUpper 0 v := by
    unfold FlipUpper
    rw [←pair_minus,initial,reference_pair]
    norm_num
  refine ⟨CubicHandoff.realizes time le_rfl,?_,band,?_,?_,?_⟩
  · simpa only [zero_add,DoubledShear.u,v] using out.receipt
  · simpa only [zero_add,DoubledShear.u,v] using out.rate_lower
  · simpa only [zero_add,DoubledShear.u,v] using (out.diagnostic flip0).2
  · simpa only [zero_add,DoubledShear.u,v] using out.absolute (by simp [read0])

/-- Restarting an attained receipt gives the same velocity state as advancing
the opening trajectory to the absolute clock b+h. -/
theorem restart_original {b h : ℝ} (b0 : 0 ≤ b) (h0 : 0 ≤ h)
    (window : b+h ≤ endTime) (cap : h ≤ 1/(64*(16:ℝ)^2)) :
    before (PeriodicIVP.flow.limit (DoubledShear.u b)) h ∧
    PeriodicIVP.flow.value (DoubledShear.u b) h = DoubledShear.u (b+h) ∧
    Output b h (DoubledShear.u b) := by
  have atB := original (t := b) ⟨b0,by linarith only [window,h0]⟩
  obtain ⟨alive,packet⟩ := advance atB.old atB.receipt b0 (by norm_num) h0 window cap
  exact ⟨alive,CubicHandoff.same_history b0 h0 window alive,(packet h ⟨h0,le_rfl⟩).2⟩

end
end Toromi.NextHandoff
