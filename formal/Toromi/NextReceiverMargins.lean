import Toromi.NextReceiverExpansion

namespace Toromi.NextReceiver
open Sobolev PeriodicStability FixedReceiver SignedObservable SuccessorProcedure CubicReference Set
noncomputable section

theorem remainder (v : State) {t : ℝ} (ht : t ∈ Icc 0 endTime)
    (displacement : l2 (ref t-ref 0) ≤ 13/4*t)
    (tube : l2 (v.val-ref t) ≤ 27*t^4) :
    |rate v.val - rate (ref t) - (linear v.val-linear (ref t))| ≤ 530*t^5 := by
  have t0 := ht.1
  have h3 : t^3 ≤ (1/100:ℝ)^3 := pow_le_pow_left₀ ht.1 ((ht.2.trans end_small).trans (by norm_num)) 3
  have h4 : 27*t^4 ≤ t/1000 := by
    nlinarith only [mul_le_mul_of_nonneg_right h3 ht.1,ht.1]
  have pp : 6*(l2 (ref t-ref 0)+l2 (v.val-ref t)) ≤ 6*((13/4+1/1000)*t) := by
    linarith only [displacement,tube,h4]
  have b := mul_le_mul pp tube (Real.sqrt_nonneg _) (by positivity)
  exact (expansion v t).trans (b.trans (by nlinarith only [pow_nonneg ht.1 5]))

def f (t : ℝ) := 73/3456*t^4 - 191/3456*t^5 + 469/6912*t^6

theorem f_error {t : ℝ} (ht : t ∈ Icc 0 endTime) :
    |f t - 73/3456*t^4| ≤ t^5 := by
  have tiny : t ≤ 1 := (ht.2.trans end_small).trans (by norm_num)
  have h6 : t^6 ≤ t^5 := by nlinarith only [mul_le_mul_of_nonneg_right tiny (pow_nonneg ht.1 5)]
  unfold f
  apply abs_le.mpr
  constructor <;> nlinarith only [pow_nonneg ht.1 5,pow_nonneg ht.1 6,h6]

private theorem cost {t : ℝ} (ht : t ∈ Icc 0 endTime) : 1173*t^5 ≤ (1173/32000)*t^4 := by
  have small : t ≤ 1/32000 := (ht.2.trans end_small).trans (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right small (pow_nonneg ht.1 4)]

theorem lower_margin {t x l : ℝ} (ht : t ∈ Icc 0 endTime)
    (band : 1151/16128*t^4 - 642*t^5 ≤ l) (err : |x-f t-l| ≤ 530*t^5) :
    t^4/20 ≤ x := by
  nlinarith only [(abs_le.mp err).1,(abs_le.mp (f_error ht)).1,band,cost ht,pow_nonneg ht.1 4]

theorem upper_margin {t x l : ℝ} (ht : t ∈ Icc 0 endTime)
    (band : l ≤ -(2875/48384)*t^4 + 642*t^5) (err : |x-f t-l| ≤ 530*t^5) :
    x ≤ -t^4/1024 := by
  nlinarith only [(abs_le.mp err).2,(abs_le.mp (f_error ht)).2,band,cost ht,pow_nonneg ht.1 4]

end
end Toromi.NextReceiver
