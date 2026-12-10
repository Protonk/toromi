import Toromi.NextWeakPair
import Toromi.NextDataSupport

namespace Toromi.NextReceiver
open Sobolev PeriodicStability CubicReference EndpointConversion Set
open scoped InnerProductSpace
noncomputable section

theorem weakPair_add (p : Poly) (u v : Coeffs) :
    weakPair p (u+v) = weakPair p u + weakPair p v := by
  simp only [weakPair,Pi.add_apply,inner_add_right,Complex.add_re,List.sum_map_add]

theorem weakPair_smul (p : Poly) (c : ℝ) (v : Coeffs) :
    weakPair p (c • v) = c * weakPair p v := by
  induction p with
  | nil => simp [weakPair]
  | cons r p ih =>
    simp only [weakPair,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]
    congr 1
    exact (SignedObservable.quadrature (packed r.v)).map_smul c (v (seat r.k))

private theorem reference_absent (s : Bool) (r : ℝ) (a : Mode) (ha : a ∈ NextData.signedW s) :
    ref r (seat a.k) = 0 := by
  have h (j : Fin 4) : coefficients (CubicData.jet j.val) (seat a.k) = 0 :=
    coefficients_zero _ _ (NextData.signed_misses_jet s j a ha)
  change coefficients CubicData.C0 _ + r • coefficients CubicData.C1 _ +
    r^2 • coefficients CubicData.C2 _ + r^3 • coefficients CubicData.C3 _ = 0
  have h0 : coefficients CubicData.C0 (seat a.k) = 0 := h 0
  have h1 : coefficients CubicData.C1 (seat a.k) = 0 := h 1
  have h2 : coefficients CubicData.C2 (seat a.k) = 0 := h 2
  have h3 : coefficients CubicData.C3 (seat a.k) = 0 := h 3
  rw [h0,h1,h2,h3]
  simp

private theorem weak_zero (p : Poly) (u : Coeffs) (h : ∀ a ∈ p, u (seat a.k) = 0) :
    weakPair p u = 0 := by
  induction p with
  | nil => simp [weakPair]
  | cons a p ih =>
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [weakPair,List.map_cons,List.sum_cons] at ht ⊢
    simp [ht,h a (List.mem_cons_self ..)]

theorem reference_pair (s : Bool) (r : ℝ) : weakPair (NextData.signedW s) (ref r) = 0 :=
  weak_zero _ _ (reference_absent s r)

theorem reference_laplacian (s : Bool) (r : ℝ) :
    weakPair (NextData.signedW s) (PeriodicStability.laplacian (ref r)) = 0 := by
  apply weak_zero
  intro a ha
  simp [PeriodicStability.laplacian,reference_absent s r a ha]

private theorem forcing_polynomial (s : Bool) (r : ℝ) :
    weakPair (NextData.signedW s) (bilinear (ref r) (ref r)) =
    4*(NextData.beta s : ℝ)*r^3 + (NextData.price s 4 : ℝ)*r^4 +
      (NextData.price s 5 : ℝ)*r^5 + (NextData.price s 6 : ℝ)*r^6 := by
  have poly := funext (expanded r)
  change bilinear (ref r) (ref r) =
    level 0 + r • level 1 + r^2 • level 2 + r^3 • level 3 +
    r^4 • level 4 + r^5 • level 5 + r^6 • level 6 at poly
  have h (j : ℕ) (hj : j < 7) : weakPair (NextData.signedW s) (level j) =
      (NextData.price s j : ℝ) :=
    (weakPair_coefficients _ _).trans (congrArg ((↑) : ℚ → ℝ) (NextData.nonlinear_prices s ⟨j,hj⟩))
  rw [poly]
  simp (disch := decide) only [weakPair_add,weakPair_smul,h]
  change (0 : ℚ) + r*(0 : ℚ) + r^2*(0 : ℚ) + r^3*((4 * NextData.beta s : ℚ) : ℝ) +
    r^4*(NextData.price s 4 : ℝ) + r^5*(NextData.price s 5 : ℝ) + r^6*(NextData.price s 6 : ℝ) = _
  push_cast
  ring

theorem reference_forcing (s : Bool) {r : ℝ} (time : r ∈ Icc 0 endTime) :
    |weakPair (NextData.signedW s) (bilinear (ref r) (ref r)) -
      4*(NextData.beta s : ℝ)*r^3| ≤ r^4 := by
  have bound : |(NextData.price s 4 : ℝ)| ≤ 1/2 ∧ |(NextData.price s 5 : ℝ)| ≤ 1 ∧
      |(NextData.price s 6 : ℝ)| ≤ 2 := by
    cases s <;> norm_num [NextData.price]
  have rt := time.2.trans end_small
  have hr := time.1
  have rr : r^2 ≤ r := by nlinarith only [mul_nonneg hr (show 0 ≤ 1-r by linarith only [rt])]
  have small : 1/2 + 1*r + 2*r^2 ≤ 1 := by linarith only [rt,rr]
  rw [forcing_polynomial,show ∀ a b c d : ℝ, a+b+c+d-a = b+c+d by intros; ring]
  calc
    _ ≤ |(NextData.price s 4 : ℝ)*r^4| + |(NextData.price s 5 : ℝ)*r^5| +
        |(NextData.price s 6 : ℝ)*r^6| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (1/2)*r^4 + 1*r^5 + 2*r^6 := by
      simp only [abs_mul,abs_of_nonneg (pow_nonneg hr _)]
      gcongr
      · exact bound.1
      · exact bound.2.1
      · exact bound.2.2
    _ = (1/2+1*r+2*r^2)*r^4 := by ring
    _ ≤ r^4 := by simpa using mul_le_mul_of_nonneg_right small (pow_nonneg hr 4)

end
end Toromi.NextReceiver
