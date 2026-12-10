import Toromi.LifetimeTableBounds
import Toromi.LifetimeComparisonTrial
import Toromi.LifetimeComparisonDensity
import Toromi.LifetimeComparisonProjection

namespace Toromi.Lifetime.Approximation
open Sobolev PeriodicStability SuccessorProcedure GlobalControl EndpointConversion Set Finset
section

def Table.massCap (P : Table) (H : ℚ) : ℚ := P.keys.card*P.rowBound H

theorem Table.massCap_nonneg (P : Table) (H : ℚ) : 0 ≤ P.massCap H :=
  mul_nonneg (Nat.cast_nonneg _) (P.rowBound_nonneg _)

theorem Table.mass_bound (P : Table) {H : ℚ} {t : ℝ} (ht : t ∈ Icc 0 (H:ℝ)) :
    wiener (P.read t) ≤ (P.massCap H:ℝ) := by
  rw [wiener,tsum_eq_sum (s := P.keys) (fun k hk => by simp [P.zero_off hk])]
  simpa [Table.massCap] using sum_le_sum (s := P.keys) (fun k _ => P.read_bound ht k)

theorem Table.mass_difference (P : Table) {H : ℚ} {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ (H:ℝ)) :
    wiener (P.read b-P.read a) ≤ (P.derivative.massCap H:ℝ)*(b-a) := by
  rw [wiener,tsum_eq_sum (s := P.keys) (fun k hk => by simp [P.zero_off hk])]
  have h := sum_le_sum (s := P.keys) (fun k _ => P.row_lipschitz ha ab hb k)
  simpa only [Table.massCap,show P.derivative.keys = P.keys from rfl,Pi.sub_apply,sum_const,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast,mul_assoc] using h

def Table.plusSlope (P : Table) (H : ℚ) : ℚ :=
  (∑ k ∈ P.keys, (l1Length k:ℚ)) * P.derivative.rowBound H

private theorem Table.plus_difference (P : Table) {H : ℚ} {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ (H:ℝ)) :
    plusOne (P.read b-P.read a) ≤ (P.plusSlope H:ℝ)*(b-a) := by
  rw [plusOne,tsum_eq_sum (s := P.keys) (fun k hk => by simp [profile,P.zero_off hk])]
  have h := sum_le_sum (s := P.keys) (fun k _ =>
    mul_le_mul (euclidean_le_l1 k) (P.row_lipschitz ha ab hb k) (norm_nonneg _) (Nat.cast_nonneg _))
  simpa only [profile,pow_one,Pi.sub_apply,Table.plusSlope,Rat.cast_mul,Rat.cast_sum,Rat.cast_natCast,
    ←sum_mul,mul_assoc] using h

def Table.rateSlope (P : Table) (H : ℚ) : ℚ := P.derivative.derivative.massCap H + P.plusSlope H +
  P.massCap H * P.derivative.massCap H + H*(P.derivative.massCap H)^2/2

theorem Table.rateSlope_nonneg (P : Table) {H : ℚ} (hH : 0 ≤ H) : 0 ≤ P.rateSlope H := by
  have pl : 0 ≤ P.plusSlope H := mul_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (P.derivative.rowBound_nonneg _)
  exact add_nonneg (add_nonneg (add_nonneg (P.derivative.derivative.massCap_nonneg H) pl)
    (mul_nonneg (P.massCap_nonneg H) (P.derivative.massCap_nonneg H))) (by positivity)

theorem Table.rate_lipschitz (P : Table) {H : ℚ} {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ (H:ℝ)) :
    |P.rate b-P.rate a| ≤ (P.rateSlope H:ℝ)*(b-a) := by
  let v := fun t => P.state t
  let d := fun t => P.derivative.state t
  let Δ := b-a
  let D := (P.derivative.massCap H:ℝ)
  let A := (P.massCap H:ℝ)
  let y := wiener (P.read b-P.read a)
  have t0 : 0 ≤ Δ := sub_nonneg.mpr ab
  have tH : Δ ≤ (H:ℝ) := by dsimp [Δ]; linarith
  have nn : 0 ≤ y := tsum_nonneg fun _ => norm_nonneg _
  have dd : 0 ≤ D := by dsimp [D]; exact_mod_cast P.derivative.massCap_nonneg H
  have aa : 0 ≤ A := by dsimp [A]; exact_mod_cast P.massCap_nonneg H
  have yh : y ≤ D*Δ := P.mass_difference ha ab hb
  have ss (s : State) := (summable_masses s.property.1.1
    (lower_order s.property.1.1 (by decide : 3≤5) s.property.2)).1
  have sd (t : ℝ) := (negative_sub_sum (ss (d t)) (field_mass (v t))).1
  have delta := field_difference (v b) (v a)
  have diff := negative_sub_sum (ss (stateDifference (d b) (d a))) delta.1
  have eq : (d b).val-(d a).val-(vectorField 1 (v b).val-vectorField 1 (v a).val) = P.defect b - P.defect a := by
    dsimp only [d,v,Table.defect,Table.state]; abel
  change Summable (negativeRow ((d b).val-(d a).val-(vectorField 1 (v b).val-vectorField 1 (v a).val))) ∧
    minusOne ((d b).val-(d a).val-(vectorField 1 (v b).val-vectorField 1 (v a).val)) ≤ _ at diff
  rw [eq] at diff
  have gap := negative_gap (f := P.defect b) (g := P.defect a) (sd b) (sd a) diff.1
  have dcost := (minusOne_le_wiener (stateDifference (d b) (d a))).trans (P.derivative.mass_difference ha ab hb)
  have ac := P.mass_bound (show a ∈ Icc 0 (H:ℝ) from ⟨ha,ab.trans hb⟩)
  have product := mul_le_mul ac yh nn aa
  have sq := pow_le_pow_left₀ nn yh 2
  have lower := mul_le_mul_of_nonneg_right tH (mul_nonneg (sq_nonneg D) t0)
  have fieldBound := delta.2
  change minusOne (vectorField 1 (v b).val - vectorField 1 (v a).val) ≤ plusOne (P.read b-P.read a)+wiener (P.read a)*y+y^2/2 at fieldBound
  have total := gap.trans diff.2
  change |P.rate b-P.rate a| ≤ minusOne ((d b).val-(d a).val) + minusOne (vectorField 1 (v b).val-vectorField 1 (v a).val) at total
  have plus := P.plus_difference ha ab hb
  change plusOne (P.read b-P.read a) ≤ _*Δ at plus
  change minusOne ((d b).val-(d a).val) ≤ (P.derivative.derivative.massCap H:ℝ)*Δ at dcost
  change |P.rate b-P.rate a| ≤ _*Δ
  simp only [Table.rateSlope,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_pow]
  change |P.rate b-P.rate a| ≤ (_+_+A*D+H*D^2/2)*Δ
  nlinarith only [total,dcost,fieldBound,plus,product,sq,lower]

end
end Toromi.Lifetime.Approximation
