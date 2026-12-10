import Toromi.StrainField
import Toromi.PeriodMean

namespace Toromi.StrainField
open Sobolev PeriodicStability SuccessorProcedure TorusSeries ObservablePairing Finset
noncomputable section

private def columnA : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
private def columnB : Fin 6 → Fin 3 := ![1,2,0,2,0,1]
private def columnC : Fin 6 → Fin 3 := ![2,1,2,0,1,0]
private def orientation : Fin 6 → ℂ := ![1,-1,-1,1,1,-1]

private theorem six_terms (a b c : Fin 3 → ℂ) :
    (∑ i : Fin 6, orientation i*a (columnA i)*b (columnB i)*c (columnC i)) =
      a 0*b 1*c 2 - a 0*b 2*c 1 - a 1*b 0*c 2 + a 1*b 2*c 0 + a 2*b 0*c 1 - a 2*b 1*c 0 := by
  rw [Fin.sum_univ_six]
  change 1*a 0*b 1*c 2+(-1)*a 0*b 2*c 1+(-1)*a 1*b 0*c 2+1*a 1*b 2*c 0+
    1*a 2*b 0*c 1+(-1)*a 2*b 1*c 0 = _
  ring

private theorem series_factor (c : ℂ) (a : Lattice → ℂ) (x : Point) :
    series (fun k => c*a k) x = c*series a x := by
  rw [series,series,←tsum_mul_left]
  exact tsum_congr (fun k => by ring)

private theorem resonant_symbol (j : Fin 3) (p q : Lattice) :
    symbol j (-p-q) = -symbol j p - symbol j q := by
  have v : vector (-p-q) = -vector p-vector q := by ext i; fin_cases i <;> simp [vector]
  simp only [symbol,v,PiLp.sub_apply,PiLp.neg_apply,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

/-- The integral of a periodic velocity-gradient determinant vanishes. At every
resonant Fourier triple the third frequency is minus the sum of the first two. -/
theorem mean_det_zero (u : State) : mean (fun x => (gradient u.val x).det) = 0 := by
  let slot (i j : Fin 3) (k : Lattice) := grad k (u.val k) i j
  let a (n : Fin 6) (k : Lattice) := orientation n*slot 0 (columnA n) k
  let b (n : Fin 6) := slot 1 (columnB n)
  let c (n : Fin 6) := slot 2 (columnC n)
  have s1 := (OpeningWeight.sobolev_fourier 1 u.val u.property.1.1
    (lower_order u.property.1.1 (by decide : 1+2 ≤ 5) u.property.2)).1
  have sg (i j : Fin 3) : Summable (fun k => ‖slot i j k‖) := first u.val j i s1
  have sa (n : Fin 6) : Summable (fun k => ‖a n k‖) := by
    simpa only [a,norm_mul] using (sg 0 (columnA n)).mul_left ‖orientation n‖
  have expand (x : Point) : (gradient u.val x).det =
      ∑ n ∈ (univ : Finset (Fin 6)), series (a n) x*series (b n) x*series (c n) x := by
    simp only [a,b,c,series_factor]
    change (gradient u.val x).det = ∑ n : Fin 6, orientation n*gradient u.val x 0 (columnA n)*
      gradient u.val x 1 (columnB n)*gradient u.val x 2 (columnC n)
    rw [six_terms,Matrix.det_fin_three]
  have vanish (p q : Lattice) : (∑ n ∈ (univ : Finset (Fin 6)), a n p*b n q*c n (-p-q)) = 0 := by
    change (∑ n : Fin 6, orientation n*slot 0 (columnA n) p*slot 1 (columnB n) q*slot 2 (columnC n) (-p-q)) = 0
    rw [six_terms (fun j => slot 0 j p) (fun j => slot 1 j q) (fun j => slot 2 j (-p-q))]
    simp only [slot,grad,resonant_symbol]
    ring
  simp_rw [expand]
  rw [PeriodMean.triple_sum _ a b c (fun n _ => sa n) (fun _ _ => sg ..) (fun _ _ => sg ..)]
  simp only [vanish,tsum_zero,Complex.zero_re]

end
end Toromi.StrainField
