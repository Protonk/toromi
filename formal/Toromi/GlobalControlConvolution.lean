import Toromi.GlobalControlLattice
import Toromi.TorusParseval

namespace Toromi.GlobalControl
open Finset Sobolev TorusSeries Real
noncomputable section

/-- The squared inverse-length weight has physical support on the half-period
lattice. At zero the inverse is zero by the field convention. -/
def latticeWeight (k : Lattice) : ℝ := if k.2.2 % 2 = 0 then 1/(length k)^2 else 0

private theorem key_inj : Function.Injective evenKey := by
  rintro ⟨x,y,z⟩ ⟨i,j,k⟩ h
  simpa [evenKey] using h

private theorem key_range {k : Lattice} (hp : k.2.2%2 = 0) : k ∈ Set.range evenKey := by
  refine ⟨(k.1,k.2.1,k.2.2/2),?_⟩
  change (k.1,k.2.1,2*(k.2.2/2)) = k
  rw [show 2*(k.2.2/2) = k.2.2 by omega]

theorem lattice_weight_square : Summable (fun k => (latticeWeight k)^2) ∧
    (∑' k, (latticeWeight k)^2) = ∑' k,inverseFourth k := by
  have row (k : Lattice) : (latticeWeight (evenKey k))^2 = inverseFourth k := by
    have p : (evenKey k).2.2%2=0 := by simp [evenKey]
    rw [latticeWeight,if_pos p,div_pow,length_sq,inverseFourth,one_pow]
  have off (k : Lattice) (hk : k ∉ Set.range evenKey) : (latticeWeight k)^2=0 := by
    rw [latticeWeight,if_neg (fun h => hk (key_range h)),zero_pow (by decide : 2≠0)]
  have eq : (fun k => (latticeWeight (evenKey k))^2) = inverseFourth := funext row
  have ss : Summable ((fun k => (latticeWeight k)^2) ∘ evenKey) := by
    change Summable (fun k => (latticeWeight (evenKey k))^2)
    rw [eq]; exact fourth_summable
  refine ⟨(key_inj.summable_iff off).mp ss,?_⟩
  rw [←key_inj.tsum_eq (f := fun k => (latticeWeight k)^2) (fun k h => by_contra fun hn => h (off k hn))]
  exact tsum_congr row

/-- The sharp Young/Cauchy–Schwarz estimate for a quadratic density. Its
output includes zero and sums all signed pairs. H¹ suffices on the input. -/
theorem convolution_square (a : Lattice → ℝ) (a0 : a 0 = 0) (an : ∀ k,0 ≤ a k)
    (support : ∀ k, k.2.2%2≠0 → a k=0)
    (energy : Summable (fun k => (length k)^2*(a k)^2)) :
    let D (k : Lattice) := ∑' p,a p*a (k-p)
    Summable (fun k => (D k)^2) ∧
      (∑' k, (D k)^2) ≤ (∑' k,inverseFourth k)*(∑' p,(length p)^2*(a p)^2)^2 := by
  let E (k : Lattice) := (length k)^2*(a k)^2
  let Z := ∑' k,inverseFourth k
  let J (k : Lattice) := latticeWeight k
  let M (k p : Lattice) := E p*E (k-p)
  let D (k : Lattice) := ∑' p,a p*a (k-p)
  have ez (k : Lattice) : 0 ≤ E k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have jz (k : Lattice) : 0 ≤ J k := by unfold J latticeWeight; split <;> positivity
  have zz : 0≤Z := tsum_nonneg (fun _ => by unfold inverseFourth; positivity)
  have undo (k : Lattice) : (a k)^2 = J k*E k := by
    by_cases pk : k.2.2%2=0
    · rw [show J k = 1/length k^2 from if_pos pk]
      by_cases hk : k=0
      · simp [hk,a0,E]
      · have nz : length k ≠ 0 := (zero_lt_one.trans_le (PeriodicStability.frequency_gap hk)).ne'
        dsimp [E]; field_simp
    · simp [J,latticeWeight,E,support k pk]
  have first (k : Lattice) (S : Finset Lattice) : (∑ p ∈ S,J p*J (k-p)) ≤ Z := by
    have ha := lattice_weight_square.1.sum_le_tsum S (fun _ _ => sq_nonneg _)
    have hb := (lattice_weight_square.1.comp_injective (Equiv.subLeft k).injective).sum_le_tsum S (fun _ _ => sq_nonneg _)
    change (∑ p ∈ S,J (k-p)^2) ≤ ∑' p,J (k-p)^2 at hb
    have eq : (∑' p,J (k-p)^2) = ∑' p,J p^2 := by
      simpa only [Equiv.subLeft_apply] using (Equiv.subLeft k).tsum_eq (fun p => J p^2)
    rw [eq] at hb
    rw [lattice_weight_square.2] at ha
    change (∑ p ∈ S,J (k-p)^2) ≤ ∑' p,latticeWeight p^2 at hb
    rw [lattice_weight_square.2] at hb
    have h := (Real.sum_mul_le_sqrt_mul_sqrt S J (fun p => J (k-p))).trans
      (mul_le_mul (sqrt_le_sqrt ha) (sqrt_le_sqrt hb) (sqrt_nonneg _) (sqrt_nonneg _))
    exact h.trans_eq (Real.mul_self_sqrt zz)
  have absE : Summable (fun k => ‖E k‖) := by simpa only [Real.norm_of_nonneg (ez _)] using energy
  have pair := summable_mul_of_summable_norm (f := E) (g := E) absE absE
  have ms := routes.summable_iff.mpr pair
  change Summable (fun v : Lattice × Lattice => M v.1 v.2) at ms
  have dc (k : Lattice) : D k^2 ≤ Z*(∑' p,M k p) := by
    have mn (p : Lattice) : 0 ≤ M k p := mul_nonneg (ez _) (ez _)
    have mp : 0 ≤ Z*(∑' p,M k p) := mul_nonneg zz (tsum_nonneg mn)
    have every (S : Finset Lattice) : (∑ p ∈ S,a p*a (k-p)) ≤ sqrt (Z*(∑' p,M k p)) := by
      have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun p _ => mul_nonneg (jz p) (jz (k-p))) (fun p _ => mn p) (r := fun p => a p*a (k-p))
        (fun p _ => by rw [mul_pow,undo p,undo (k-p)]; unfold M; exact le_of_eq (by ring))
      exact (Real.le_sqrt (sum_nonneg (fun p _ => mul_nonneg (an _) (an _))) mp).mpr
        (h.trans (mul_le_mul (first k S) ((ms.prod_factor k).sum_le_tsum S (fun p _ => mn p))
          (sum_nonneg (fun p _ => mn p)) zz))
    have h := Real.tsum_le_of_sum_le (fun p => mul_nonneg (an p) (an (k-p))) every
    exact (pow_le_pow_left₀ (tsum_nonneg (fun p => mul_nonneg (an p) (an (k-p)))) h 2).trans_eq (sq_sqrt mp)
  have ds := Summable.of_nonneg_of_le (fun k => sq_nonneg (D k)) dc (ms.prod.mul_left Z)
  refine ⟨ds,(ds.tsum_le_tsum dc (ms.prod.mul_left Z)).trans_eq ?_⟩
  rw [tsum_mul_left,←ms.tsum_prod]
  have r := routes.tsum_eq (fun p : Lattice × Lattice => E p.1*E p.2)
  change Z*(∑' p : Lattice × Lattice, M p.1 p.2) = Z*(∑' p,E p)^2
  change (∑' p : Lattice × Lattice,M p.1 p.2) = ∑' p : Lattice × Lattice,E p.1*E p.2 at r
  rw [r,pow_two,tsum_mul_tsum_of_summable_norm absE absE]

end
end Toromi.GlobalControl
