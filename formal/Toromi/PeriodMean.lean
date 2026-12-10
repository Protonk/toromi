import Toromi.ObservablePairing

namespace Toromi.PeriodMean
open Sobolev TorusSeries TorusExtraction ObservablePairing Finset
noncomputable section

abbrev Scalar := Lattice → ℂ
def convolution (a b : Scalar) (k : Lattice) := ∑' p, a p*b (k-p)

theorem absolute_convolution {a b : Scalar} (ha : Summable (fun k => ‖a k‖))
    (hb : Summable (fun k => ‖b k‖)) : Summable (fun k => ‖convolution a b k‖) := by
  have routes' : Summable (fun z : Lattice × Lattice => ‖a z.2*b (z.1-z.2)‖) :=
    routes.summable_iff.mpr (Summable.mul_norm ha hb)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_tsum_le_tsum_norm
    (routes'.prod_factor k)) routes'.prod

private theorem sum_series {ι : Type*} (S : Finset ι) (f : ι → Scalar)
    (h : ∀ i ∈ S, Summable (fun k => ‖f i k‖)) (x : Point) :
    series (fun k => ∑ i ∈ S, f i k) x = ∑ i ∈ S, series (f i) x := by
  simp only [series,mul_sum]
  exact Summable.tsum_finsetSum (fun i hi => absolute (h i hi) x)

/-- The full normalized third moment, with every resonant signed triple.
The three scalar slots may vary independently across the finite sum. -/
theorem triple_sum {ι : Type*} (S : Finset ι) (a b c : ι → Scalar)
    (ha : ∀ i ∈ S, Summable (fun k => ‖a i k‖)) (hb : ∀ i ∈ S, Summable (fun k => ‖b i k‖))
    (hc : ∀ i ∈ S, Summable (fun k => ‖c i k‖)) :
    mean (fun x => ∑ i ∈ S, (series (a i) x*series (b i) x*series (c i) x)) =
      (∑' p, ∑' q, ∑ i ∈ S, (a i p*b i q*c i (-p-q))).re := by
  let bc (i : ι) := convolution (b i) (c i)
  let abc (i : ι) := convolution (a i) (bc i)
  have sbc i (hi : i ∈ S) := absolute_convolution (hb i hi) (hc i hi)
  have sabc i (hi : i ∈ S) := absolute_convolution (ha i hi) (sbc i hi)
  have hf : Summable (fun k => ‖∑ i ∈ S, abc i k‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun _ => norm_sum_le ..) (summable_sum sabc)
  have each (i) (hi : i ∈ S) (x : Point) :
      series (a i) x*series (b i) x*series (c i) x = series (abc i) x := by
    rw [mul_assoc,multiply _ _ (hb i hi) (hc i hi)]
    exact multiply _ _ (ha i hi) (sbc i hi) x
  have synth (x : Point) : (∑ i ∈ S, (series (a i) x*series (b i) x*series (c i) x)) =
      series (fun k => ∑ i ∈ S, abc i k) x :=
    (sum_congr rfl (fun i hi => each i hi x)).trans (sum_series S abc sabc x).symm
  unfold mean
  simp_rw [synth]
  rw [extract _ hf]
  change (∑ i ∈ S, (∑' p, a i p * bc i (0-p))).re = _
  have sf {v w : Scalar} (hv : Summable (fun k => ‖v k‖)) (hw : Summable (fun k => ‖w k‖))
      (p : Lattice) : Summable (fun q => v q*w (p-q)) := by
    have s : Summable (fun z : Lattice × Lattice => ‖v z.2*w (z.1-z.2)‖) :=
      routes.summable_iff.mpr (Summable.mul_norm hv hw)
    exact (s.prod_factor p).of_norm
  rw [←Summable.tsum_finsetSum (fun i hi => sf (ha i hi) (sbc i hi) 0)]
  congr 1
  apply tsum_congr
  intro p
  simp only [convolution,zero_sub,←tsum_mul_left,←mul_assoc]
  rw [←Summable.tsum_finsetSum]
  intro i hi
  simpa only [mul_assoc] using (sf (hb i hi) (hc i hi) (-p)).mul_left (a i p)

theorem triple (a b c : Scalar) (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖))
    (hc : Summable (fun k => ‖c k‖)) :
    mean (fun x => series a x*series b x*series c x) = (∑' p, ∑' q, a p*b q*c (-p-q)).re := by
  simpa only [sum_singleton] using triple_sum ({()}:Finset Unit) (fun _ => a) (fun _ => b) (fun _ => c)
    (fun _ _ => ha) (fun _ _ => hb) (fun _ _ => hc)

end
end Toromi.PeriodMean
