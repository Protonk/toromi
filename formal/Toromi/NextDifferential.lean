import Toromi.NextWeakPair

namespace Toromi.NextReceiver
open Sobolev PeriodicStability EndpointConversion FixedReceiver SignedObservable CubicReference
open scoped InnerProductSpace
noncomputable section

private def partner (r : Mode) := NextData.m.plus r.k.neg
private def rawTest (r : Mode) : Vec :=
  let ca := r.v.y.re-r.v.z.re
  let ma := 3*r.v.x.re+2*r.v.y.re+2*r.v.z.re
  ThreeShear.realVec (3*ca/2) ((2*ca+ma)/2) ((2*ca-ma)/2)

private def testPair (r : Mode) : Poly :=
  let q := partner r
  let v := rawTest r
  [⟨q,leray q v⟩,⟨q.neg,leray q.neg v⟩]

private theorem reorder : NextData.w.Perm (CubicData.C0.flatMap testPair) := by decide +kernel

private theorem no_pressure (u : Coeffs) (hu : admissible u) (k : Wave) (v : Vec) :
    (inner ℂ (packed (leray k v)) (u (seat k))).re =
    (inner ℂ (packed v) (u (seat k))).re := by
  rw [show k = wave (seat k) from rfl,FiniteEvolution.packed_pressure]
  change (inner ℂ (projection (seat k) (packed v)) (u (seat k))).re = _
  simp [projection,inner_sub_left,inner_smul_left,hu.2.2]
  rfl

private def symmetric (r : Mode) (u : Coeffs) : ℝ :=
  let b := u (seat (partner r))
  work m (packed r.v) b test + work m b (packed r.v) test

private theorem one_pair (u : Coeffs) (hu : admissible u) (r : Mode) (hr : r ∈ CubicData.C0) :
    symmetric r u = weakPair (testPair r) u := by
  simp only [weakPair,testPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    no_pressure u hu,add_zero]
  rw [show seat (partner r).neg = -(seat (partner r)) from rfl,hu.2.1]
  unfold symmetric
  generalize u (seat (partner r)) = z
  have real : ∀ r ∈ CubicData.C0, r.v.x.im = 0 ∧ r.v.y.im = 0 ∧ r.v.z.im = 0 := by decide +kernel
  obtain ⟨hx,hy,hz⟩ := real r hr
  norm_num [work,m,test,FixedReceiver.test,rawTest,ThreeShear.realVec,packed,Interpretation.component,
    Interpretation.embed,conjVec,freq,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,
    Matrix.cons_val_two,Complex.mul_re,Complex.mul_im,hx,hy,hz,show (2 : Fin 3) ≠ 0 by decide]
  ring

private def axes := CubicData.C0.map (fun r => seat r.k)

private theorem summed_axes (H : Lattice → CVec → ℝ) (h0 : ∀ p, H p 0 = 0) :
    (∑' p, H p ((ref 0) p)) =
    (CubicData.C0.map (fun r => H (seat r.k) (packed r.v))).sum := by
  classical
  have nodup : axes.Nodup := by decide +kernel
  have rows : ∀ r ∈ CubicData.C0, coeff CubicData.C0 r.k = r.v := by decide +kernel
  rw [tsum_eq_sum (s := axes.toFinset),List.sum_toFinset _ nodup]
  · unfold axes
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    change H (seat r.k) (ref 0 (seat r.k)) = _
    rw [ref_zero]
    change H (seat r.k) (packed (coeff CubicData.C0 r.k)) = _
    rw [rows r hr]
  · intro p hp
    rw [ref_zero,coefficients_zero, h0]
    apply coeff_outside
    intro hk
    obtain ⟨r,hr,hk⟩ := List.mem_map.mp hk
    apply hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,congrArg seat hk⟩)

theorem linear_weak (u : Coeffs) (hu : admissible u) (su : regular 5 u) :
    linear u = weakPair NextData.w u := by
  let a := ref 0
  have ha := reference_admissible 0
  have sa := reference_regular 5 0
  have obs (x y : Coeffs) (hx : admissible x) (hy : admissible y) (sx : regular 5 x) (sy : regular 5 y) :
      Y (bilinear x y m) = modeSum m test x y :=
    projected_work m test perpendicular x y hx.2.2 (convolution_converges
      (lower_order hx.1 (by decide) sx) (lower_order hy.1 (by decide) sy) m)
  rw [linear,obs _ _ ha hu sa su,obs _ _ hu ha su sa]
  have swap : modeSum m test u a = ∑' p, work m (u (m-p)) (a p) test := by
    simpa [modeSum] using ((Equiv.subLeft m).tsum_eq (fun q => work m (u q) (a (m-q)) test)).symm
  change modeSum m test a u + modeSum m test u a = _
  rw [swap,modeSum]
  have left := summed_axes (fun p z => work m z (u (m-p)) test) (by simp [work])
  have right := summed_axes (fun p z => work m (u (m-p)) z test) (by simp [work])
  change (∑' p, work m ((ref 0) p) (u (m-p)) test) + (∑' p, work m (u (m-p)) ((ref 0) p) test) = _
  rw [left,right,←List.sum_map_add]
  change (CubicData.C0.map (fun r => symmetric r u)).sum = _
  have h := List.map_congr_left (f := fun r => symmetric r u)
    (g := fun r => weakPair (testPair r) u) (fun r hr => one_pair u hu r hr)
  rw [h]
  unfold weakPair
  rw [(reorder.map _).sum_eq]
  induction CubicData.C0 with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,List.sum_append,List.sum_cons,ih]

end
end Toromi.NextReceiver
