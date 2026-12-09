import Toromi.Algebra

namespace Toromi

private def total {α : Type} (xs : List α) (f : α → ℚ) : ℚ :=
  xs.foldr (fun x a => f x + a) 0

private theorem total_mapSum {α} (xs : List α) (f : α → ℚ) : (xs.map f).sum = total xs f := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [total, ih]

private theorem total_zero {α} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 0 + total xs _ = 0; simp [ih]

private theorem total_congr {α} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x = g x) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + total xs f = g x + total xs g
    rw [h x (.head _), ih (fun t ht => h t (.tail _ ht))]

private theorem total_add {α} (l : List α) (f g : α → ℚ) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => norm_num [total]
  | cons x xs ih => change _ + total xs _ = (_ + total xs _) + (_ + total xs _); rw [ih]; ring

private theorem total_swap {α β} (l : List α) (m : List β) (f : α → β → ℚ) :
    total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => exact (total_zero m).symm
  | cons a l ih =>
    change total m (f a) + total l _ = total m (fun b => f a b + total l _)
    rw [total_add, ih]

private theorem total_map {α β} (l : List α) (f : α → β) (g : β → ℚ) :
    total (l.map f) g = total l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => change _ + total (l.map f) g = _ + total l _; rw [ih]

private theorem total_append {α} (l m : List α) (f : α → ℚ) :
    total (l ++ m) f = total l f + total m f := by
  induction l with
  | nil => simp [total]
  | cons a l ih => change _ + total (l ++ m) f = (_ + total l f) + _; rw [ih]; ring

private theorem total_flatMap {α β} (l : List α) (f : α → List β) (g : β → ℚ) :
    total (l.flatMap f) g = total l (fun x => total (f x) g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, total_append, ih]; rfl

private theorem keys_nodup (u : Poly) : (keys u).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

private theorem outside_keys (u : Poly) (k : Wave) (h : k ∉ keys u) : coeff u k = .zero := by
  apply coeff_outside
  intro he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  apply h
  simp only [keys, List.mem_reverse, List.mem_dedup, List.mem_flatMap]
  exact ⟨m, hm, .head _⟩

private theorem coeff_table (ks : List Wave) (w : Wave → Vec) (k : Wave) (h : ks.Nodup) :
    coeff (ks.map fun j => ⟨j, w j⟩) k = if k ∈ ks then w k else .zero := by
  induction ks with
  | nil => simp [coeff]
  | cons j js ih =>
    obtain ⟨hn, hh⟩ := List.nodup_cons.mp h
    change (if j = k then (w j).plus (coeff _ k) else coeff _ k) = _
    rw [ih hh]
    by_cases e : j = k
    · subst j; simp [hn, plus_zero]
    · simp [e, Ne.symm e]

private theorem coeff_filter (u : Poly) (k : Wave) :
    coeff (u.filter (·.v != Vec.zero)) k = coeff u k := by
  induction u with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.filter_cons, bne_iff_ne]
    split
    · change (if m.k = k then m.v.plus (coeff _ k) else coeff _ k) =
        (if m.k = k then m.v.plus (coeff ms k) else coeff ms k)
      rw [ih]
    · rename_i h
      rw [ih]
      change coeff ms k = if m.k = k then m.v.plus (coeff ms k) else coeff ms k
      simp [not_ne_iff.mp h, zero_plus]

theorem coeff_compact (u : Poly) (k : Wave) : coeff (compact u) k = coeff u k := by
  rw [compact, coeff_filter, coeff_table _ _ _ (keys_nodup u)]
  split
  · rfl
  · rename_i h; exact (outside_keys _ _ h).symm

private theorem dot_coeff (v : Vec) (u : Poly) (k : Wave) :
    (dot v (coeff u k)).re = total u (fun m => if m.k = k then (dot v m.v).re else 0) := by
  induction u with
  | nil => simp [coeff, dot_zero, total, Gaussian.zero]
  | cons m ms ih =>
    change (dot v (if m.k = k then m.v.plus (coeff ms k) else coeff ms k)).re = _ + total ms _
    by_cases e : m.k = k <;> simp [e, dot_add, Gaussian.plus, ih]

private theorem total_at (ks : List Wave) (f : Wave → ℚ) (k : Wave) (h : ks.Nodup) :
    total ks (fun j => if k = j then f j else 0) = if k ∈ ks then f k else 0 := by
  induction ks with
  | nil => simp [total]
  | cons j js ih =>
    obtain ⟨hn, hh⟩ := List.nodup_cons.mp h
    change (if k = j then f j else 0) + total js _ = _
    rw [ih hh]
    by_cases e : k = j
    · subst j; simp [hn]
    · simp [e]

private def contribution (p q : Mode) : Mode :=
  ⟨p.k.plus q.k, leray (p.k.plus q.k) (advect p q)⟩

private def work (r m : Mode) : ℚ :=
  if r.k = m.k.neg then (dot m.v r.v).re else 0

private theorem neg_neg (k : Wave) : k.neg.neg = k := by ext <;> simp [Wave.neg]
private theorem triad_swap (p q r : Wave) : r = (p.plus q).neg ↔ q = (p.plus r).neg := by
  simp only [Wave.ext_iff, Wave.neg, Wave.plus]
  omega

private theorem triad_cancel (p q r : Mode) (hp : dotK p.k p.v = .zero)
    (hr : dotK r.k r.v = .zero) (hq : dotK q.k q.v = .zero) :
    work r (contribution p q) + work q (contribution p r) = 0 := by
  change (if r.k = (p.k.plus q.k).neg then (dot (leray _ (advect p q)) r.v).re else 0) +
    (if q.k = (p.k.plus r.k).neg then (dot (leray _ (advect p r)) q.v).re else 0) = 0
  by_cases e : r.k = (p.k.plus q.k).neg
  · have e' := (triad_swap _ _ _).mp e
    simp only [if_pos e, if_pos e']
    have pr : dotK (p.k.plus q.k) r.v = .zero := by
      rw [← neg_neg (p.k.plus q.k), ← e, dotK_neg, hr]; decide +kernel
    have pq : dotK (p.k.plus r.k) q.v = .zero := by
      rw [← neg_neg (p.k.plus r.k), ← e', dotK_neg, hq]; decide +kernel
    rw [dot_symm (leray _ _) r.v, dot_symm (leray _ _) q.v,
      pressure_work _ _ _ pr, pressure_work _ _ _ pq]
    simp only [advect, dot_mul, e, dotK_neg, dotK_kadd, hp]
    rw [dot_symm q.v r.v]
    simp [Gaussian.zero, Gaussian.times, Gaussian.scale, Gaussian.plus]
  · have en := mt (triad_swap p.k q.k r.k).mpr e
    simp [e, en]

/-- The real part of the zero Fourier coefficient of the bilinear physical product. -/
def meanWork (u a : Poly) : ℚ := total a (fun m => (dot m.v (coeff u m.k.neg)).re)

private theorem antisym_sum (u : Poly) (f : Mode → Mode → ℚ)
    (h : ∀ q ∈ u, ∀ r ∈ u, f q r + f r q = 0) :
    total u (fun q => total u (f q)) = 0 := by
  have eq := total_swap u u f
  have add := total_add u (fun q => total u (f q)) (fun q => total u (fun r => f r q))
  have hzero : total u (fun q => total u (f q) + total u (fun r => f r q)) = 0 := by
    rw [← total_zero u]
    apply total_congr
    intro q hq
    rw [← total_add, ← total_zero u]
    exact total_congr _ _ _ (h q hq)
  linarith

theorem nonlinear_work_zero (u : Poly) (h : ∀ m ∈ u, dotK m.k m.v = .zero) :
    meanWork u (nonlinear u) = 0 := by
  unfold meanWork nonlinear project convolution
  rw [total_map, total_flatMap, ← total_zero u]
  apply total_congr
  intro p hp
  rw [total_map]
  change total u (fun q => (dot (contribution p q).v (coeff u (contribution p q).k.neg)).re) = 0
  simp_rw [dot_coeff]
  exact antisym_sum u (fun q r => work r (contribution p q))
    (fun q hq r hr => triad_cancel p q r (h p hp) (h r hr) (h q hq))

/-- Conjugate symmetry converts bilinear zero-frequency pairing to Hermitian work. -/
theorem energyRate_eq_meanWork (u a : Poly)
    (real : ∀ k, coeff u k.neg = (coeff u k).conj) : energyRate u a = meanWork u a := by
  unfold energyRate meanWork
  rw [total_mapSum]
  simp_rw [dot_coeff]
  rw [total_swap]
  apply total_congr
  intro m _
  rw [total_at (keys u) (fun j => (dot (coeff u j).conj m.v).re) m.k (keys_nodup u), ← dot_coeff, real, dot_symm m.v]
  split
  · rfl
  · rename_i hk
    rw [outside_keys _ _ hk]
    have ez : Vec.zero.conj = Vec.zero := by decide +kernel
    rw [ez, dot_symm, dot_zero]; rfl

theorem nonlinear_energy_cancel (u : Poly) (real : ∀ k, coeff u k.neg = (coeff u k).conj)
    (sol : ∀ m ∈ u, dotK m.k m.v = .zero) : energyRate u (nonlinear u) = 0 :=
  (energyRate_eq_meanWork _ _ real).trans (nonlinear_work_zero _ sol)

private theorem v_assoc (a b c : Vec) : (a.plus b).plus c = a.plus (b.plus c) := by
  ext <;> simp [Vec.plus, Gaussian.plus, add_assoc]

theorem coeff_add (u v : Poly) (k : Wave) : coeff (add u v) k = (coeff u k).plus (coeff v k) := by
  induction u with
  | nil => exact (zero_plus _).symm
  | cons m ms ih =>
    change (if m.k = k then m.v.plus (coeff (add ms v) k) else coeff (add ms v) k) =
      (if m.k = k then m.v.plus (coeff ms k) else coeff ms k).plus _
    split <;> simp [ih, v_assoc]

theorem coeff_laplacian (ν : ℚ) (u : Poly) (k : Wave) :
    coeff (laplacian ν u) k = (coeff u k).scale (-ν * k.sq) := by
  induction u with
  | nil => ext <;> simp [coeff, laplacian, Vec.zero, Vec.scale, Gaussian.zero, Gaussian.scale]
  | cons m ms ih =>
    change (if m.k = k then (m.v.scale _).plus (coeff (laplacian ν ms) k) else coeff (laplacian ν ms) k) =
      (if m.k = k then m.v.plus (coeff ms k) else coeff ms k).scale _
    split
    · rename_i e; rw [e, ih]; ext <;> simp [Vec.scale, Gaussian.scale, Vec.plus, Gaussian.plus, mul_add]
    · exact ih

private theorem total_scale {α} (l : List α) (f : α → ℚ) (t : ℚ) :
    total l (fun a => t * f a) = t * total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih => change _ + total l _ = _ * (_ + total l f); rw [ih]; ring

theorem energy_identity (ν : ℚ) (u : Poly) (real : ∀ k, coeff u k.neg = (coeff u k).conj)
    (sol : ∀ m ∈ u, dotK m.k m.v = .zero) :
    energyRate u (rhs ν u) = -ν * dissipation u := by
  have h := nonlinear_energy_cancel u real sol
  simp only [energyRate, total_mapSum] at h ⊢
  simp only [rhs, rhsRaw, coeff_compact, coeff_add, coeff_laplacian, dot_add, Gaussian.plus]
  rw [total_add, h, add_zero]
  unfold dissipation
  rw [total_mapSum, ← total_scale]
  apply total_congr
  intro k _
  simp [dot, Vec.absSq, Vec.conj, Vec.scale, Gaussian.plus, Gaussian.times, Gaussian.conj,
    Gaussian.scale, Gaussian.absSq]
  ring

end Toromi
