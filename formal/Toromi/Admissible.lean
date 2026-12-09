import Toromi.Energy
import Mathlib.Data.List.Perm.Basic

namespace Toromi

private theorem ml (u : Poly) (m : Mode) (h : m ∈ u) : m.k ∈ keys u := by
  simp only [keys, List.mem_reverse, List.mem_dedup, List.mem_flatMap]
  exact ⟨m, h, .head _⟩

private theorem neg_twice (k : Wave) : k.neg.neg = k := by ext <;> simp [Wave.neg]

private theorem absent (u : Poly) (k : Wave) (h : k ∉ keys u) : coeff u k = .zero := by
  apply coeff_outside
  rintro he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact h (ml u m hm)

theorem real_iff (u : Poly) : isReal u = true ↔ ∀ k, coeff u k.neg = (coeff u k).conj := by
  simp only [isReal, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h k
    by_cases hk : k ∈ keys u
    · exact h k hk
    · have other : k.neg ∉ keys u := by
        simp only [keys, List.mem_reverse, List.mem_dedup, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false] at hk ⊢
        rintro ⟨m, hm, e | e⟩
        · exact hk ⟨m, hm, .inr (by rw [← e, neg_twice])⟩
        · exact hk ⟨m, hm, .inl (by simpa [neg_twice] using congrArg Wave.neg e)⟩
      rw [absent _ _ hk, absent _ _ other]
      decide +kernel
  · exact fun h k _ => h k

theorem compact_solenoidal (u : Poly) (h : isSolenoidal u = true) :
    ∀ m ∈ compact u, dotK m.k m.v = .zero := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
  exact of_decide_eq_true (List.all_eq_true.mp h k hk)

theorem checked_energy_identity (ν : ℚ) (u : Poly) (h : isReal u = true) (s : isSolenoidal u = true) :
    energyRate (compact u) (rhs ν (compact u)) = -ν * dissipation (compact u) := by
  apply energy_identity _ _ _ (compact_solenoidal u s)
  simpa only [coeff_compact] using (real_iff u).mp h

private theorem dotK_scale (k : Wave) (v : Vec) (t : ℚ) : dotK k (v.scale t) = (dotK k v).scale t := by
  ext <;> simp [dotK, Vec.scale, Gaussian.plus, Gaussian.scale] <;> ring

theorem coeff_project (u : Poly) (k : Wave) : coeff (project u) k = leray k (coeff u k) := by
  induction u with
  | nil => exact (leray_fixes k .zero (by ext <;> simp [dotK, Vec.zero, Gaussian.zero, Gaussian.plus, Gaussian.scale])).symm
  | cons m ms ih =>
    change (if m.k = k then (leray m.k m.v).plus (coeff (project ms) k) else coeff (project ms) k) =
      leray k (if m.k = k then m.v.plus (coeff ms k) else coeff ms k)
    split
    · rename_i e; rw [e, ih, leray_linear]
    · exact ih

theorem rhs_transverse (ν : ℚ) (u : Poly) (h : ∀ k, dotK k (coeff u k) = .zero) (k : Wave) :
    dotK k (coeff (rhs ν u) k) = .zero := by
  rw [rhs, coeff_compact, rhsRaw, coeff_add, coeff_laplacian, nonlinear, coeff_project,
    dotK_add, dotK_scale, h, leray_transverse]
  ext <;> simp [Gaussian.zero, Gaussian.plus, Gaussian.scale]

private theorem coeff_allzero (u : Poly) (k : Wave) (h : ∀ m ∈ u, m.k = k → m.v = .zero) :
    coeff u k = .zero := by
  induction u with
  | nil => rfl
  | cons m ms ih =>
    change (if m.k = k then m.v.plus (coeff ms k) else coeff ms k) = _
    rw [ih (fun t ht => h t (.tail _ ht))]
    split
    · rename_i e; rw [h m (.head _) e, zero_plus]
    · rfl

theorem rhs_mean_zero (ν : ℚ) (u : Poly) (h : ∀ m ∈ u, dotK m.k m.v = .zero) :
    coeff (rhs ν u) .origin = .zero := by
  rw [rhs, coeff_compact, rhsRaw, coeff_add, coeff_laplacian, nonlinear, coeff_project]
  have c0 : coeff (convolution advect u u) .origin = .zero := by
    apply coeff_allzero
    intro m hm
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq
    intro e
    have neg : q.k = p.k.neg := by
      change p.k.plus q.k = Wave.origin at e
      simp only [Wave.ext_iff, Wave.plus, Wave.neg, Wave.origin] at e ⊢
      omega
    simp only [advect, neg, dotK_neg, h p hp]
    ext <;> simp [Vec.mul, Vec.zero, Gaussian.times, Gaussian.scale, Gaussian.zero]
  rw [c0]
  ext <;> simp [leray, Wave.sq, Wave.origin, Vec.zero, Vec.plus, Vec.scale, Gaussian.zero,
    Gaussian.plus, Gaussian.scale]

/-- Conjugate pairing of the input terms as a multiset allows repeated keys. -/
def mirror (m : Mode) : Mode := ⟨m.k.neg, m.v.conj⟩

private theorem mirror_lap (ν : ℚ) (m : Mode) :
    mirror ⟨m.k, m.v.scale (-ν * m.k.sq)⟩ = ⟨m.k.neg, m.v.conj.scale (-ν * m.k.neg.sq)⟩ := by
  unfold mirror
  congr 1
  ext <;> simp [Wave.sq, Wave.neg, Vec.scale, Vec.conj, Gaussian.conj, Gaussian.scale]

private def interaction (p q : Mode) : Mode := ⟨p.k.plus q.k, leray (p.k.plus q.k) (advect p q)⟩

private theorem mirror_term (p q : Mode) : mirror (interaction p q) = interaction (mirror p) (mirror q) := by
  have e : p.k.neg.plus q.k.neg = (p.k.plus q.k).neg := by ext <;> simp [Wave.plus, Wave.neg, add_comm]
  simp only [mirror, interaction, e, paired_advect, paired_leray]

private theorem rhs_pairs (ν : ℚ) (u : Poly) (h : (u.map mirror).Perm u) :
    ((rhsRaw ν u).map mirror).Perm (rhsRaw ν u) := by
  unfold rhsRaw add
  rw [List.map_append]
  apply List.Perm.append
  · have commute : (laplacian ν u).map mirror = laplacian ν (u.map mirror) := by
      simp only [laplacian, List.map_map]
      apply List.map_congr_left
      intro m _
      exact mirror_lap ν m
    rw [commute]
    exact h.map _
  · have form (v : Poly) : nonlinear v = v.flatMap (fun p => v.map (interaction p)) := by
      simp only [nonlinear, project, convolution, List.map_flatMap, List.map_map]
      rfl
    rw [form, List.map_flatMap]
    have pairperm := h.flatMap (f := fun p => (u.map mirror).map (interaction p))
        (g := fun p => u.map (interaction p)) (fun p _ => h.map (interaction p))
    simpa [List.flatMap_map, List.map_map, Function.comp_def, mirror_term] using pairperm

private theorem coeff_cons (m : Mode) (u : Poly) (k : Wave) :
    coeff (m :: u) k = if m.k = k then m.v.plus (coeff u k) else coeff u k := rfl

private theorem coeff_perm {u v : Poly} (h : u.Perm v) (k : Wave) : coeff u k = coeff v k := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [coeff_cons, ih]
  | swap a b l =>
    by_cases ha : a.k = k <;> by_cases hb : b.k = k <;> simp [coeff_cons, ha, hb]
    ext <;> simp [Vec.plus, Gaussian.plus] <;> ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem coeff_mirror (u : Poly) (k : Wave) : coeff (u.map mirror) k.neg = (coeff u k).conj := by
  induction u with
  | nil => change Vec.zero = Vec.zero.conj; decide +kernel
  | cons m ms ih =>
    have iff : m.k.neg = k.neg ↔ m.k = k := ⟨fun e => by simpa [neg_twice] using congrArg Wave.neg e, congrArg _⟩
    change (if m.k.neg = k.neg then m.v.conj.plus (coeff _ _) else coeff _ _) =
      (if m.k = k then m.v.plus (coeff ms k) else coeff ms k).conj
    simp only [iff, ih]
    split
    · ext <;> simp [Vec.plus, Vec.conj, Gaussian.conj, Gaussian.plus, add_comm]
    · rfl

theorem rhs_real (ν : ℚ) (u : Poly) (h : (u.map mirror).Perm u) (k : Wave) :
    coeff (rhs ν u) k.neg = (coeff (rhs ν u) k).conj := by
  simp only [rhs, coeff_compact]
  rw [← coeff_mirror, coeff_perm (rhs_pairs ν u h)]

end Toromi
