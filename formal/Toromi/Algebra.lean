import Toromi.Fourier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Toromi

local macro "coords" : tactic =>
  `(tactic| (ext <;> simp [dot, dotK, Wave.neg, Wave.plus, Wave.origin, Wave.sq, longitudinal, Vec.plus,
    Vec.mul, Vec.conj, Vec.scale, Vec.zero, Gaussian.conj, Gaussian.zero, Gaussian.plus,
    Gaussian.scale, Gaussian.times] <;> ring))

theorem dot_add (u v w : Vec) : dot u (v.plus w) = (dot u v).plus (dot u w) := by coords
theorem dot_symm (u v : Vec) : dot u v = dot v u := by coords
theorem dot_mul (u v : Vec) (c : Gaussian) : dot u (v.mul c) = c.times (dot u v) := by coords
theorem dot_along (u : Vec) (k : Wave) (c : Gaussian) :
    dot u (longitudinal k c) = c.times (dotK k u) := by coords
theorem dotK_add (k : Wave) (u v : Vec) :
    dotK k (u.plus v) = (dotK k u).plus (dotK k v) := by coords
theorem dotK_kadd (p q : Wave) (u : Vec) :
    dotK (p.plus q) u = (dotK p u).plus (dotK q u) := by coords
theorem dotK_neg (k : Wave) (u : Vec) : dotK k.neg u = (dotK k u).scale (-1) := by coords
theorem dotK_along (k : Wave) (c : Gaussian) : dotK k (longitudinal k c) = c.scale k.sq := by coords

theorem sq_ne_zero {k : Wave} (hk : k ≠ .origin) : k.sq ≠ 0 := by
  intro h
  unfold Wave.sq at h
  apply hk
  have sx := sq_nonneg (k.x : ℚ)
  have sy := sq_nonneg (k.y : ℚ)
  have sz := sq_nonneg (k.z : ℚ)
  have hx : (k.x : ℚ)^2 = 0 := by linarith
  have hy : (k.y : ℚ)^2 = 0 := by linarith
  have hz : (k.z : ℚ)^2 = 0 := by linarith
  simpa [Wave.ext_iff, Wave.origin] using And.intro hx (And.intro hy hz)

theorem leray_transverse (k : Wave) (v : Vec) : dotK k (leray k v) = .zero := by
  unfold leray
  split
  · rename_i h
    subst k
    coords
  · rename_i h
    rw [dotK_add, dotK_along]
    ext <;> simp [Gaussian.plus, Gaussian.scale, Gaussian.zero] <;> field_simp [sq_ne_zero h] <;> ring

theorem leray_fixes (k : Wave) (v : Vec) (h : dotK k v = .zero) : leray k v = v := by
  unfold leray
  split
  · rfl
  · rw [h]
    coords

theorem leray_idempotent (k : Wave) (v : Vec) : leray k (leray k v) = leray k v :=
  leray_fixes _ _ (leray_transverse _ _)

theorem leray_linear (k : Wave) (v w : Vec) :
    leray k (v.plus w) = (leray k v).plus (leray k w) := by
  unfold leray
  split
  · rfl
  · coords

theorem paired_leray (k : Wave) (v : Vec) :
    leray k.neg v.conj = (leray k v).conj := by
  have hk : k.neg = .origin ↔ k = .origin := by
    cases k
    simp [Wave.neg, Wave.origin, Wave.mk.injEq]
  unfold leray
  simp only [hk]
  split
  · rfl
  · have he : k.neg.sq = k.sq := by simp [Wave.sq, Wave.neg]
    rw [he]
    coords

theorem paired_advect (p q : Mode) :
    advect ⟨p.k.neg, p.v.conj⟩ ⟨q.k.neg, q.v.conj⟩ = (advect p q).conj := by
  unfold advect
  coords

theorem pressure_work (k : Wave) (u v : Vec) (h : dotK k u = .zero) :
    dot u (leray k v) = dot u v := by
  unfold leray
  split
  · rfl
  · rw [dot_add, dot_along, h]
    coords

theorem plus_zero (v : Vec) : v.plus Vec.zero = v := by coords
theorem zero_plus (v : Vec) : Vec.zero.plus v = v := by coords
theorem dot_zero (v : Vec) : dot v Vec.zero = .zero := by coords

end Toromi
