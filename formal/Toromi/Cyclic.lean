import Toromi.ThreeShear
namespace Toromi.Cyclic

def key (p : Wave) : Wave := ⟨p.z,p.x,p.y⟩
def vec (v : Vec) : Vec := ⟨v.z,v.x,v.y⟩
def row (m : Mode) : Mode := ⟨key m.k,vec m.v⟩
def rotate (a : Poly) := a.map row

@[simp] theorem key_eq (p q : Wave) : key p = key q ↔ p = q := by
  cases p; cases q; simp [key, Wave.mk.injEq]; tauto

theorem dot_rotate (k : Wave) (u : Vec) : dotK (key k) (vec u) = dotK k u := by
  ext <;> simp [dotK, Gaussian.plus, Gaussian.scale, key, vec] <;> ring

theorem leray_rotate (k : Wave) (u : Vec) : leray (key k) (vec u) = vec (leray k u) := by
  have h0 : key k = .origin ↔ k = .origin := key_eq k .origin
  have hs : (key k).sq = k.sq := by simp [Wave.sq, key]; ring
  simp only [leray, h0, hs, dot_rotate]
  split <;> rfl

theorem advect_rotate (a b : Mode) : advect (row a) (row b) = vec (advect a b) := by
  change (vec b.v).mul ((⟨0,-1⟩ : Gaussian).times (dotK (key b.k) (vec a.v))) = _
  rw [dot_rotate]; rfl

theorem coeff_rotate (a : Poly) (k : Wave) : coeff (rotate a) (key k) = vec (coeff a k) := by
  induction a with
  | nil => rfl
  | cons m ms ih =>
    change coeff (row m :: rotate ms) (key k) = _
    simp only [Sparse.at_cons, row, key_eq, ih]
    split <;> rfl

theorem lap_rotate (ν : ℚ) (a : Poly) : laplacian ν (rotate a) = rotate (laplacian ν a) := by
  simp only [rotate, laplacian, List.map_map]; apply List.map_congr_left
  intro m _
  have hs : (key m.k).sq = m.k.sq := by simp [key, Wave.sq]; ring
  change (⟨key m.k, (vec m.v).scale (-ν*(key m.k).sq)⟩ : Mode) = _
  rw [hs]; rfl

theorem raw_rotate (a b : Poly) :
    convolution advect (rotate a) (rotate b) = rotate (convolution advect a b) := by
  simp only [convolution, rotate, List.flatMap_map, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro p _
  apply List.map_congr_left
  intro q _
  change (⟨_, advect (row p) (row q)⟩ : Mode) = _
  rw [advect_rotate]; rfl

theorem project_rotate (a : Poly) : project (rotate a) = rotate (project a) := by
  simp only [rotate, project, List.map_map]; apply List.map_congr_left
  intro p _
  change (⟨key p.k, leray (key p.k) (vec p.v)⟩ : Mode) = _
  rw [leray_rotate]; rfl

theorem bilinear_rotate (a b : Poly) (k : Wave) :
    coeff (Sparse.B (rotate a) (rotate b)) (key k) = vec (coeff (Sparse.B a b) k) := by
  rw [Sparse.at_B, Sparse.at_B, raw_rotate, coeff_rotate, leray_rotate]

theorem rhs_rotate (ν : ℚ) (a : Poly) (k : Wave) :
    coeff (rhs ν (rotate a)) (key k) = vec (coeff (rhs ν a) k) := by
  simp only [rhs, coeff_compact, rhsRaw, coeff_add, nonlinear, lap_rotate, raw_rotate, project_rotate,
    coeff_rotate]; rfl

/-- Fixed by the cyclic permutation, a transverse diagonal coefficient vanishes. -/
theorem diagonal_zero (n : ℤ) (hn : n ≠ 0) (v : Vec) (hf : vec v = v)
    (ht : dotK ⟨n,n,n⟩ v = .zero) : v = .zero := by
  obtain ⟨x,y,z⟩ := v
  obtain ⟨h₁,h₂,_⟩ := Vec.mk.inj hf
  dsimp [vec] at h₁ h₂
  subst z; subst y
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hz (s : ℚ) (h : (n:ℚ)*s + n*s + n*s = 0) : s = 0 := by
    apply (mul_eq_zero.mp (show (n:ℚ)*s = 0 by linarith)).resolve_left hn'
  obtain ⟨r,i⟩ := x
  have h := Gaussian.mk.inj ht
  simp [Gaussian.scale, Gaussian.plus] at h
  have hr := hz r h.1
  have hi := hz i h.2
  subst r; subst i; rfl

theorem diagonal_field (u : Wave → Vec) (equivariant : ∀ k, u (key k) = vec (u k))
    (solenoidal : ∀ k, dotK k (u k) = .zero) (n : ℤ) (hn : n ≠ 0) :
    u ⟨n,n,n⟩ = .zero := diagonal_zero n hn _ (equivariant ⟨n,n,n⟩).symm (solenoidal _)

theorem equal_input : (rotate (ThreeShear.input 1)).Perm (ThreeShear.input 1) := by decide +kernel

end Toromi.Cyclic
