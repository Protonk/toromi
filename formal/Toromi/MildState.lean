import Toromi.H3Product

namespace Toromi.MildState
open Sobolev PeriodicStability LocalH3 Complex Set
open scoped Topology InnerProductSpace
noncomputable section

theorem length_neg (k : Lattice) : length (-k) = length k := by
  have h : vector (-k) = -vector k := by ext j; fin_cases j <;> simp [vector]
  simp [length,h]

private theorem freq_neg (k : Lattice) : freq (-k) = -freq k := by
  ext j
  fin_cases j <;> simp [freq]

private theorem conj_add (x y : CVec) : conjVec (x+y) = conjVec x + conjVec y := by
  ext j
  simp [conjVec]

private theorem conj_smul (c : ℂ) (x : CVec) : conjVec (c • x) = star c • conjVec x := by
  ext j
  simp [conjVec]

private theorem conj_real (c : ℝ) (x : CVec) : conjVec (c • x) = c • conjVec x := by
  change conjVec ((c:ℂ) • x) = (c:ℂ) • conjVec x
  rw [conj_smul]
  simp

private def conjugation : CVec →L[ℝ] CVec :=
  { toFun := conjVec
    map_add' := conj_add
    map_smul' := conj_real
    cont := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
      (continuous_pi (fun j => continuous_star.comp (PiLp.continuous_apply 2 _ j))) }

theorem even_weight (c : Lattice → ℝ) (even : ∀ k, c (-k) = c k)
    {a : Coeffs} (h : admissible a) : admissible (fun k => c k • a k) := by
  refine ⟨by simp [h.1],fun k => by dsimp; rw [even,h.2.1,conj_real],?_⟩
  intro k
  change inner ℂ (freq k) ((c k:ℂ) • a k) = 0
  rw [inner_smul_right,h.2.2,mul_zero]

/-- Closed real subspace of square-summable weighted coordinates. Removing a real
even Sobolev weight recovers the mean-zero, real, divergence-free Fourier field. -/
def space : Submodule ℝ Hilbert where
  carrier := {x | admissible (fun k => x k)}
  zero_mem' := ⟨rfl,fun _ => by ext j; simp [conjVec],fun _ => inner_zero_right _⟩
  add_mem' {x y} hx hy := by
    obtain ⟨x0,xr,xd⟩ := hx
    obtain ⟨y0,yr,yd⟩ := hy
    dsimp only at x0 xr xd y0 yr yd
    refine ⟨by change x 0+y 0=0; rw [x0,y0,add_zero],?_,?_⟩
    · intro k
      change x (-k)+y (-k)=conjVec (x k+y k)
      rw [xr,yr,conj_add]
    · intro k
      change inner ℂ (freq k) (x k+y k)=0
      rw [inner_add_right,xd,yd,add_zero]
  smul_mem' c _ hx := even_weight (fun _ => c) (fun _ => rfl) hx

abbrev State := ↥space

private theorem closed : IsClosed (space : Set Hilbert) := by
  let e (k : Lattice) := lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k
  have h0 : IsClosed {x : Hilbert | e 0 x = 0} := isClosed_eq (e 0).continuous continuous_const
  have hr (k : Lattice) : IsClosed {x : Hilbert | e (-k) x = conjugation (e k x)} :=
    isClosed_eq (e _).continuous (conjugation.continuous.comp (e _).continuous)
  have hd (k : Lattice) : IsClosed {x : Hilbert | inner ℂ (freq k) (e k x) = 0} :=
    isClosed_eq (continuous_const.inner (e k).continuous) continuous_const
  have eq : (space : Set Hilbert) = {x | e 0 x = 0} ∩
      (⋂ k, {x | e (-k) x = conjugation (e k x)}) ∩ ⋂ k, {x | inner ℂ (freq k) (e k x) = 0} := by
    ext x
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [eq]
  exact (h0.inter (isClosed_iInter hr)).inter (isClosed_iInter hd)

instance : CompleteSpace State := closed.isComplete.completeSpace_coe

def raw (x : State) (k : Lattice) : CVec := (length k^3)⁻¹ • (x:Hilbert) k

theorem raw_admissible (x : State) : admissible (raw x) :=
  even_weight _ (fun k => by rw [length_neg]) x.property

theorem raw_modes (x : State) (k : Lattice) : weighted 3 (raw x) k = (x:Hilbert) k := by
  by_cases hk : k=0
  · subst k
    simp [weighted,raw,x.property.1]
  · have p := (zero_lt_one.trans_le (frequency_gap hk)).ne'
    simp [weighted,raw,smul_smul,p]

theorem raw_regular (x : State) : regular 3 (raw x) := by
  have h := (lp.memℓp (x:Hilbert)).summable (by norm_num : 0 < (2:ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,regular,←norm_weighted,raw_modes] using h

theorem raw_size (x : State) : sizeAt 3 (raw x) = ‖x‖ :=
  (weighted_norm _ (fun k => (raw_modes x k).symm)).symm

theorem raw_converges (x y : State) : converges (raw x) (raw y) :=
  convolution_converges (lower_order (raw_admissible x).1 (by decide) (raw_regular x))
    (lower_order (raw_admissible y).1 (by decide) (raw_regular y))

private theorem inner_conj (k : Lattice) (u : CVec) :
    inner ℂ (freq k) (conjVec u) = star (inner ℂ (freq k) u) := by
  simp [PiLp.inner_apply,freq,conjVec,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]

private theorem proj_conj (k : Lattice) (u : CVec) :
    projection (-k) (conjVec u) = conjVec (projection k u) := by
  have freqReal : conjVec (freq k) = freq k := by ext j; fin_cases j <;> simp [freq,conjVec]
  have conjsub (a b : CVec) : conjVec (a-b) = conjVec a-conjVec b := by ext j; simp [conjVec]
  simp only [projection,freq_neg,length_neg,inner_neg_left,inner_conj,conjsub,conj_smul,freqReal]
  simp [neg_div]

set_option maxHeartbeats 600000 in
theorem product_admissible {a b : Coeffs} (ha : admissible a) (hb : admissible b)
    (hs : converges a b) : admissible (bilinear a b) := by
  refine ⟨?_,?_,fun k => projected_transverse k _⟩
  · have hz (p : Lattice) : advectTerm a b 0 p=0 := by
      simp only [advectTerm,zero_sub,freq_neg,inner_neg_left,ha.2.2]
      simp
    simp [bilinear,hz,projection]
  · intro k
    have eq (p : Lattice) : advectTerm a b (-k) (-p) = conjugation (advectTerm a b k p) := by
      have neg : -k - -p = -(k-p) := by abel
      simp only [advectTerm,neg,ha.2.1,hb.2.1,freq_neg,inner_neg_left,inner_conj]
      change _ = conjVec ((-I * inner ℂ (freq (k-p)) (a p)) • b (k-p))
      rw [conj_smul]
      simp
    have h := (Equiv.neg Lattice).tsum_eq (advectTerm a b (-k))
    simp only [Equiv.neg_apply,eq,←conjugation.map_tsum (hs k)] at h
    change projection (-k) (∑' p, advectTerm a b (-k) p) = _
    rw [←h]
    exact proj_conj k (∑' p, advectTerm a b k p)

def packed {s : ℕ} (a : Coeffs) (regularity : regular s a) (legal : admissible a) : State :=
  ⟨pack s a regularity, even_weight (fun k => length k ^ s) (fun k => by rw [length_neg]) legal⟩

def product (x y : State) : State :=
  packed (bilinear (raw x) (raw y))
    (bilinear_h2 (raw_admissible x).1 (raw_admissible y).1 (raw_admissible x).2.2
      (raw_regular x) (raw_regular y)).1
    (product_admissible (raw_admissible x) (raw_admissible y) (raw_converges x y))

theorem product_bound (x y : State) : ‖product x y‖ ≤ 64*‖x‖*‖y‖ := by
  have est := (bilinear_h2 (raw_admissible x).1 (raw_admissible y).1 (raw_admissible x).2.2
    (raw_regular x) (raw_regular y)).2
  rw [raw_size,raw_size] at est
  exact (weighted_norm (product x y).val (fun _ => rfl)).le.trans est

theorem ext_modes {a b : State} (h : ∀ k, (a:Hilbert) k = (b:Hilbert) k) : a=b :=
  Subtype.ext (lp.ext (funext h))

theorem product_modes (x y : State) (k : Lattice) :
    (product x y : Hilbert) k = weighted 2 (bilinear (raw x) (raw y)) k := rfl

private theorem raw_add (x y : State) (k : Lattice) : raw (x+y) k = raw x k + raw y k :=
  smul_add ..

private theorem raw_smul (r : ℝ) (x : State) (k : Lattice) : raw (r • x) k = r • raw x k := by
  change (length k^3)⁻¹ • (r • (x:Hilbert) k) = r • ((length k^3)⁻¹ • (x:Hilbert) k)
  exact smul_comm ..

private theorem proj_add (k : Lattice) (a b : CVec) :
    projection k (a+b) = projection k a + projection k b := by
  simp only [projection, inner_add_right, add_div, add_smul]
  abel

private theorem proj_smul (k : Lattice) (r : ℝ) (a : CVec) :
    projection k (r • a) = r • projection k a := by
  change projection k ((r:ℂ) • a) = (r:ℂ) • projection k a
  simp only [projection,inner_smul_right,smul_sub,smul_smul,mul_div_assoc]

/-- Both ordered Fourier inputs vary continuously in the physical H³ state space. -/
theorem bounded_product : IsBoundedBilinearMap ℝ (fun p : State × State => product p.1 p.2) where
  add_left x y z := by
    apply ext_modes
    intro k
    change weighted 2 (bilinear (raw (x+y)) (raw z)) k =
      weighted 2 (bilinear (raw x) (raw z)) k + weighted 2 (bilinear (raw y) (raw z)) k
    have eq (p) : advectTerm (raw (x+y)) (raw z) k p =
        advectTerm (raw x) (raw z) k p + advectTerm (raw y) (raw z) k p := by
      simp [advectTerm,raw_add,inner_add_right,mul_add,add_smul]
    simp only [weighted,bilinear,eq,((raw_converges x z) k).tsum_add ((raw_converges y z) k),proj_add,smul_add]
  add_right x y z := by
    apply ext_modes
    intro k
    change weighted 2 (bilinear (raw x) (raw (y+z))) k =
      weighted 2 (bilinear (raw x) (raw y)) k + weighted 2 (bilinear (raw x) (raw z)) k
    have eq (p) : advectTerm (raw x) (raw (y+z)) k p =
        advectTerm (raw x) (raw y) k p + advectTerm (raw x) (raw z) k p := by
      simp [advectTerm,raw_add,smul_add]
    simp only [weighted,bilinear,eq,((raw_converges x y) k).tsum_add ((raw_converges x z) k),proj_add,smul_add]
  smul_left r x y := by
    apply ext_modes
    intro k
    change weighted 2 (bilinear (raw (r • x)) (raw y)) k = r • weighted 2 (bilinear (raw x) (raw y)) k
    have eq (p) : advectTerm (raw (r • x)) (raw y) k p = r • advectTerm (raw x) (raw y) k p := by
      simp only [advectTerm,raw_smul]
      change (-I*inner ℂ (freq (k-p)) ((r:ℂ) • raw x p)) • raw y (k-p) =
        (r:ℂ) • ((-I*inner ℂ (freq (k-p)) (raw x p)) • raw y (k-p))
      rw [inner_smul_right,smul_smul]
      congr 1
      ring
    simp only [weighted,bilinear,eq,tsum_const_smul'',proj_smul]
    exact smul_comm ..
  smul_right r x y := by
    apply ext_modes
    intro k
    change weighted 2 (bilinear (raw x) (raw (r • y))) k = r • weighted 2 (bilinear (raw x) (raw y)) k
    have eq (p) : advectTerm (raw x) (raw (r • y)) k p = r • advectTerm (raw x) (raw y) k p := by
      simp only [advectTerm,raw_smul]
      exact smul_comm ..
    simp only [weighted,bilinear,eq,tsum_const_smul'',proj_smul]
    exact smul_comm ..
  bound := ⟨64,by norm_num,product_bound⟩

end
end Toromi.MildState
