import Toromi.SobolevSeries
import Toromi.ProducedMode
import Toromi.Orthogonality

namespace Toromi.EndpointConversion

open Sobolev Finset
noncomputable section

def wave (k : Lattice) : Wave := ⟨k.1, k.2.1, k.2.2⟩
def l1Length (k : Lattice) : ℕ := ThreeShear.length₁ (wave k)
def weighted (v : Lattice → CVec) (k : Lattice) : ℝ := 2 ^ l1Length k * ‖v k‖

/-- The cut is in integer ℓ¹ shells. The homogeneous Sobolev norm uses Euclidean length. -/
theorem euclidean_le_l1 (k : Lattice) : length k ≤ (l1Length k : ℝ) := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin 3)))
    (f := fun j => ‖vector k j‖) (fun j _ => norm_nonneg _)
  rw [length, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · simpa [Fin.sum_univ_three, vector, l1Length, wave, ThreeShear.length₁] using h

def ratio (m : ℕ) : ℝ := (m : ℝ)^3 / 2^m

theorem ratio_step (m : ℕ) (hm : 4 ≤ m) : ratio (m + 1) ≤ ratio m := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 ≤ (m : ℝ) - 4 := by linarith
  have poly : ((m : ℝ)+1)^3 ≤ 2*(m : ℝ)^3 := by
    nlinarith [pow_nonneg h1 3, sq_nonneg ((m : ℝ)-4)]
  unfold ratio
  push_cast
  rw [pow_succ (2 : ℝ) m]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have := mul_le_mul_of_nonneg_right poly (by positivity : 0 ≤ (2 : ℝ)^m)
  linarith

theorem ratio_le (n m : ℕ) (hn : 4 ≤ n) (hnm : n ≤ m) : ratio m ≤ ratio n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (ratio_step m (hn.trans hm)).trans ih

private theorem ratio_bounded (m : ℕ) : ratio m ≤ 4 := by
  by_cases h : 4 ≤ m
  · calc ratio m ≤ ratio 4 := ratio_le 4 m (by decide) h
         _ = 4 := by norm_num [ratio]
  · interval_cases m <;> norm_num [ratio]

/-- Every integer shell from K+1 onward is included in the supremum. -/
def tailFactor (K : ℕ) : ℝ := sSup (ratio '' Set.Ici (K+1))

private theorem ratio_le_tailFactor {K m : ℕ} (hm : K < m) : ratio m ≤ tailFactor K :=
  le_csSup ⟨4, by rintro _ ⟨j, _, rfl⟩; exact ratio_bounded j⟩
    ⟨m, Nat.succ_le_of_lt hm, rfl⟩

theorem decreasing_tail (K : ℕ) (hK : 4 ≤ K+1) : tailFactor K = ratio (K+1) := by
  apply le_antisymm _ (ratio_le_tailFactor (Nat.lt_succ_self K))
  unfold tailFactor
  refine csSup_le ?_ ?_
  · exact ⟨ratio (K+1), K+1, by simp, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ratio_le _ _ hK hm

/-- A finite reference on the lattice, with the same normalized extraction as the periodic
integral of its synthesized polynomial. Repeated rows are accumulated by the core lookup. -/
def coefficients (U : Poly) (k : Lattice) : CVec :=
  WithLp.toLp 2 (fun j => Interpretation.embed (Interpretation.component j (coeff U (wave k))))

theorem coefficients_are_fourier (U : Poly) (k : Lattice) (j : Fin 3) :
    coefficients U k j =
    Interpretation.fourierCoeff (fun x y z => Interpretation.synth U j x y z) (wave k) :=
  (Interpretation.fourierCoeff_synth U j (wave k)).symm

theorem coefficients_zero (U : Poly) (k : Lattice) (h : coeff U (wave k) = Vec.zero) :
    coefficients U k = 0 := by
  ext j
  fin_cases j <;> simp [coefficients, h, Interpretation.component, Interpretation.embed,
    Vec.zero, Gaussian.zero] <;> rfl

private theorem weighted_nonneg (v : Lattice → CVec) (k : Lattice) : 0 ≤ weighted v k := by
  unfold weighted
  positivity

/-- The exponential entry of the record itself supplies every finite Sobolev
order demanded at receipt. Both sums count individual signed wavevectors. -/
theorem all_orders (v : Lattice → CVec) (h : Summable (weighted v)) (s : ℕ) :
    Summable (fun k => profile s v k ^ 2) := by
  obtain ⟨C,bound⟩ := (tendsto_pow_const_div_const_pow_of_one_lt s (by norm_num : (1:ℝ) < 2)).bddAbove_range
  have nn (k : Lattice) : 0 ≤ profile s v k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have weightedBound (k : Lattice) : profile s v k ≤ C * weighted v k := by
    have ratio := bound (Set.mem_range_self (l1Length k))
    have one := (div_le_iff₀ (by positivity : 0 < (2:ℝ) ^ l1Length k)).mp ratio
    have len := (pow_le_pow_left₀ (norm_nonneg _) (euclidean_le_l1 k) s).trans one
    simpa only [profile,length,weighted,mul_assoc] using mul_le_mul_of_nonneg_right len (norm_nonneg (v k))
  have sum := Summable.of_nonneg_of_le nn weightedBound (h.mul_left C)
  apply summable_of_sum_le (c := (∑' k, profile s v k)^2) (fun k => sq_nonneg _)
  intro S
  exact (sum_sq_le_sq_sum_of_nonneg (fun k (_ : k ∈ S) => nn k)).trans
    (pow_le_pow_left₀ (sum_nonneg fun k _ => nn k) (sum.sum_le_tsum S (fun k _ => nn k)) 2)

private theorem tail_nonneg (K : ℕ) : 0 ≤ tailFactor K := by
  have hn : 0 ≤ ratio (K+1) := by unfold ratio; positivity
  exact hn.trans (ratio_le_tailFactor (Nat.lt_succ_self K))

theorem square_summable (v U : Lattice → CVec) (K : ℕ)
    (supportU : ∀ k, K < l1Length k → U k = 0)
    (hsum : Summable (weighted v)) : Summable (fun k => ‖v k - U k‖ ^ 2) := by
  have hu : Summable (fun k => ‖U k‖) := by
    apply summable_of_ne_finset_zero (s := cube K)
    intro k hk
    have cmp : Sobolev.radius k ≤ l1Length k := by
      simp only [Sobolev.radius, l1Length, wave, ThreeShear.length₁, max_le_iff]
      omega
    have bound := mt (mem_cube k K).mpr hk
    simp [supportU k (by omega)]
  have he : Summable (fun k => ‖v k - U k‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hsum.add hu)
    intro k
    apply (norm_sub_le _ _).trans
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg (v k))
      (one_le_pow₀ (show 1 ≤ (2 : ℝ) by norm_num) : 1 ≤ (2:ℝ)^l1Length k)) le_rfl
  apply summable_of_sum_le (c := (∑' k, ‖v k - U k‖)^2) (fun k => sq_nonneg _)
  intro S
  exact (sum_sq_le_sq_sum_of_nonneg (fun k (_ : k ∈ S) => norm_nonneg (v k - U k))).trans
    (pow_le_pow_left₀ (sum_nonneg fun k _ => norm_nonneg _) (he.sum_le_tsum S (fun k _ => norm_nonneg _)) 2)

/-- Split at a declared support cutoff. The global weighted ℓ¹ sum counts each signed
wavevector once. The high-frequency ℓ² norm is bounded by that ℓ¹ sum on the same indices. -/
theorem convert_norm (v U : Lattice → CVec) (K : ℕ) (M : ℝ)
    (supportU : ∀ k, K < l1Length k → U k = 0)
    (hsum : Summable (weighted v)) (hM : (∑' k, weighted v k) ≤ M) :
    Summable (fun k => profile 3 (fun j => v j - U j) k ^ 2) ∧
    totalSize (profile 3 (fun j => v j - U j)) ≤
      (K : ℝ)^3 * totalSize (fun k => ‖v k - U k‖) + M * tailFactor K := by
  let a (k : Lattice) := profile 3 (fun j => v j - U j) k
  let b (k : Lattice) := ‖v k - U k‖
  let L := totalSize b
  let C := tailFactor K
  have hsq := square_summable v U K supportU hsum
  have c0 : 0 ≤ C := tail_nonneg K
  have m0 := (tsum_nonneg (weighted_nonneg v)).trans hM
  have l0 : 0 ≤ L := Real.sqrt_nonneg _
  have a0 (k) : 0 ≤ a k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have low (k : Lattice) (hk : l1Length k ≤ K) : a k ≤ (K:ℝ)^3 * b k := by
    have bound := (euclidean_le_l1 k).trans (Nat.cast_le.mpr hk)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) bound 3) (norm_nonneg _)
  have high (k : Lattice) (hk : K < l1Length k) : a k ≤ C * weighted v k := by
    have ratioBound := ratio_le_tailFactor hk
    have weightBound := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^l1Length k)).mp ratioBound
    have freqBound := (pow_le_pow_left₀ (norm_nonneg _) (euclidean_le_l1 k) 3).trans weightBound
    dsimp only [a,profile]
    rw [supportU k hk, sub_zero]
    simpa only [C,length, weighted,mul_assoc] using mul_le_mul_of_nonneg_right freqBound (norm_nonneg (v k))
  have patch (S : Finset Lattice) :
      (∑ k ∈ S, a k^2) ≤ ((K:ℝ)^3 * L + M * C)^2 := by
    let lo := S.filter (fun k => l1Length k ≤ K)
    let hi := S.filter (fun k => ¬ l1Length k ≤ K)
    have loBound : (∑ k ∈ lo, a k ^ 2) ≤ ((K:ℝ)^3 * L)^2 := by
      calc _ ≤ ∑ k ∈ lo, ((K:ℝ)^3 * b k)^2 := sum_le_sum (fun k hk =>
                  pow_le_pow_left₀ (a0 k) (low k (mem_filter.mp hk).2) 2)
           _ = ((K:ℝ)^3)^2 * (∑ k ∈ lo, b k^2) := by simp_rw [mul_pow]; rw [mul_sum]
           _ ≤ ((K:ℝ)^3)^2 * (∑' k, b k^2) := by
             exact mul_le_mul_of_nonneg_left (hsq.sum_le_tsum lo (fun k _ => sq_nonneg _)) (by positivity)
           _ = _ := by rw [mul_pow, show L^2 = ∑' k, b k^2 from Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)]
    have hiSum : (∑ k ∈ hi, a k) ≤ M * C := by
      calc _ ≤ ∑ k ∈ hi, C * weighted v k := sum_le_sum (fun k hk =>
                  high k (lt_of_not_ge (mem_filter.mp hk).2))
           _ = C * (∑ k ∈ hi, weighted v k) := (mul_sum ..).symm
           _ ≤ C * M := mul_le_mul_of_nonneg_left
                ((hsum.sum_le_tsum hi (fun k _ => weighted_nonneg v k)).trans hM) c0
           _ = _ := mul_comm _ _
    have hiBound := (sum_sq_le_sq_sum_of_nonneg (fun k (_ : k ∈ hi) => a0 k)).trans
      (pow_le_pow_left₀ (sum_nonneg fun k _ => a0 k) hiSum 2)
    have split := sum_filter_add_sum_filter_not S (fun k => l1Length k ≤ K) (fun k => a k^2)
    change (∑ k ∈ lo, a k^2) + (∑ k ∈ hi, a k^2) = _ at split
    rw [← split]
    exact (add_le_add loBound hiBound).trans (by nlinarith [mul_nonneg (show 0 ≤ (K:ℝ)^3 * L by positivity) (mul_nonneg m0 c0)])
  exact ⟨summable_of_sum_le (fun k => sq_nonneg (a k)) patch,
    Real.sqrt_le_iff.mpr ⟨add_nonneg (by positivity) (mul_nonneg m0 c0),
      Real.tsum_le_of_sum_le (fun k => sq_nonneg (a k)) patch⟩⟩

/-- The reference bound is checked on the exact sparse jet polynomial. -/
theorem reference_support (k : Lattice) (h : 5 < l1Length k) :
    coefficients ProducedMode.reference k = 0 :=
  coefficients_zero _ _ (ProducedMode.reference_support (wave k) h)

/-- Every compatible Fourier array obtains the same homogeneous Sobolev enclosure.
The two input bounds are those received at the first physical endpoint. -/
theorem endpoint (v : Lattice → CVec) (hsum : Summable (weighted v))
    (weightBound : (∑' k, weighted v k) ≤ 16)
    (close : totalSize (fun k => ‖v k - coefficients ProducedMode.reference k‖) ≤
      (ProducedMode.epsilon : ℝ)) :
    Summable (fun k => profile 3 (fun j => v j - coefficients ProducedMode.reference j) k ^ 2) ∧
    totalSize (profile 3 (fun k => v k - coefficients ProducedMode.reference k)) ≤
      108443 / 1610612736 := by
  obtain ⟨summable,estimate⟩ := convert_norm v (coefficients ProducedMode.reference) 32 16
    (fun k hk => reference_support k (by omega)) hsum weightBound
  refine ⟨summable, estimate.trans ?_⟩
  calc _ ≤ (32:ℝ)^3 * (ProducedMode.epsilon : ℝ) + 16 * tailFactor 32 := by
          norm_num only [Nat.cast_ofNat]
          exact add_le_add (mul_le_mul_of_nonneg_left close (by norm_num : 0 ≤ (32768 : ℝ))) le_rfl
       _ = _ := by
          rw [decreasing_tail _ (by decide)]
          norm_num [ratio, ProducedMode.epsilon, ProducedMode.tau]

/-- One vector coefficient, including its phase and polarization, uses the opening
L² budget in full. This also bounds every real component of its error. -/
theorem endpoint_coefficient (v : Lattice → CVec) (hsum : Summable (weighted v))
    (close : totalSize (fun k => ‖v k - coefficients ProducedMode.reference k‖) ≤
      (ProducedMode.epsilon : ℝ)) (k : Lattice) :
    ‖v k - coefficients ProducedMode.reference k‖ ≤ (ProducedMode.epsilon : ℝ) := by
  let e (j : Lattice) := v j - coefficients ProducedMode.reference j
  have hsq := square_summable v _ 5 reference_support hsum
  calc ‖e k‖ = Real.sqrt (‖e k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
       _ ≤ totalSize (fun j => ‖e j‖) := by
           apply Real.sqrt_le_sqrt
           simpa only [sum_singleton] using hsq.sum_le_tsum {k} (fun j _ => sq_nonneg _)
       _ ≤ _ := close

private theorem gaussian_norm_sq (c : Gaussian) :
    ‖Interpretation.embed c‖ ^ 2 = (c.absSq : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Interpretation.embed, Gaussian.absSq, sq]

theorem coefficient_norm_sq (U : Poly) (k : Lattice) :
    ‖coefficients U k‖ ^ 2 = ((coeff U (wave k)).absSq : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq, coefficients, Fin.sum_univ_three,
    Interpretation.component, gaussian_norm_sq, Vec.absSq]

theorem frequency_sq (k : Lattice) : length k^2 = ((wave k).sq : ℝ) := by
  simp [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three, wave, Wave.sq]

private theorem list_sum (S : List Wave) (nd : S.Nodup) (f : Wave → ℚ) :
    (∑ k ∈ S.toFinset, (f k : ℝ)) = ((S.map f).sum : ℚ) := by
  induction S with
  | nil => simp
  | cons k t ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp nd
    simp [hk, ih ht]

/-- The computed rational square of a sparse polynomial agrees with the full homogeneous
Fourier square, at every natural Sobolev order (including ordinary L² at order zero). -/
theorem finite_norm_sq (s : ℕ) (U : Poly) :
    totalSize (profile s (coefficients U)) ^ 2 = (Collision.hsq s U : ℝ) := by
  let equiv : Lattice ≃ Wave := ⟨wave, fun k => (k.x, k.y, k.z), fun _ => rfl, fun _ => rfl⟩
  let f (k : Wave) := k.sq^s * (coeff U k).absSq
  have point (k : Lattice) : profile s (coefficients U) k^2 = (f (wave k) : ℝ) := by
    rw [profile, mul_pow, coefficient_norm_sq, ← pow_mul, Nat.mul_comm s 2, pow_mul, frequency_sq]
    simp [f]
  have off (k : Wave) (hk : k ∉ (keys U).toFinset) : (f k : ℝ) = 0 := by
    have hc : coeff U k = Vec.zero := by
      apply coeff_outside
      intro h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      apply hk
      simp only [List.mem_toFinset, keys, List.mem_reverse, List.mem_dedup, List.mem_flatMap]
      exact ⟨m, hm, .head _⟩
    simp [f,hc,Vec.absSq,Vec.zero,Gaussian.absSq,Gaussian.zero]
  unfold totalSize
  rw [Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  calc _ = ∑' k : Lattice, (f (wave k) : ℝ) := tsum_congr point
       _ = ∑' k : Wave, (f k : ℝ) := equiv.tsum_eq (fun k => (f k : ℝ))
       _ = ∑ k ∈ (keys U).toFinset, (f k : ℝ) := (hasSum_sum_of_ne_finset_zero off).tsum_eq
       _ = _ := list_sum _ (List.nodup_reverse.mpr (List.nodup_dedup _)) f

theorem coefficients_sub (U V : Poly) (k : Lattice) :
    coefficients (Sparse.merge U (Sparse.scale (-1) V)) k = coefficients U k - coefficients V k := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [coefficients, Sparse.at_merge, Sparse.at_scale, Interpretation.component,
      Interpretation.embed, Vec.plus, Vec.scale, Gaussian.plus, Gaussian.scale] <;> ring

theorem flip_h3 :
    totalSize (profile 3 (fun k => coefficients (ProducedMode.flip ProducedMode.reference) k -
      coefficients ProducedMode.reference k)) = 9 * (ProducedMode.tau : ℝ)^2 := by
  let U := ProducedMode.reference
  let W := ProducedMode.flip U
  let d := Sparse.merge W (Sparse.scale (-1) U)
  have h := finite_norm_sq 3 d
  rw [ProducedMode.flip_distance.1] at h
  have sub : coefficients d = fun k => coefficients W k - coefficients U k :=
    funext (coefficients_sub W U)
  rw [sub] at h
  push_cast at h
  have pos := Real.sqrt_nonneg (∑' k, profile 3 (fun j => coefficients W j - coefficients U j) k ^ 2)
  change 0 ≤ totalSize (profile 3 (fun j => coefficients W j - coefficients U j)) at pos
  have rhs : 0 ≤ 9 * (ProducedMode.tau : ℝ)^2 := by positivity
  exact (sq_eq_sq₀ pos rhs).mp (by nlinarith [h])

def packed (v : Vec) : CVec :=
  WithLp.toLp 2 (fun j => Interpretation.embed (Interpretation.component j v))

theorem packed_add (v w : Vec) : packed (v.plus w) = packed v + packed w := by
  ext j
  fin_cases j <;> apply Complex.ext <;>
    simp [packed, Interpretation.component, Interpretation.embed, Vec.plus, Gaussian.plus]

theorem packed_mass (v : Vec) : ‖packed v‖ ≤ (ThreeShear.mass v : ℝ) := by
  have c (j : Fin 3) := Complex.norm_le_abs_re_add_abs_im ((packed v) j)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => c j)
  have sqs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun j => ‖packed v j‖) (fun j _ => norm_nonneg _)
  calc ‖packed v‖ ≤ ∑ j, ‖packed v j‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun j _ => norm_nonneg _), sqs⟩
       _ ≤ ∑ j, (|((packed v) j).re|+|((packed v) j).im|) := s
       _ = _ := by
          simp [packed, Interpretation.component, Interpretation.embed, Fin.sum_univ_three, ThreeShear.mass]
          ring

def seat (k : Wave) : Lattice := (k.x,k.y,k.z)

private theorem wave_eq_iff (p : Wave) (k : Lattice) : p = wave k ↔ k = seat p := by
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    rfl

theorem coefficients_cons (m : Mode) (U : Poly) (k : Lattice) :
    coefficients (m :: U) k =
      if k = seat m.k then packed m.v + coefficients U k else coefficients U k := by
  change packed (coeff (m :: U) (wave k)) = _
  rw [Sparse.at_cons]
  by_cases h : m.k = wave k
  · rw [if_pos h, if_pos ((wave_eq_iff _ _).mp h)]
    exact packed_add _ _
  · rw [if_neg h, if_neg (mt (wave_eq_iff _ _).mpr h)]
    rfl

private theorem majorant_patch (s : ℕ) (U : Poly) (S : Finset Lattice) :
    (∑ k ∈ S, profile s (coefficients U) k) ≤ (ProducedMode.majorant s U : ℝ) := by
  induction U with
  | nil =>
    have z (k) : coefficients [] k = 0 := coefficients_zero _ _ rfl
    simp [profile,z,ProducedMode.majorant,ThreeShear.bound]
  | cons m U ih =>
    let A := ((ThreeShear.length₁ m.k : ℝ)^s) * (ThreeShear.mass m.v : ℝ)
    have a0 : 0 ≤ A := mul_nonneg (by positivity) ((norm_nonneg _).trans (packed_mass m.v))
    have one (k) : profile s (coefficients (m :: U)) k ≤
        profile s (coefficients U) k + (if k = seat m.k then A else 0) := by
      unfold profile
      rw [coefficients_cons]
      split
      · rename_i h
        have l0 := pow_nonneg (norm_nonneg (vector k)) s
        have f := pow_le_pow_left₀ (norm_nonneg (vector k)) (euclidean_le_l1 k) s
        have bound := mul_le_mul f (packed_mass m.v) (norm_nonneg _) (by positivity)
        change length k ^ s * ‖packed m.v‖ ≤ (l1Length k : ℝ)^s * (ThreeShear.mass m.v : ℝ) at bound
        have term := mul_le_mul_of_nonneg_left (norm_add_le (packed m.v) (coefficients U k)) l0
        rw [mul_add] at term
        have eq : l1Length k = ThreeShear.length₁ m.k := h ▸ rfl
        simpa only [A,eq,add_comm, length] using term.trans
          (add_le_add bound (le_refl (length k^s * ‖coefficients U k‖)))
      · simp
    have single : (∑ k ∈ S, if k = seat m.k then A else 0) ≤ A := by
      simp only [sum_ite_eq']
      split <;> first | exact le_rfl | exact a0
    calc _ ≤ ∑ k ∈ S, (profile s (coefficients U) k + if k = seat m.k then A else 0) :=
            sum_le_sum (fun k _ => one k)
         _ ≤ (ProducedMode.majorant s U : ℝ) + A := by
            rw [sum_add_distrib]
            exact add_le_add ih single
         _ = _ := by simp [A, ProducedMode.majorant, ThreeShear.bound, add_comm]

/-- The certified row sum bounds the full absolute Fourier sum with Euclidean mode and
vector norms. Merged and repeated coefficients are both permitted. -/
theorem fourier_majorant (s : ℕ) (U : Poly) :
    Summable (profile s (coefficients U)) ∧
    (∑' k, profile s (coefficients U) k) ≤ (ProducedMode.majorant s U : ℝ) := by
  have pos k : 0 ≤ profile s (coefficients U) k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  exact ⟨summable_of_sum_le pos (majorant_patch s U), Real.tsum_le_of_sum_le pos (majorant_patch s U)⟩

private theorem square_patch (s : ℕ) (U : Poly) (S : Finset Lattice) :
    (∑ k ∈ S, profile s (coefficients U) k ^ 2) ≤ (ProducedMode.majorant s U : ℝ)^2 := by
  have pos k : 0 ≤ profile s (coefficients U) k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  exact (sum_sq_le_sq_sum_of_nonneg (fun k (_ : k ∈ S) => pos k)).trans
    (pow_le_pow_left₀ (sum_nonneg (fun k _ => pos k)) (majorant_patch s U S) 2)

theorem finite_square_summable (s : ℕ) (U : Poly) :
    Summable (fun k => profile s (coefficients U) k ^ 2) :=
  summable_of_sum_le (fun k => sq_nonneg (profile s (coefficients U) k)) (square_patch s U)

theorem reference_summable : Summable (fun k => ‖coefficients ProducedMode.reference k‖ ^ 2) := by
  simpa [profile] using finite_square_summable 0 ProducedMode.reference

theorem finite_majorant (s : ℕ) (U : Poly) :
    totalSize (profile s (coefficients U)) ≤ (ProducedMode.majorant s U : ℝ) := by
  have pos k : 0 ≤ profile s (coefficients U) k := mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have bound := fourier_majorant s U
  exact Real.sqrt_le_iff.mpr ⟨(tsum_nonneg pos).trans bound.2,
    Real.tsum_le_of_sum_le (fun k => sq_nonneg _) (square_patch s U)⟩

/-- The two center partners used for the marked interaction and their two possible
background partners. These inequalities bound full complex vectors. -/
theorem reference_background :
    let V := coefficients ProducedMode.reference
    ‖V (1,1,2)‖ ≤ (ProducedMode.tau : ℝ)^2 ∧
    ‖V (-1,-1,-2)‖ ≤ (ProducedMode.tau : ℝ)^2 ∧
    ‖V (0,1,0)‖ ≤ 1/2 ∧ V (2,3,4) = 0 := by
  dsimp only
  have h := ProducedMode.background_coefficients
  have rr := (List.all_eq_true.mp ProducedMode.flip_legal) ProducedMode.reference (.head _)
  simp only [Bool.and_eq_true_iff] at rr
  have neg := (Toromi.real_iff _).mp rr.1.1 ProducedMode.produced
  have conjugate (z : Vec) : z.conj.absSq = z.absSq := by
    simp [Vec.conj, Vec.absSq, Gaussian.conj, Gaussian.absSq]
  have negb : (coeff ProducedMode.reference ProducedMode.produced.neg).absSq ≤ ProducedMode.tau^4 := by
    rw [neg,conjugate]
    exact h.2.2
  have atPair (k : Lattice) (hk : (coeff ProducedMode.reference (wave k)).absSq ≤ ProducedMode.tau^4) :
      ‖coefficients ProducedMode.reference k‖ ≤ (ProducedMode.tau : ℝ)^2 := by
    have cast : ((coeff ProducedMode.reference (wave k)).absSq : ℝ) ≤ (ProducedMode.tau : ℝ)^4 := by
      exact_mod_cast hk
    rw [← coefficient_norm_sq] at cast
    exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (by nlinarith)
  refine ⟨atPair _ h.2.2, atPair _ negb, ?_, coefficients_zero _ _ h.2.1⟩
  have axis : ((coeff ProducedMode.reference (wave (0,1,0))).absSq : ℝ) ≤ 1/4 := by
    calc _ ≤ ((1/4 : ℚ) : ℝ) := Rat.cast_le.mpr h.1
         _ = _ := by norm_num
  rw [← coefficient_norm_sq] at axis
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/2)).mp (by linarith)

theorem reference_l2 :
    totalSize (fun k => ‖coefficients ProducedMode.reference k‖) ≤ 123/100 := by
  have num := ProducedMode.reference_estimators.1
  have hs := finite_norm_sq 0 ProducedMode.reference
  rw [show profile 0 (coefficients ProducedMode.reference) = (fun k => ‖coefficients ProducedMode.reference k‖)
    by funext k; simp [profile]] at hs
  have hcast : (Collision.hsq 0 ProducedMode.reference : ℝ) ≤ (3/2 : ℚ) := Rat.cast_le.mpr num
  have pos : 0 ≤ totalSize (fun k => ‖coefficients ProducedMode.reference k‖) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ pos (by norm_num : 0 ≤ (123 : ℝ)/100)).mp
  rw [hs]
  exact hcast.trans (by norm_num)

/-- Constants for the unchanged center and its complete defect on the next interval.
The first row-sum bound controls the absolute Fourier series for its spatial derivative. -/
theorem reference_estimates :
    let V := coefficients ProducedMode.reference
    let R := coefficients (ProducedMode.constantResidual ProducedMode.reference)
    (∑' k, length k * ‖V k‖) ≤ 5 ∧
    (∑' k, ‖R k‖) ≤ 10 ∧
    totalSize (profile 3 V) ≤ 11 ∧ totalSize (profile 4 V) ≤ 19 ∧
    totalSize (profile 3 R) ≤ 124 := by
  let U := ProducedMode.reference
  let r := ProducedMode.constantResidual U
  obtain ⟨_,hg,hr,h3,h4,he⟩ := ProducedMode.reference_estimators
  have first : ProducedMode.majorant 1 U ≤ 5 := by
    simpa [ProducedMode.majorant,ThreeShear.gradSum,U] using hg
  have zero : ProducedMode.majorant 0 r ≤ 10 := by
    simpa [ProducedMode.majorant,ThreeShear.residualSum,r,U] using hr
  have f1 := (fourier_majorant 1 U).2.trans (Rat.cast_le.mpr first)
  have f0 := (fourier_majorant 0 r).2.trans (Rat.cast_le.mpr zero)
  refine ⟨by simpa [profile] using f1, by simpa [profile] using f0, ?_, ?_, ?_⟩
  · exact (finite_majorant 3 U).trans (by exact_mod_cast h3)
  · exact (finite_majorant 4 U).trans (by exact_mod_cast h4)
  · exact (finite_majorant 3 r).trans (by exact_mod_cast he)

theorem residual_l2 :
    totalSize (fun k => ‖coefficients (ProducedMode.constantResidual ProducedMode.reference) k‖) ≤ 10 := by
  let r := ProducedMode.constantResidual ProducedMode.reference
  have h : ProducedMode.majorant 0 r ≤ 10 := by
    simpa [r,ProducedMode.majorant,ThreeShear.residualSum] using ProducedMode.reference_estimators.2.2.1
  have bound := (finite_majorant 0 r).trans (Rat.cast_le.mpr h)
  rw [show profile 0 (coefficients r) = (fun k => ‖coefficients r k‖) by funext k; simp [profile]] at bound
  exact_mod_cast bound

theorem signed_endpoint (v : Lattice → CVec) (hsum : Summable (weighted v))
    (close : totalSize (fun k => ‖v k - coefficients ProducedMode.reference k‖) ≤
      (ProducedMode.epsilon : ℝ)) :
    (ProducedMode.tau : ℝ)^2/8 - ProducedMode.epsilon ≤ (v (1,1,2) 2).re ∧
    (v (1,1,2) 2).re ≤ (ProducedMode.tau : ℝ)^2/8 + ProducedMode.epsilon := by
  let k : Lattice := (1,1,2)
  let c := coefficients ProducedMode.reference k
  have h := (Complex.abs_re_le_norm ((v k - c) 2)).trans
    ((PiLp.norm_apply_le (v k - c) 2).trans (endpoint_coefficient v hsum close k))
  have atCenter : (c 2).re = (ProducedMode.tau : ℝ)^2/8 := by
    change (coeff ProducedMode.reference ProducedMode.produced).z.re =
      (ProducedMode.tau : ℝ)^2/8
    rw [ProducedMode.flip_readings.1]
    simp [ThreeShear.realVec]
  change |(v k 2).re - (c 2).re| ≤ (ProducedMode.epsilon : ℝ) at h
  rw [atCenter] at h
  obtain ⟨lo,hi⟩ := abs_le.mp h
  change _ ≤ (v k 2).re ∧ (v k 2).re ≤ _
  constructor <;> linarith

private def phase (p : Wave) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (vector (seat p))))

private theorem phase_angle (p : Wave) (x : EuclideanSpace ℝ (Fin 3)) :
    phase p x = (Interpretation.angle p (x 0) (x 1) (x 2) : ℂ) * Complex.I := by
  have ip : inner ℝ (vector (seat p)) x = Interpretation.angle p (x 0) (x 1) (x 2) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, vector, seat, Fin.sum_univ_three, Interpretation.angle]
    ring
  change Complex.I * ((inner ℝ (vector (seat p)) x : ℝ) : ℂ) = _
  rw [ip, mul_comm]

/-- The periodic polynomial evaluated on its universal cover. -/
def physical : Poly → EuclideanSpace ℝ (Fin 3) → CVec
  | [], _ => 0
  | m :: U, x => Complex.exp (phase m.k x) • packed m.v + physical U x

theorem physical_component (U : Poly) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    physical U x j = Interpretation.synth U j (x 0) (x 1) (x 2) := by
  induction U with
  | nil => simp [physical,Interpretation.synth]
  | cons m U ih =>
    simp [physical,phase_angle,packed,ih,Interpretation.embed,Interpretation.synth,mul_comm]

private theorem derivative_row (m : Mode) (x : EuclideanSpace ℝ (Fin 3)) :
    let row := fun y => Complex.exp (phase m.k y) • packed m.v
    DifferentiableAt ℝ row x ∧ ‖fderiv ℝ row x‖ ≤ (ThreeShear.length₁ m.k : ℝ) * (ThreeShear.mass m.v : ℝ) := by
  have der := ((phase m.k).hasFDerivAt (x := x)).cexp.smul_const (packed m.v)
  refine ⟨der.differentiableAt, ?_⟩
  rw [der.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _)
    ((norm_nonneg _).trans (packed_mass m.v)))
  intro d
  have pd : ‖phase m.k d‖ ≤ (ThreeShear.length₁ m.k : ℝ) * ‖d‖ := by
    change ‖Complex.I * (inner ℝ (vector (seat m.k)) d : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (euclidean_le_l1 (seat m.k)) (norm_nonneg _))
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, smul_apply,
    norm_smul, phase_angle m.k x, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (mul_le_mul pd (packed_mass m.v) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- A bound on the actual Fréchet derivative in the Euclidean operator norm. -/
theorem spatial_gradient (U : Poly) (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (physical U) x ∧ ‖fderiv ℝ (physical U) x‖ ≤ (ThreeShear.gradSum U : ℝ) := by
  induction U with
  | nil => simp [physical, ThreeShear.gradSum, ThreeShear.bound]
  | cons m U ih =>
    obtain ⟨dr,est⟩ := derivative_row m x
    refine ⟨dr.add ih.1, ?_⟩
    change ‖fderiv ℝ ((fun y => Complex.exp (phase m.k y) • packed m.v) + physical U) x‖ ≤ _
    rw [fderiv_add dr ih.1]
    apply (norm_add_le _ _).trans
    simpa [ThreeShear.gradSum,ThreeShear.bound] using add_le_add est ih.2

theorem reference_gradient (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (physical ProducedMode.reference) x ∧
    ‖fderiv ℝ (physical ProducedMode.reference) x‖ ≤ 5 := by
  obtain ⟨der,est⟩ := spatial_gradient ProducedMode.reference x
  exact ⟨der, est.trans (by exact_mod_cast ProducedMode.reference_estimators.2.1)⟩

end
end Toromi.EndpointConversion
