import Toromi.SameSolution
import Toromi.OpeningPolynomial

namespace Toromi.OpeningError
open Sobolev PeriodicStability PeriodicL2 SuccessorProcedure SuccessorBudget OpeningPolynomial Set Filter
open scoped Topology
noncomputable section

/-- The moving reference is the second jet of the opening datum, evaluated in physical
real time. Its residual is the degree-four polynomial over the full Fourier lattice. -/
def strongPair {u : ℝ → Coeffs} {U : ℝ → Hilbert} {t : ℝ} (s : SuccessorStrong.ExactAt u U t) :
    StrongPairAt U (reference 3) t 1 where
  ref := OpeningPolynomial.ref t
  err := u t-OpeningPolynomial.ref t
  ref_admissible := reference_admissible t
  err_admissible := SuccessorStrong.admissible_sub s.legal (reference_admissible t)
  ref5 := reference_regular 5 t
  err5 := SuccessorStrong.regular_sub s.spatial (reference_regular 5 t)
  exact_mode k := by rw [add_sub_cancel]; exact s.mode k
  reference_mode := reference_mode 3 t
  du := s.du
  dv := velocity 3 t
  residual := residual 3 t
  du_right := s.right
  dv_right := (reference_derivative 3 t).hasDerivWithinAt
  exact_equation k := by rw [add_sub_cancel]; exact s.equation k
  reference_equation := residue_equation t

/-- A cubic barrier with a positive time offset handles zero error, preserves the
full cubic constant, and only requires right slopes of the squared norm. -/
theorem cubic_prefix {E : ℝ → ℝ} {T : ℝ} (window : T ≤ tau) (t0 : 0 ≤ T) (cont : ContinuousOn E (Icc 0 T)) (initial : E 0 = 0)
    (energy : ∀ x ∈ Ico 0 T, ∃ D, HasDerivWithinAt E D (Ioi x) x ∧
      D ≤ 2*107*E x+2*(632*x^2)*Real.sqrt (E x)) :
    E T ≤ ((1264/3:ℝ)*T^3)^2 := by
  let c := (1264/3:ℝ)
  have c0 : 0 < c := by norm_num [c]
  have τ0 : 0 < tau := by norm_num [tau]
  choose d hd balance using energy
  let deriv (x : ℝ) := if h : x ∈ Ico 0 T then d x h else 0
  have barrier (δ : ℝ) (positive : 0 < δ) (small : δ ≤ tau) :
      E T ≤ (c*(T+δ)^3)^2 := by
    refine image_le_of_liminf_slope_right_lt_deriv_boundary (f' := deriv)
      (B := fun s => (c*(s+δ)^3)^2) (B' := fun s => 2*(c*(s+δ)^3)*(3*c*(s+δ)^2)) cont ?_ ?_ ?_ ?_ ⟨t0,le_rfl⟩
    · intro x hx z hz
      have lim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).mp (hd x hx)
      exact (lim.eventually_lt_const (by simpa only [deriv,dif_pos hx] using hz)).frequently
    · rw [initial]
      exact sq_nonneg _
    · intro x
      have h := (((((hasDerivAt_id x).add_const δ).fun_pow 3).const_mul c).fun_pow 2)
      simpa only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using h
    · intro x hx equal
      have u : 0 < x+δ := add_pos_of_nonneg_of_pos hx.1 positive
      have pos : 0 < c*(x+δ)^3 := by positivity
      have m : 107*c*(x+δ) + 632 < 3*c := by
        have tx := hx.2.le.trans window
        norm_num [c,tau] at small tx ⊢
        linarith
      have le : x^2 ≤ (x+δ)^2 := pow_le_pow_left₀ hx.1 (by linarith) 2
      have rate : 107*(c*(x+δ)^3)+632*x^2 < 3*c*(x+δ)^2 := by
        nlinarith only [mul_pos (sub_pos.mpr m) (sq_pos_of_pos u),le]
      have est := balance x hx
      rw [equal,Real.sqrt_sq pos.le] at est
      simp only [deriv,dif_pos hx]
      nlinarith only [est,mul_pos (sub_pos.mpr rate) pos]
  have continuity : Continuous (fun d : ℝ => (c*(T+d)^3)^2) := by fun_prop
  have lim := (continuity.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  change Tendsto _ (𝓝[>] (0:ℝ)) _ at lim
  simp only [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds τ0)] with d hd small
  exact barrier d hd small.le

/-- The original IVP is compared with its moving reference on each existing prefix,
with no zero-mismatch assumption. The datum itself identifies the two opening values. -/
theorem prefix_l2 (M : SameSolution.MaximalIVP) {T : ℝ} (time : T ∈ Icc 0 tau)
    (aliveT : before (M.limit SameSolution.original) T) :
    FixedReceiver.l2 ((M.value SameSolution.original T).val-OpeningPolynomial.ref T) ≤ (1264/3:ℝ)*T^3 := by
  let u (t : ℝ) := (M.value SameSolution.original t).val
  let U (t : ℝ) := hilbert3 (M.value SameSolution.original t)
  let E (t : ℝ) := ‖unweight (U t-reference 3 t)‖^2
  have t1 : tau ≤ 1 := by norm_num [tau]
  have alive {t} (ht : t ≤ T) : before (M.limit SameSolution.original) t := fun m hm => ht.trans_lt (aliveT m hm)
  have zero : U 0 = reference 3 0 := by
    dsimp [U]; rw [M.initial,at_zero]; rfl
  have contU := M.continuous3 SameSolution.original T time.1 aliveT
  have contV : Continuous (reference 3) := continuous_iff_continuousAt.mpr
    (fun t => (reference_derivative 3 t).continuousAt)
  have cont : ContinuousOn E (Icc 0 T) :=
    ((unweight.continuous.comp_continuousOn (contU.sub contV.continuousOn)).norm).pow 2
  have est := cubic_prefix time.2 time.1 cont (by simp [E,zero]) (fun t ht => by
    let pair := strongPair (M.equation SameSolution.original t ht.1 (alive ht.2.le))
    have tOne := (ht.2.le.trans time.2).trans t1
    have grad := gradient ht.1 tOne
    obtain ⟨d,hd,hbound⟩ := strong_energy_at_bound pair grad.1 grad.2 (residue_bound ht.1 tOne)
    refine ⟨d,hd,?_⟩
    simpa [E,U,Real.sqrt_sq (norm_nonneg _)] using hbound)
  have mode (k) : (U T-reference 3 T) k = weighted 3 (u T-OpeningPolynomial.ref T) k := by
    change weighted 3 (u T) k - reference 3 T k = _
    simp [reference_mode,weighted,smul_sub]
  have same := unweight_norm (a := u T-OpeningPolynomial.ref T)
    (SuccessorStrong.admissible_sub (M.value SameSolution.original T).property.1 (reference_admissible T)).1 mode
  have rhsNonneg : 0 ≤ (1264/3:ℝ)*T^3 := by have := time.1; positivity
  exact same.symm.trans_le ((sq_le_sq₀ (norm_nonneg _) rhsNonneg).mp est)

theorem original_l2 (M : SameSolution.MaximalIVP)
    (life : before (M.limit SameSolution.original) (2*tau)) :
    JoinedInteraction.distance2 (M.value SameSolution.original tau).val ≤ epsilon := by
  have t0 : 0 ≤ tau := by norm_num [tau]
  have h := prefix_l2 M ⟨t0,le_rfl⟩ (fun m hm => (by linarith : tau ≤ 2*tau).trans_lt (life m hm))
  have center : OpeningPolynomial.ref tau = JoinedInteraction.center := at_tau
  rw [center] at h
  exact h

end
end Toromi.OpeningError
