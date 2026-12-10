import Toromi.DoubledShear

namespace Toromi.HalfPeriod
open Sobolev PeriodicStability StrongRestart SuccessorProcedure Set
noncomputable section

/-- Fourier multiplier of translation by π in z on the 2π-periodic torus. -/
def sign (k : Lattice) : ℝ := if k.2.2 % 2 = 0 then 1 else -1
def translate (a : Coeffs) (k : Lattice) : CVec := sign k • a k
def supported (a : Coeffs) := ∀ k : Lattice, k.2.2 % 2 ≠ 0 → a k = 0

private theorem even_sign (k : Lattice) : sign (-k) = sign k := by
  change (if -k.2.2 % 2 = 0 then (1:ℝ) else -1) = _
  by_cases h : k.2.2 % 2 = 0
  · simp [sign,h,show -k.2.2 % 2 = 0 by omega]
  · simp [sign,h]

private theorem mul_sign (k p : Lattice) : sign p * sign (k-p) = sign k := by
  change (if p.2.2 % 2=0 then (1:ℝ) else -1) *
    (if (k.2.2-p.2.2) % 2=0 then 1 else -1) = if k.2.2 % 2=0 then 1 else -1
  split_ifs <;> norm_num <;> omega

private theorem abs_sign (k : Lattice) : ‖sign k‖ = 1 := by unfold sign; split <;> simp

private theorem profile_eq (a : Coeffs) (j : ℕ) : profile j (translate a) = profile j a := by
  funext k
  simp only [profile,translate,norm_smul,abs_sign,one_mul]

private theorem nonlinear (a b : Coeffs) (k : Lattice) :
    bilinear (translate a) (translate b) k = sign k • bilinear a b k := by
  have term (p : Lattice) :
      advectTerm (translate a) (translate b) k p = sign k • advectTerm a b k p := by
    rw [←mul_sign k p]
    unfold advectTerm translate
    have values (q : Lattice) : sign q = 1 ∨ sign q = -1 := by unfold sign; split <;> simp
    rcases values p with hp|hp <;> rcases values (k-p) with hq|hq <;> rw [hp,hq] <;> simp
  simp_rw [bilinear,term,tsum_const_smul'']
  unfold sign
  split <;> simp [projection,neg_div,sub_eq_add_neg,add_comm]


private theorem rhs (a : Coeffs) (k : Lattice) :
    vectorField 1 (translate a) k = sign k • vectorField 1 a k := by
  simp only [vectorField,one_smul,nonlinear,smul_add,PeriodicStability.laplacian,translate]
  rw [smul_comm (-(length k ^ 2))]

private def operator : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => sign k • ContinuousLinearMap.id ℝ CVec) zero_le_one
    (fun k => (norm_smul_le ..).trans (by simpa only [abs_sign,one_mul] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := CVec))))

private theorem oper (x : Hilbert) (k : Lattice) : operator x k = sign k • x k := rfl

private theorem field_oper (x : Hilbert) : field (operator x) = translate (field x) := by
  funext k
  simp only [field,PeriodicL2.unweight_apply,oper,translate,smul_comm (sign k)]

private theorem preserves (U : ℝ → Hilbert) (t : ℝ) (h : law U t) :
    law (fun r => operator (U r)) t := by
  obtain ⟨c,c4,⟨sol⟩⟩ := h
  refine ⟨operator.continuous.continuousAt.comp c,?_,⟨?_⟩⟩
  · simpa only [field_oper,sizeAt,profile_eq] using c4
  refine {
    legal := by rw [field_oper]; exact MildState.even_weight sign even_sign sol.legal
    spatial := by simpa only [field_oper,regular,profile_eq] using sol.spatial
    du := operator sol.du
    right := operator.hasFDerivAt.comp_hasDerivWithinAt t sol.right
    mode := fun k => ?_
    equation := fun k => ?_ }
  · simp only [oper,sol.mode,field_oper,PeriodicStability.weighted,translate,smul_comm (sign k)]
  · simp only [oper,sol.equation,field_oper,rhs,PeriodicStability.weighted,smul_comm (sign k)]

theorem propagates (v : State) (init : supported v.val) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) : supported (PeriodicIVP.flow.value v t).val := by
  have fixed : operator (hilbert3 v) = hilbert3 v := by
    apply Subtype.ext
    funext k
    change sign k • (length k ^ 3 • v.val k) = length k ^ 3 • v.val k
    by_cases hp : k.2.2 % 2 = 0 <;> simp [sign,hp,init k]
  have eq := MaximalFourier.invariant MildStrongTime.uniform_local v operator preserves fixed ht live
  let out := PeriodicIVP.flow.value v t
  change operator (hilbert3 out) = hilbert3 out at eq
  have un (u : State) : field (hilbert3 u) = u.val :=
    funext (PeriodicL2.unweight_modes u.property.1.1 (fun _ => rfl))
  have f := congrArg field eq
  rw [field_oper,un] at f
  intro k hk
  have signEq := congrFun f k
  rw [translate,sign,if_neg hk,neg_one_smul] at signEq
  have two : (2:ℝ) • out.val k = 0 := by
    rw [two_smul]
    exact (congrArg (fun z => z + out.val k) signEq.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp two).resolve_left (by norm_num)

theorem original {t : ℝ} (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit SameSolution.original) t) :
    supported (DoubledShear.u t).val := by
  apply propagates SameSolution.original _ ht live
  intro k hk
  apply EndpointConversion.coefficients_zero
  apply coeff_outside
  intro mem
  have evenRows : ∀ q ∈ (ThreeShear.input 2).map Mode.k, q.z % 2 = 0 := by decide +kernel
  exact hk (evenRows _ mem)

end
end Toromi.HalfPeriod
