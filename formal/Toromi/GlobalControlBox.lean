import Toromi.Sobolev

namespace Toromi.GlobalControl
open Finset Sobolev

/-- In the parameter k the physical frequency is (k₁,k₂,2k₃). -/
def evenKey (k : Lattice) : Lattice := (k.1, k.2.1, 2*k.2.2)
def normSq (k : Lattice) : ℕ := k.1.natAbs^2 + k.2.1.natAbs^2 + 4*k.2.2.natAbs^2
def denominator : ℕ := 10^10
def rounded (q : ℕ) := if q = 0 then 0 else (denominator-1)/(q^2)+1

noncomputable def axis (n : ℕ) := Finset.Icc (-(n : ℤ)) n
noncomputable def box (n : ℕ) : Finset Lattice := axis n ×ˢ (axis n ×ˢ axis (n/2))

/-- Recursive evaluation of a symmetric signed axis. Doubling the positive
entries after evaluation shares their arithmetic proof in the kernel. -/
private def axisEval (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => axisEval f n + 2*f (n+1)

private theorem eval_eq (n : ℕ) (f : ℕ → ℕ) : (∑ x ∈ axis n, f x.natAbs) = axisEval f n := by
  induction n with
  | zero => simp [axis,axisEval]
  | succ n ih =>
    have plus : ((n+1:ℕ):ℤ) ∉ axis n := by simp [axis]
    have minus : -((n+1:ℕ):ℤ) ∉ axis n := by simp [axis]
    have ne : ((n+1:ℕ):ℤ) ≠ -((n+1:ℕ):ℤ) := by omega
    have step : axis (n+1) = insert (((n+1:ℕ):ℤ)) (insert (-((n+1:ℕ):ℤ)) (axis n)) := by
      ext i
      simp only [axis,mem_Icc,mem_insert]
      omega
    rw [step,sum_insert (fun h => (mem_insert.mp h).elim ne plus),sum_insert minus,ih]
    simp only [Int.natAbs_neg,Int.natAbs_natCast,axisEval]
    omega

private def zRow (x y : ℕ) := axisEval (fun z => rounded (x^2+y^2+4*z^2)) 24
private def plane (x : ℕ) := axisEval (zRow x) 48

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- Sum all 461040 nonzero signed keys with upward integer rounding. -/
theorem box48 : (∑ x ∈ axis 48, ∑ y ∈ axis 48, ∑ z ∈ axis 24,
    rounded (normSq (x,y,z))) = 85034866276 := by
  change (∑ x ∈ axis 48, ∑ y ∈ axis 48, ∑ z ∈ axis 24,
    rounded (x.natAbs^2+y.natAbs^2+4*z.natAbs^2)) = _
  calc
    _ = ∑ x ∈ axis 48, ∑ y ∈ axis 48, zRow x.natAbs y.natAbs := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      exact eval_eq 24 (fun z => rounded (x.natAbs^2+y.natAbs^2+4*z^2))
    _ = ∑ x ∈ axis 48, plane x.natAbs := by
      apply sum_congr rfl
      intro x hx
      exact eval_eq 48 (zRow x.natAbs)
    _ = axisEval plane 48 := eval_eq 48 plane
    _ = _ := by decide +kernel

end Toromi.GlobalControl
