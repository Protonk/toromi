import Toromi.LifetimeNetScale
import Toromi.LifetimeNetExecutable
import Toromi.LifetimeEvaluation

namespace Toromi.Lifetime.Mesh
open Sobolev SuccessorProcedure GlobalControl Approximation Arithmetic Finset
set_option maxHeartbeats 800000

private theorem occupied (R N M : ℕ) (hn : 0 < N) (hm : 0 < M) : (accepted R N M).Nonempty := by
  obtain ⟨⟨a,ar,_⟩,_⟩ := ballMinimum_spec (Nat.cast_nonneg R)
  obtain ⟨c,cr,_⟩ := net_cover a ar hn hm
  exact ⟨c,(mem_accepted c).mpr cr⟩

private def resolution (ε : ℚ) := ⌈6/ε⌉₊+1

private theorem resolution_cost {ε : ℚ} (he : 0 < ε) : 3/(resolution ε:ℚ) ≤ ε/2 := by
  have hn : 0 < resolution ε := Nat.succ_pos _
  have b : 6/ε ≤ (resolution ε:ℚ) := by
    exact (Nat.le_ceil _).trans (by simp [resolution])
  have pay := (div_le_iff₀ he).mp b
  apply (div_le_iff₀ (show 0 < (resolution ε:ℚ) by exact_mod_cast hn)).mpr
  linarith

private def minimumBox (R : ℕ) (centre : (P : Table) → Evaluator (observable (P.state 0)))
    (ε : ℚ) (he : 0 < ε) : Box :=
  let K := resolution ε
  let N := cubeFor R K
  let M := meshFor R K
  let S := accepted R N M
  have ne : S.Nonempty := occupied R N M (by dsimp [N,cubeFor]; omega) (by dsimp [M,meshFor]; omega)
  let read (c : Code R N M) := (centre (table c)).get (ε/2) (half_pos he)
  ⟨S.inf' ne (fun c => (read c).lo)-3/K,S.inf' ne (fun c => (read c).hi)⟩

/-- Cover the whole closed ball from inside and pay the Lipschitz loss once,
at the lower endpoint. Each centre can use a different rational reference path. -/
def minimumEvaluator (R : ℕ)
    (centre : (P : Table) → Evaluator (observable (P.state 0))) : Evaluator (ballMinimum R) := by
  refine ⟨minimumBox R centre,fun ε he => ?_⟩
  let K := resolution ε
  let N := cubeFor R K
  let M := meshFor R K
  let S := accepted R N M
  have kn : 0 < K := Nat.succ_pos _
  have hn : 0 < N := by dsimp [N,cubeFor]; omega
  have hm : 0 < M := by dsimp [M,meshFor]; omega
  have ne : S.Nonempty := occupied R N M hn hm
  let read (c : Code R N M) := (centre (table c)).get (ε/2) (half_pos he)
  let l := S.inf' ne (fun c => (read c).lo)
  let u := S.inf' ne (fun c => (read c).hi)
  have mem (c : Code R N M) := (centre (table c)).spec (ε/2) (half_pos he)
  have lower (c) (hc : c ∈ S) : (l:ℝ) ≤ observable ((table c).state 0) := by
    have b : l ≤ (read c).lo := Finset.inf'_le _ hc
    exact (show (l:ℝ) ≤ (read c).lo by exact_mod_cast b).trans (mem c).1.1
  obtain ⟨top,ht,et⟩ := Finset.exists_mem_eq_inf' ne (fun c => (read c).hi)
  have upper : observable ((table top).state 0) ≤ (u:ℝ) := by
    change _ ≤ ((S.inf' ne (fun c => (read c).hi):ℚ):ℝ)
    rw [et]; exact (mem top).1.2
  have bound := minimum_bounds hn hm lower ⟨top,ht,upper⟩
  have cost := mesh_accuracy R K kn
  change (((2*N+1)^3:ℕ):ℝ)*(3/(M:ℝ))+Real.sqrt (tailSquare N)*(2*R) ≤ 1/(K:ℝ) at cost
  obtain ⟨bot,hb,eb⟩ := Finset.exists_mem_eq_inf' ne (fun c => (read c).lo)
  have ub : u ≤ (read bot).hi := Finset.inf'_le _ hb
  have eq : l = (read bot).lo := eb
  have width : (read bot).hi-(read bot).lo ≤ ε/2 := (mem bot).2
  change (((l-3/K:ℚ):ℝ) ≤ ballMinimum R ∧ ballMinimum R ≤ (u:ℝ)) ∧ u-(l-3/K) ≤ ε
  constructor
  · push_cast
    refine ⟨?_,bound.2⟩
    have b := mul_le_mul_of_nonneg_left cost (by norm_num : (0:ℝ) ≤ 3)
    rw [show (3:ℝ)*(1/(K:ℝ)) = 3/(K:ℝ) by ring] at b
    exact (sub_le_sub_left b _).trans bound.1
  · have pay : 3/(K:ℚ) ≤ ε/2 := resolution_cost he
    linarith only [ub,eq,width,pay]

end Toromi.Lifetime.Mesh
