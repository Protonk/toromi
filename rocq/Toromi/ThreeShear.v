From Stdlib Require Import List Bool ZArith QArith Qcanon Lia Lqa.
From Toromi Require Import Fourier Algebra Energy Admissible Sparse.
Import ListNotations.
Open Scope Qc_scope.

Definition realVec x y z := V (C x 0) (C y 0) (C z 0).
Definition half := Q2Qc (1#2).
Definition input (m : Z) : poly :=
  [M (K (-1) 0 0) (realVec 0 half 0); M (K 0 (-1) 0) (realVec 0 0 half);
   M (K 0 0 (-m)) (realVec half 0 0); M (K 0 0 m) (realVec half 0 0);
   M (K 0 1 0) (realVec 0 0 half); M (K 1 0 0) (realVec 0 half 0)].
Definition target (m : Z) := K 1 1 m.
Definition first nu a := merge (laplacian nu a) (B a a).
Definition second nu a d := merge (laplacian nu d) (merge (B d a) (B a d)).
Definition cosine v := realVec (ofZ 2 * re (vx v)) (ofZ 2 * re (vy v)) (ofZ 2 * re (vz v)).
Definition polynomial a d h t := merge a (merge (scale t d) (scale (t*t) h)).
Theorem polynomial_read a d h k t :
  re (vz (coeff (polynomial a d h t) k)) =
    re (vz (coeff a k)) + t*re (vz (coeff d k)) + t*t*re (vz (coeff h k)).
Proof. unfold polynomial. rewrite !at_merge,!at_scale. cbn [vadd vscale cadd cscale vz re]. ring. Qed.
Definition residual a d h (n : nat) : poly :=
  match n with
  | O => merge d (scale (-(1%Qc)) (first 1 a))
  | S O => merge (scale (ofZ 2) h) (scale (-(1%Qc)) (second 1 a d))
  | S (S O) => scale (-(1%Qc)) (merge (laplacian 1 h) (merge (B a h) (merge (B d d) (B h a))))
  | S (S (S O)) => scale (-(1%Qc)) (merge (B d h) (B h d))
  | S (S (S (S O))) => scale (-(1%Qc)) (B h h)
  | _ => []
  end.
Definition magnitude (q : Qc) := if Qclt_le_dec q 0 then -q else q.
Definition mass v := magnitude (re (vx v)) + magnitude (im (vx v)) +
  magnitude (re (vy v)) + magnitude (im (vy v)) + magnitude (re (vz v)) + magnitude (im (vz v)).
Definition length1 k := (Z.abs (kx k) + Z.abs (ky k) + Z.abs (kz k))%Z.
Definition bound (weight : wave -> Qc) (a : poly) := total a (fun m => weight (key m) * mass (value m)).
Definition gradSum := bound (fun k => ofZ (length1 k)).
Definition residualSum := bound (fun _ => 1).
Definition weightedSum := bound (fun k => ofZ (2 ^ length1 k)).
Theorem first_coeff nu a k : coeff (first nu a) k = coeff (rhs nu a) k.
Proof. unfold first,rhs,rhsRaw,nonlinear. now rewrite at_merge,at_B,coeff_compact,coeff_add,coeff_project. Qed.

(* Q arithmetic here uses the underlying rational field with its ordinary order. *)
Open Scope Q_scope.
Theorem receiver_budget (r tau t observed : Q) :
  0 <= r -> 0 < t -> t <= tau -> 32*r*tau <= 3 ->
  t*t/8 - (2*r/3)*t*t*t <= observed -> 0 < t*t/16 /\ t*t/16 <= observed.
Proof.
  intros hr ht htau hb he.
  assert (nn : 0 <= 32*r) by lra.
  pose proof (Qmult_le_compat_r _ _ _ htau nn) as htime.
  assert (h : 32*r*t <= 3) by nra.
  assert (ts : 0 <= t*t) by nra.
  pose proof (Qmult_le_compat_r _ _ _ h ts) as hsmall.
  unfold Qdiv in he |- *. change (/8) with (1#8)%Q in he.
  change (/3) with (1#3)%Q in he. change (/16) with (1#16)%Q.
  pose proof (Qmult_lt_0_compat _ _ ht ht).
  split; nra.
Qed.
