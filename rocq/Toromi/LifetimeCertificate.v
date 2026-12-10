From Stdlib Require Import List Bool ZArith QArith Qcanon Lqa.
From Toromi Require Import Fourier Sparse ThreeShear.
Import ListNotations.
Open Scope Qc_scope.

Definition eqb x y := if Qc_eq_dec x y then true else false.
Definition allRows u shell targetMass n :=
  Nat.eqb (length u) n && forallb (fun m => eqb (ksq (key m)) shell) u &&
  eqb (residualSum u) targetMass.

Open Scope Q_scope.
(* A handoff keeps the endpoint observable explicit. *)
Theorem segment_join g h k j p u c d e :
  0 <= p -> -c <= g-p*h <= c -> -e <= h-k <= e ->
  -d <= k-u*j <= d ->
  -(c+p*(e+d)) <= g-(p*u)*j <= c+p*(e+d).
Proof. intros Hp [Hl Hu] [El Eu] [Dl Du]. split; nra. Qed.
