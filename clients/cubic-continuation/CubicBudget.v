From Stdlib Require Import List Bool ZArith QArith Qcanon.
From Toromi Require Import Fourier PhasePair ProducedMode CubicData.
From Toromi.Client Require Import CubicLiterals.
Import ListNotations.
Open Scope Qc_scope.

Definition valid :=
  (if list_eq_dec mode_dec rho6 (CubicData.residual 6%nat) then true else false) &&
  (if Qc_eq_dec (nth 3 rate 0) (fold_right Qcplus 0 cubic_split) then true else false) &&
  (if Qclt_le_dec (q 5 32) (ofZ 5083*end_time) then false else true).
