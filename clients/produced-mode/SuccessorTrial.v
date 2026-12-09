From Stdlib Require Import List Qcanon.
From Toromi Require Import Fourier ProducedMode.
From Toromi.Client Require Import SuccessorData.

Definition passes : bool := match fault with
  | O => paid 0 center epsilon initial_l2
  | S O => realb center
  | S (S O) => eqbBy (list_eq_dec Qc_eq_dec) (orderedReadings center) ordered
  | S (S (S O)) => paid 3 center radius initial_h3
  | S (S (S (S O))) => eqbBy (list_eq_dec mode_dec) (constantResidual center) residual
  | _ => eqbBy Qc_eq_dec interaction_duration (tau*tau*tau)%Qc
  end.
Theorem refused : passes = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions refused.
