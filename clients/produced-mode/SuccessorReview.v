From Stdlib Require Import List ZArith QArith Qcanon.
From Toromi Require Import Fourier PhasePair ProducedMode.
From Toromi.Client Require Import SuccessorData.
Import ListNotations.
Open Scope Qc_scope.

Theorem accepted : accepts center residual ordered initial_l2 initial_h3 = true.
Proof. vm_compute. first [reflexivity | fail 1 "false produced-mode certificate obligation"]. Qed.

Theorem clock_and_readings :
    [clock; interaction_duration; existence_duration; weighted_bound; gain_per_time; tagged_rate_floor] =
      [tau; tau*tau*tau; ofZ 2*tau; ofZ 16; tau*tau*q 1 64; tau*tau*q 1 10] /\
    first_signed = [tau*tau*q 1 8-epsilon; tau*tau*q 1 8+epsilon].
Proof.
  split; apply (decision_true (list_eq_dec Qc_eq_dec _ _)); vm_compute;
    first [reflexivity | fail 1 "false produced-mode certificate obligation"].
Qed.

Theorem fields : center = reference /\ orderedReadings center = ordered /\
    estimators center residual /\ constantResidual center = residual.
Proof. exact (accepted_fields _ _ _ _ _ accepted). Qed.
Theorem budgets : initial_l2 = epsilon /\ initial_h3 = radius.
Proof. exact (accepted_budgets _ _ _ _ _ accepted). Qed.
Theorem residual_at k : coeff residual k = vscale (-(1%Qc)) (coeff (rhs 1 center) k).
Proof. rewrite <- (proj2 (proj2 (proj2 fields))). apply residual_coeff. Qed.
Theorem rows : length center = 38%nat /\ length residual = 202%nat.
Proof. vm_compute. auto. Qed.
