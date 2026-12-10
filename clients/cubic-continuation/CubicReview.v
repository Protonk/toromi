From Stdlib Require Import List ZArith QArith Qcanon Lia.
From Toromi Require Import Fourier Algebra PhasePair Sparse ProducedMode CubicData.
From Toromi.Client Require Import CubicLiterals CubicAccept.
Import ListNotations.
Open Scope Qc_scope.

Local Ltac same_table := apply (decision_true (list_eq_dec mode_dec _ _)); vm_compute; reflexivity.
Theorem jets : C0 = jet0 /\ C1 = jet1 /\ C2 = jet2 /\ C3 = jet3.
Proof. repeat split; same_table. Qed.
Theorem low : CubicData.residual 0%nat = rho0 /\ CubicData.residual 1%nat = rho1 /\
    CubicData.residual 2%nat = rho2.
Proof. exact residual_zero. Qed.
Theorem three : CubicData.residual 3%nat = rho3.
Proof. same_table. Qed.
Theorem four : CubicData.residual 4%nat = rho4.
Proof. same_table. Qed.
Theorem five : CubicData.residual 5%nat = rho5.
Proof. same_table. Qed.
Theorem six : CubicData.residual 6%nat = rho6.
Proof. same_table. Qed.

Theorem rows (i j : nat) (hi : (i<4)%nat) (hj : (j<4)%nat) :
    CubicData.read (coeff (ordered i j) CubicData.key) = nth (4*i+j) ordered_rate 0.
Proof.
  rewrite (rate_rows i j hi hj).
  destruct i as [|[|[|[|i]]]]; try lia; destruct j as [|[|[|[|j]]]]; try lia; vm_compute; reflexivity.
Qed.
Theorem rates : rateCoefficients = rate /\ [ellReading;competitorReading;remainingReading] = cubic_split.
Proof.
  destruct cubic_routes as [e [j [r _]]].
  rewrite rate_coefficients,e,j,r. repeat split; reflexivity.
Qed.
Theorem bounds : residual_ceilings = [ofZ 781;ofZ 631;ofZ 1064;ofZ 1306] /\
    [CubicLiterals.tau;end_time;reference_size;gradient;defect;error;rate_error;rate_lower;
     rate_upper;velocity_lower;velocity_upper] =
    [ProducedMode.tau;horizon;q 5 4;ofZ 5;ofZ 782;ofZ 391;ofZ 5083;q 1 32;q 3 8;q 1 256;q 3 32].
Proof. repeat split; apply (decision_true (list_eq_dec Qc_eq_dec _ _)); vm_compute; reflexivity. Qed.
