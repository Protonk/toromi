From Stdlib Require Import List ZArith QArith Qcanon.
From Toromi.Client Require Import CubicLiterals.
Open Scope Qc_scope.

Theorem submitted : nth 1 ordered_rate 0 = Q2Qc ((-1)#4194304) /\
                    nth 1 rate 0 = Q2Qc ((-1)#4194304).
Proof. split; reflexivity. Qed.
