From Stdlib Require Import QArith Qcanon Bool.
From Toromi Require Import Fourier Collision.
Open Scope Qc_scope.

Definition prior := Q2Qc (1#4) + ofZ 512 * Q2Qc (1#2048).
Definition pays offered := if Qclt_le_dec offered prior then false
  else if Qclt_le_dec ((offered-prior)*(offered-prior)) (hsq 3 removed) then false else true.
Theorem switch_review : pays (Q2Qc (3#2)) = true /\ pays prior = false.
Proof. split; reflexivity. Qed.
