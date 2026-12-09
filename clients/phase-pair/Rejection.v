From Toromi.Client Require Import Certificate Inputs.

Theorem corrupted_minus : accepts false minus = false /\ accepts true plus = true.
Proof. split; vm_compute; reflexivity. Qed.

Print Assumptions corrupted_minus.
