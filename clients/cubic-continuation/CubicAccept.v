From Toromi.Client Require Import CubicBudget.
Theorem accepted : valid = true.
Proof. vm_compute. first [reflexivity | fail 1 "false cubic certificate obligation"]. Qed.
