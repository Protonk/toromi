From Toromi.Client Require Import CubicBudget.
Theorem rejected : valid = false.
Proof. vm_compute. reflexivity. Qed.
