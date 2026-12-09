From Stdlib Require Import List ZArith QArith Qcanon.
From Toromi Require Import Fourier Sparse ThreeShear.
From Toromi.Client Require Import ShearData.
Open Scope Qc_scope.
Definition passes := match fault with
  | O | S O => if list_eq_dec mode_dec (second 1 doubled_input doubled_j1) doubled_j2 then true else false
  | S (S O) => if vec_dec (coeff (scale half doubled_j2) (target 2)) doubled_quadratic then true else false
  | S (S (S O)) => if list_eq_dec mode_dec
      (residual doubled_input doubled_j1 (scale half doubled_j2) 4) rho4 then true else false
  | _ => if Qclt_le_dec (ofZ 3) (ofZ 32*r*tau) then false else true
  end.
Theorem refused : passes = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions refused.
