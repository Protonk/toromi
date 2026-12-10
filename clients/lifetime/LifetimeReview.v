From Stdlib Require Import List Bool ZArith QArith Qcanon Lqa.
From Toromi Require Import Fourier Sparse ThreeShear LifetimeCertificate.
Import ListNotations.
Open Scope Qc_scope.

Local Definition q (n : Z) (d : positive) := Q2Qc (n#d).
Definition signedRows : poly :=
  [M (K (-1) 0 0) (realVec 0 (q 1 24) 0); M (K 1 0 0) (realVec 0 (q 1 24) 0);
   M (K 0 (-2) 0) (V czero czero (C 0 (q (-1) 100)));
   M (K 0 2 0) (V czero czero (C 0 (q 1 100)))].
Definition centreRows : poly :=
  [M (K (-1) 0 0) (realVec 0 1 0); M (K 1 0 0) (realVec 0 1 0);
   M (K 0 (-1) 0) (realVec 0 0 (q 1 200)); M (K 0 1 0) (realVec 0 0 (q 1 200));
   M (K 0 0 (-1)) (realVec (q 1 200) 0 0); M (K 0 0 1) (realVec (q 1 200) 0 0)].

Theorem signed_review :
  realb signedRows && solenoidalb signedRows && meanZerob signedRows &&
  eqb (residualSum signedRows) (q 31 300) &&
  allRows (B signedRows signedRows) (ofZ 5) (q 1 300) 4 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem centre_review :
  realb centreRows && solenoidalb centreRows && meanZerob centreRows &&
  allRows centreRows 1 (q 101 50) 6 &&
  allRows (B centreRows centreRows) (ofZ 2) (q 401 10000) 12 = true.
Proof. vm_compute. reflexivity. Qed.
