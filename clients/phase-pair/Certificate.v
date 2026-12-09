From Stdlib Require Import List Bool QArith Qcanon.
From Toromi Require Import Fourier PhasePair.
Open Scope Qc_scope.

Record datum := D { velocity : poly; observation : list (wave * Qc); acc : poly;
  energyClaim : Qc; dissClaim : Qc; cosClaim : Qc; cosRateClaim : Qc;
  selectedClaim : Qc; sineClaim : Qc; sineRateClaim : Qc; totalClaim : Qc }.
Definition same {A} (d : forall a b : A, {a=b}+{a<>b}) (a b : A) := if d a b then true else false.
Definition accepts positive d :=
  let u := velocity d in let a := acc d in
  same (list_eq_dec mode_dec) u (input positive) &&
  realb u && solenoidalb u && meanZerob u &&
  same (list_eq_dec row_dec) (spectrum u) (observation d) &&
  same (list_eq_dec mode_dec) (rhs 1 u) a &&
  same Qc_eq_dec (energy u) (energyClaim d) && same Qc_eq_dec (dissipation u) (dissClaim d) &&
  same Qc_eq_dec (cosine u) (cosClaim d) && same Qc_eq_dec (cosine a) (cosRateClaim d) &&
  same Qc_eq_dec (selectedRate u a) (selectedClaim d) && same Qc_eq_dec (newSine u) (sineClaim d) &&
  same Qc_eq_dec (newSine a) (sineRateClaim d) && same Qc_eq_dec (energyRate u a) (totalClaim d).
