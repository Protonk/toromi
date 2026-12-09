From Stdlib Require Import QArith Qcanon Bool List Lqa.
From Toromi Require Import Fourier PhasePair Sparse ThreeShear Collision.
Open Scope Qc_scope.

Definition prior := Q2Qc (1#4) + ofZ 512 * Q2Qc (1#2048).
Definition pays offered := if Qclt_le_dec offered prior then false
  else if Qclt_le_dec ((offered-prior)*(offered-prior)) (hsq 3 removed) then false else true.
Theorem switch_review : pays (Q2Qc (3#2)) = true /\ pays prior = false.
Proof. split; reflexivity. Qed.

Theorem pays_iff offered : pays offered = true <-> Q2Qc (3#2) <= offered.
Proof.
  unfold pays. replace prior with (Q2Qc (1#2)) by (compute_eq Qc_eq_dec).
  replace (hsq 3 removed) with (1%Qc) by (compute_eq Qc_eq_dec).
  destruct (Qclt_le_dec offered (Q2Qc (1#2))) as [short|room].
  - change ((offered:Q) < (1#2))%Q in short.
    change (false = true <-> ((3#2) <= (offered:Q))%Q). split; [discriminate|lra].
  - change ((1#2) <= (offered:Q))%Q in room.
    destruct (Qclt_le_dec _ _) as [small|enough].
    + change ((Qred (Qred ((offered:Q) + Qred (-(1#2))) *
        Qred ((offered:Q) + Qred (-(1#2))))) < 1)%Q in small.
      rewrite !Qred_correct in small.
      change (false = true <-> ((3#2) <= (offered:Q))%Q). split; [discriminate|].
      intro ok. assert (p : (0 <= (offered-(3#2))*(offered+(1#2)))%Q)
        by (apply Qmult_le_0_compat; lra). nra.
    + change (1 <= Qred (Qred ((offered:Q) + Qred (-(1#2))) *
        Qred ((offered:Q) + Qred (-(1#2)))))%Q in enough.
      rewrite !Qred_correct in enough.
      change (true = true <-> ((3#2) <= (offered:Q))%Q). split; [|reflexivity].
      intros _. apply Qnot_lt_le. intro short.
      assert (p : (0 < ((3#2)-offered)*(offered+(1#2)))%Q)
        by (apply Qmult_lt_0_compat; lra). nra.
Qed.

Theorem mixed_mode :
  let p := cosWave 1 0 0 0 (Q2Qc (1#8)) in
  let u := merge oldCenter p in let k := K 1 1 0 in
  realb u = true /\ solenoidalb u = true /\ meanZerob u = true /\
  hsq 3 p = Q2Qc (1#128) /\ coeff u k = vzero /\
  coeff (laplacian 1 u) k = vzero /\ vz (coeff (rhs 1 u) k) = C 0 (Q2Qc ((-1)#32)).
Proof. repeat split; first [reflexivity | compute_eq Qc_eq_dec | compute_eq vec_dec | compute_eq c_dec]. Qed.

Theorem low_second (positive : bool) :
  let u := Collision.input true positive in
  low (ThreeShear.second 1 u (ThreeShear.first 1 u)) =
    sinWave 1 0 (if positive then ofZ (-12) else ofZ (-4)).
Proof. destruct positive; compute_eq (list_eq_dec mode_dec). Qed.
