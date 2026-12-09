From Stdlib Require Import List Bool ZArith QArith Qcanon.
From Toromi Require Import Fourier Algebra PhasePair Sparse ThreeShear.
Import ListNotations.
Open Scope Qc_scope.

Definition pair k v : poly := [M (kneg k) (vconj v); M k v].
Definition cosWave x y a b c := pair (K x y 0) (realVec (a*half) (b*half) (c*half)).
Definition sinWave x y a := sparse (pair (K x y 0) (V czero czero (C 0 (-a*half)))).
Definition sign (b : bool) := if b then 1 else -(1%Qc).
Definition input (three b : bool) :=
  let s := sign b in
  if three then merge (cosWave 2 1 1 (ofZ (-2)) 0)
    (merge (cosWave 3 1 0 0 1) (cosWave 1 1 0 0 s))
  else merge (cosWave 1 1 s (-s) 0) (cosWave 2 1 0 0 1).
Definition amplitude (three b : bool) := if three then (1+sign b)*half else sign b*half.
Definition output (three b : bool) :=
  let s := sign b in if three then merge (sinWave 1 0 ((1+s)*half))
    (merge (sinWave 3 2 (-s*half)) (sinWave 5 2 half))
  else merge (sinWave 1 0 (s*half)) (sinWave 3 2 (s*half)).
Definition lowKey k := if Qclt_le_dec 1 (ksq k) then false else true.
Definition low := galerkin lowKey.

Theorem pressure_and_output three b :
  raw (input three b) (input three b) = output three b /\
  B (input three b) (input three b) = output three b.
Proof. destruct three,b; split; compute_eq (list_eq_dec mode_dec). Qed.
Theorem full_rhs nu three b k :
  coeff (rhs nu (input three b)) k =
  coeff (merge (laplacian nu (input three b)) (output three b)) k.
Proof. rewrite <- first_coeff. unfold first. now rewrite (proj2 (pressure_and_output three b)). Qed.
Theorem admissible three b :
  realb (input three b) = true /\ solenoidalb (input three b) = true /\
  meanZerob (input three b) = true /\ low (input three b) = [].
Proof. destruct three,b; repeat split; reflexivity. Qed.

Definition same_at u v k := if Qc_eq_dec (norm2 (coeff u k)) (norm2 (coeff v k)) then true else false.
Theorem records_equal three :
  low (input three false) = low (input three true) /\
  forall k, norm2 (coeff (input three false) k) = norm2 (coeff (input three true) k).
Proof.
  split. { now rewrite (proj2 (proj2 (proj2 (admissible three false)))),
    (proj2 (proj2 (proj2 (admissible three true)))). }
  intro k. set (a := input three false). set (b := input three true).
  destruct (in_dec wave_dec k (map key a ++ map key b)) as [h|h].
  - assert (all : forallb (same_at a b) (map key a ++ map key b) = true)
      by (unfold a,b; destruct three; reflexivity).
    apply forallb_forall with (x:=k) in all; auto. unfold same_at in all.
    destruct (Qc_eq_dec _ _); congruence.
  - rewrite !coeff_outside; try reflexivity; intro hk; apply h; apply in_or_app; auto.
Qed.
Theorem low_lap nu three b : low (laplacian nu (input three b)) = [].
Proof. destruct three,b; reflexivity. Qed.
Theorem low_nonlinear three b :
  low (B (input three b) (input three b)) = sinWave 1 0 (amplitude three b).
Proof. destruct three,b; compute_eq (list_eq_dec mode_dec). Qed.
Lemma coeff_cut (keep : wave -> bool) u k :
  coeff (galerkin keep u) k = if keep k then coeff u k else vzero.
Proof.
  unfold galerkin. induction u as [|m ms IH]. { now destruct (keep k). }
  cbn [filter coeff]. destruct (wave_dec (key m) k) as [e|ne].
  - rewrite <- e in *. destruct (keep (key m)); cbn [coeff]; rewrite IH;
      destruct (wave_dec (key m) (key m)); congruence.
  - destruct (keep (key m)); cbn [coeff]; try destruct (wave_dec (key m) k); congruence.
Qed.
Theorem low_rhs nu three b k :
  coeff (low (rhs nu (input three b))) k = coeff (sinWave 1 0 (amplitude three b)) k.
Proof.
  rewrite <- (low_nonlinear three b). unfold low. rewrite !coeff_cut.
  destruct (lowKey k) eqn:h; [|reflexivity].
  pose proof (f_equal (fun a => coeff a k) (low_lap nu three b)) as lap.
  unfold low in lap. cbn beta in lap. rewrite coeff_cut,h in lap.
  rewrite <- first_coeff. unfold first. rewrite at_merge,lap. apply zero_plus.
Qed.
Definition hsq (s : nat) (u : poly) := total (keys u) (fun k =>
  Nat.iter s (Qcmult (ksq k)) 1 * norm2 (coeff u k)).
Theorem collision_size b : hsq 3 (input true b) = Q2Qc (1633#2).
Proof. destruct b; compute_eq Qc_eq_dec. Qed.
Theorem no_decoder three :
  ~ exists f : poly -> (wave -> Qc) -> Qc,
    (forall p a b, (forall k, a k = b k) -> f p a = f p b) /\
    forall b, f (low (input three b)) (fun k => norm2 (coeff (input three b) k)) = amplitude three b.
Proof.
  intros [f [ext correct]]. destruct (records_equal three) as [p eq].
  pose proof (correct false) as h. rewrite p, (ext _ _ _ eq), correct in h.
  destruct three; discriminate.
Qed.
Definition harmonic n a := pair (K 0 n 0) (V (C (a*half) 0) czero (C 0 (-a*half))).
Definition newCenter := harmonic 1 1.
Definition removed := harmonic 2 (Q2Qc (1#8)).
Definition oldCenter := merge newCenter removed.
Theorem center_data :
  B oldCenter oldCenter = [] /\ B newCenter newCenter = [] /\
  hsq 3 oldCenter = ofZ 2 /\ hsq 4 oldCenter = ofZ 5 /\ hsq 3 (rhs 1 oldCenter) = ofZ 17 /\
  hsq 3 newCenter = 1 /\ hsq 4 newCenter = 1 /\ hsq 3 (rhs 1 newCenter) = 1 /\ hsq 3 removed = 1.
Proof. repeat split; try (compute_eq Qc_eq_dec); reflexivity. Qed.

Theorem stretching_witness :
  let u := ThreeShear.input 1 in let b := B u u in let j := first 1 u in
  energyRate (laplacian (-(1%Qc)) u) b = 0 /\
  energyRate (laplacian (-(1%Qc)) j) b = Q2Qc (3#2) /\
  energyRate (laplacian (-(1%Qc)) u) (merge (B j u) (B u j)) = Q2Qc ((-3)#4).
Proof. cbv zeta. repeat split; compute_eq Qc_eq_dec. Qed.
