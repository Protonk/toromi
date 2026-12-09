From Stdlib Require Import List Bool ZArith QArith Qcanon.
From Toromi Require Import Fourier.
Import ListNotations.
Open Scope Qc_scope.

Definition ex := K 1 0 0.
Definition ey := K 0 1 0.
Definition sumKey := K 1 1 0.
Definition diffKey := K 1 (-1) 0.
Definition newKey := K 2 1 0.
Definition sign (positive : bool) := if positive then ofZ 1 else ofZ (-1).
Definition pairModes k v := [M k v; M (kneg k) (vconj v)].
Definition cosY c := V czero (C (c/ofZ 2) 0) czero.
Definition cosZ c := V czero czero (C (c/ofZ 2) 0).
Definition sinZ s := V czero czero (C 0 (-s/ofZ 2)).
Definition input b := pairModes ex (cosY (ofZ 8)) ++ pairModes ey (sinZ (sign b)) ++ pairModes sumKey (cosZ 1).
Definition acceleration b :=
  let s := sign b in pairModes ex (cosY (ofZ (-8))) ++ pairModes ey (sinZ (ofZ 4-s)) ++
  pairModes sumKey (cosZ (ofZ (-2)-ofZ 4*s)) ++ pairModes diffKey (cosZ (ofZ (-4)*s)) ++
  pairModes newKey (sinZ (ofZ 4)).

(* Reduce the decision procedure and then use its equality proof. *)
Lemma decision_true {A} {x y : A} (d : {x=y}+{x<>y}) :
  (if d then true else false) = true -> x=y.
Proof. destruct d; congruence. Qed.
Ltac compute_eq dec := apply (decision_true (dec _ _)); vm_compute; reflexivity.

Theorem rhs_eq b : rhs 1 (input b) = acceleration b.
Proof. destruct b; compute_eq (list_eq_dec mode_dec). Qed.

Definition spectrum u := map (fun m => (key m, norm2 (value m)/ofZ 2)) (compact u).
Definition cosine u := ofZ 2 * re (vz (coeff u sumKey)).
Definition newSine u := ofZ (-2) * im (vz (coeff u newKey)).
Definition selectedRate u a := cosine u * cosine a / ofZ 2.
Definition row_dec (a b : wave * Qc) : {a=b}+{a<>b}.
Proof. decide equality; [apply Qc_eq_dec|apply wave_dec]. Defined.
Theorem spectrum_eq : spectrum (input false) = spectrum (input true).
Proof. compute_eq (list_eq_dec row_dec). Qed.
Lemma coeff_outside u k : ~ In k (map key u) -> coeff u k = vzero.
Proof. induction u as [|m ms IH]; cbn; auto. destruct (wave_dec (key m) k); intuition. Qed.
Theorem energyAt_eq k : energyAt (input false) k = energyAt (input true) k.
Proof.
  destruct (in_dec wave_dec k (map key (input false))) as [h|h].
  - change (ex=k \/ kneg ex=k \/ ey=k \/ kneg ey=k \/ sumKey=k \/ kneg sumKey=k \/ False) in h.
    destruct h as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; compute_eq Qc_eq_dec.
  - unfold energyAt. rewrite !coeff_outside; auto.
Qed.
Theorem initial b : realb (input b) = true /\ solenoidalb (input b) = true /\ meanZerob (input b) = true /\
  energy (input b) = Q2Qc (33#2) /\ dissipation (input b) = Q2Qc (67#2) /\
  cosine (input b) = 1 /\ newSine (input b) = 0.
Proof. destruct b; repeat split; try (compute_eq Qc_eq_dec); reflexivity. Qed.
Theorem rates b : cosine (rhs 1 (input b)) = (if b then ofZ (-6) else ofZ 2) /\
  selectedRate (input b) (rhs 1 (input b)) = (if b then ofZ (-3) else ofZ 1) /\
  newSine (rhs 1 (input b)) = ofZ 4 /\ energyRate (input b) (rhs 1 (input b)) = Q2Qc ((-67)#2).
Proof. rewrite rhs_eq. destruct b; repeat split; compute_eq Qc_eq_dec. Qed.
Theorem no_spectrum_decoder :
  ~ exists read : list (wave * Qc) -> Qc, forall b, read (spectrum (input b)) = selectedRate (input b) (rhs 1 (input b)).
Proof.
  intros [read correct]. specialize (correct false) as a. specialize (correct true) as b.
  rewrite spectrum_eq, (proj1 (proj2 (rates false))) in a.
  rewrite (proj1 (proj2 (rates true))) in b. rewrite a in b. discriminate.
Qed.
Theorem sign_bit b : (if b : bool then ofZ (-3) else ofZ 1) = selectedRate (input b) (rhs 1 (input b)).
Proof. symmetry. apply (proj1 (proj2 (rates b))). Qed.

Theorem split_rate b : selectedRate (input b) (laplacian 1 (input b)) = ofZ (-1) /\
  selectedRate (input b) (nonlinear (input b)) = (if b then ofZ (-2) else ofZ 2).
Proof. destruct b; split; compute_eq Qc_eq_dec. Qed.
Theorem no_extensional_decoder : ~ exists read : (wave -> Qc) -> Qc,
  (forall f g, (forall k, f k = g k) -> read f = read g) /\
  forall b, read (energyAt (input b)) = selectedRate (input b) (rhs 1 (input b)).
Proof.
  intros [read [ext correct]]. pose proof (ext _ _ energyAt_eq) as e.
  rewrite !correct, (proj1 (proj2 (rates false))), (proj1 (proj2 (rates true))) in e. discriminate.
Qed.
