From Stdlib Require Import List Bool ZArith QArith Qcanon Lia.
From Toromi Require Import Fourier Algebra PhasePair Sparse ThreeShear Collision.
Import ListNotations.
Open Scope Qc_scope.

Definition q (n : Z) (d : positive) := Q2Qc (n#d).
Definition tau := q 1 32768.
Definition epsilon := q 1264 3 * tau*tau*tau.
Definition radius := ofZ (32^3)*epsilon + ofZ (16*33^3)/ofZ (2^33).
Definition produced := target 2.

Definition reference : poly :=
  let a := ThreeShear.input 2 in
  let d := first 1 a in
  polynomial a d (scale half (second 1 a d)) tau.
Definition inPair k := if wave_dec k produced then true else if wave_dec k (kneg produced) then true else false.
Definition pairPart := galerkin inPair.
Definition remainder := galerkin (fun k => negb (inPair k)).
Definition flip (u : poly) := map (fun m => M (key m)
    (if inPair (key m) then vscale (-(1%Qc)) (value m) else value m)) u.

Theorem flip_coeff u k : coeff (flip u) k =
    if inPair k then vscale (-(1%Qc)) (coeff u k) else coeff u k.
Proof.
  unfold flip. induction u as [|m ms IH].
  - cbn [map coeff]. destruct (inPair k); [coordinates|reflexivity].
  - cbn [map coeff key value]. rewrite IH.
    destruct (wave_dec (key m) k) as [e|e]; [rewrite e|reflexivity].
    destruct (inPair k); [coordinates|reflexivity].
Qed.
Theorem flip_energy u k : energyAt (flip u) k = energyAt u k.
Proof.
  unfold energyAt. rewrite flip_coeff. destruct (inPair k); [|reflexivity].
  f_equal. unfold norm2,abs2. cbn [vscale cscale vx vy vz re im]. ring.
Qed.

Definition constantResidual v := scale (-(1%Qc)) (first 1 v).
Theorem residual_coeff v k : coeff (constantResidual v) k = vscale (-(1%Qc)) (coeff (rhs 1 v) k).
Proof. unfold constantResidual. now rewrite at_scale, first_coeff. Qed.

Definition outputKey := K 1 2 2.
Definition read v := im (vy v) - im (vz v).
Definition readB a b := read (leray outputKey (coeff (convolution advect a b) outputKey)).
Theorem readB_spec a b : readB a b = read (coeff (B a b) outputKey).
Proof. unfold readB. now rewrite at_B. Qed.
Definition orderedReadings v :=
  let g := pairPart v in let h := remainder v in
  [readB g h; readB h g; readB g g; readB h h; readB v v].
Definition majorant (s : nat) := bound (fun k => ofZ (length1 k ^ Z.of_nat s)).
Definition leqb (a b : Qc) := if Qclt_le_dec b a then false else true.
Definition paid (s : nat) center opening proposed :=
  leqb opening proposed &&
  leqb (hsq s (merge center (scale (-(1%Qc)) reference))) ((proposed-opening)*(proposed-opening)).

Definition eqbBy {A} (d : forall x y : A, {x=y}+{x<>y}) (x y : A) :=
  if d x y then true else false.
Definition estimators v r := hsq 0 v <= q 3 2 /\ gradSum v <= ofZ 5 /\ residualSum r <= ofZ 10 /\
  majorant 3 v <= ofZ 11 /\ majorant 4 v <= ofZ 19 /\ majorant 3 r <= ofZ 124.
Definition estimatorsb v r := leqb (hsq 0 v) (q 3 2) && leqb (gradSum v) (ofZ 5) &&
  leqb (residualSum r) (ofZ 10) && leqb (majorant 3 v) (ofZ 11) &&
  leqb (majorant 4 v) (ofZ 19) && leqb (majorant 3 r) (ofZ 124).
Definition accepts v r ordered l2 h3 :=
  paid 0 v epsilon l2 && paid 3 v radius h3 && realb v && solenoidalb v && meanZerob v &&
  eqbBy Qc_eq_dec l2 epsilon && eqbBy Qc_eq_dec h3 radius &&
  eqbBy (list_eq_dec mode_dec) v reference &&
  eqbBy (list_eq_dec Qc_eq_dec) (orderedReadings v) ordered &&
  estimatorsb v r && eqbBy (list_eq_dec mode_dec) (constantResidual v) r.

Local Lemma leqb_sound a b : leqb a b = true -> a <= b.
Proof. unfold leqb. destruct Qclt_le_dec; [discriminate|auto]. Qed.
Local Lemma eqbBy_sound {A} dec (x y : A) : eqbBy dec x y = true -> x=y.
Proof. unfold eqbBy. destruct dec; congruence. Qed.
Theorem accepted_fields v r ordered l2 h3 : accepts v r ordered l2 h3 = true ->
    v = reference /\ orderedReadings v = ordered /\ estimators v r /\ constantResidual v = r.
Proof.
  unfold accepts. intro h. repeat rewrite andb_true_iff in h.
  destruct h as [[[[_ hc] ho] hb] hr].
  apply eqbBy_sound in hc, ho, hr. unfold estimatorsb in hb.
  repeat rewrite andb_true_iff in hb. unfold estimators.
  repeat split; try assumption; apply leqb_sound; tauto.
Qed.
Theorem accepted_budgets v r ordered l2 h3 : accepts v r ordered l2 h3 = true ->
    l2 = epsilon /\ h3 = radius.
Proof.
  unfold accepts. intro h. repeat rewrite andb_true_iff in h.
  split; apply (eqbBy_sound Qc_eq_dec); tauto.
Qed.

Local Ltac calculate := repeat apply conj;
  first [apply (decision_true (vec_dec _ _)) | apply (decision_true (Qc_eq_dec _ _)) | idtac];
  vm_compute; first [reflexivity | discriminate].

Theorem reference_estimators : estimators reference (constantResidual reference).
Proof. unfold estimators. calculate. Qed.

Theorem reference_support_check : length reference = 38%nat /\
    forallb (fun m => Z.leb (length1 (key m)) 5) reference = true.
Proof. calculate. Qed.
Local Lemma support_from_rows u k : forallb (fun m => Z.leb (length1 (key m)) 5) u = true ->
    (5 < length1 k)%Z -> coeff u k = vzero.
Proof.
  intros hs h. apply coeff_outside. intro hk. apply in_map_iff in hk as [m [eq hm]].
  apply forallb_forall with (x:=m) in hs; [|assumption].
  apply Z.leb_le in hs. rewrite eq in hs. lia.
Qed.
Theorem reference_support k : (5 < length1 k)%Z -> coeff reference k = vzero.
Proof. exact (support_from_rows reference k (proj2 reference_support_check)). Qed.

Theorem flip_legal : forallb (fun a => realb a && solenoidalb a && meanZerob a)
    [reference;flip reference] = true.
Proof. calculate. Qed.
Theorem flip_readings :
    let r := tau*tau*q 1 8 in
    coeff reference produced = realVec (-r) (-r) r /\
    coeff (flip reference) produced = realVec r r (-r).
Proof. calculate. Qed.
Theorem flip_distance :
    let d := merge (flip reference) (scale (-(1%Qc)) reference) in
    let t2 := tau*tau in
    hsq 3 d = ofZ 81*t2*t2 /\ hsq 0 d = q 3 8*t2*t2 /\
    0 < ofZ 9*t2 /\ (ofZ 9*t2)*(ofZ 9*t2) = ofZ 81*t2*t2 /\
    ofZ 9*t2 < radius /\ epsilon*epsilon < q 3 8*t2*t2 /\
    radius = q 108443 1610612736 /\ radius < q 1 10000.
Proof. calculate. Qed.

Theorem background_coefficients :
    norm2 (coeff reference (K 0 1 0)) <= q 1 4 /\ coeff reference (K 2 3 4) = vzero /\
    norm2 (coeff reference produced) <= tau*tau*tau*tau.
Proof. calculate. Qed.
Theorem successor_readings :
    let g := pairPart reference in let h := remainder reference in
    let tagged := readB g h + readB h g + readB g g in
    readB reference reference = tagged + readB h h /\
    (q 3 16 - q 1 1000)*tau*tau <= readB reference reference /\
    (q 3 16 - q 1 1000)*tau*tau <= tagged /\ magnitude (readB h h) <= tau*tau*tau /\
    readB (flip reference) (flip reference) < 0.
Proof. calculate. Qed.

Theorem flip_rate_margin : readB (flip reference) (flip reference) <=
    -((q 3 16 - q 1 1000)*tau*tau).
Proof. calculate. Qed.

Theorem post_margin total tagged :
    let t2 := tau*tau in
    (q 3 16 - q 1 1000)*t2 - q 45 4*t2*q 1 75 <= total ->
    (q 3 16 - q 1 1000)*t2 - ofZ 5*t2*q 1 75 <= tagged ->
    t2*q 1 32 <= total /\ t2*q 1 10 <= tagged.
Proof.
  intros t2 ht hg. split; eapply Qcle_trans; [|exact ht| |exact hg]; vm_compute; discriminate.
Qed.
