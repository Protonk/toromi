From Stdlib Require Import List ZArith QArith Qcanon Bool Lia Field.
From Toromi Require Import Fourier Algebra Energy Admissible ThreeShear.
Import ListNotations.
Open Scope Qc_scope.
Local Definition q (n : Z) (b : positive) := Q2Qc (n#b).
Local Definition keyb p k := Z.eqb (kx p) (kx k) && Z.eqb (ky p) (ky k) && Z.eqb (kz p) (kz k).
Local Fixpoint read (a : poly) k : vec := match a with []=>vzero | m::ms =>
  vadd (if keyb (key m) k then value m else vzero) (read ms k) end.
Local Lemma read_eq a k : read a k = coeff a k.
Proof. induction a as [|p ps IH]; auto. cbn [read coeff]. rewrite IH.
  unfold keyb. destruct wave_dec as [->|ne]; [now rewrite !Z.eqb_refl|].
  destruct (kx (key p) =? kx k)%Z eqn:X, (ky (key p) =? ky k)%Z eqn:Y,
    (kz (key p) =? kz k)%Z eqn:Z; cbn; auto using zero_plus.
  exfalso; apply ne. apply Z.eqb_eq in X,Y,Z. destruct (key p),k; cbn in *; congruence.
Qed.
Create Rewrite HintDb wavekeys.
#[local] Hint Rewrite Z.add_0_l Z.add_0_r Z.eqb_refl : wavekeys.
Local Ltac extract_mixed m :=
  rewrite <- read_eq;
  cbv [rhsRaw add convolution nonlinear project laplacian input target kadd map flat_map app read
    keyb key value kx ky kz];
  autorewrite with wavekeys;
  assert (za : (0 =? m)%Z = false) by (apply Z.eqb_neq; lia);
  assert (na : ((-m) =? m)%Z = false) by (apply Z.eqb_neq; lia);
  rewrite ?za,?na; cbn [andb Z.eqb Pos.eqb Z.add Pos.add Z.pos_sub];
  autorewrite with wavekeys; rewrite ?za,?na; cbn [andb]; repeat rewrite zero_plus; rewrite ?plus_zero.

Local Ltac mixed_coordinates :=
  repeat match goal with |- context [leray ?k ?v] =>
    rewrite (leray_fixes k v) by (unfold advect,realVec; apply cext;
      cbn [key value dotK vcmul cmul cadd cscale re im vx vy vz kx ky kz czero];
      change (ofZ 0) with (0%Qc); change (ofZ 1) with (1%Qc); ring) end;
  unfold advect,realVec; apply vext; apply cext;
    cbn [key value dotK vadd vcmul cmul cadd cscale re im vx vy vz kx ky kz];
    change (ofZ 0) with (0%Qc); change (ofZ 1) with (1%Qc);
    change (q 1 8) with (half*half*half);
    change (q (-1) 8) with (-(half*half*half)); ring.

Lemma raw_left m (hm : (0<m)%Z) nu :
  coeff (convolution advect (rhsRaw nu (input m)) (input m)) (target m) =
   realVec (-ofZ m*q 1 8) (-ofZ m*q 1 8) (q (-1) 8).
Proof. extract_mixed m. mixed_coordinates. Qed.

Lemma raw_right m (hm : (0<m)%Z) nu :
  coeff (convolution advect (input m) (rhsRaw nu (input m))) (target m) =
   realVec (-ofZ m*q 1 8) (-ofZ m*q 1 8) (q (-1) 8).
Proof. extract_mixed m. mixed_coordinates. Qed.

Theorem input_absent (m : Z) : coeff (input m) (target m) = vzero.
Proof. rewrite <-read_eq. cbv [input target read keyb key kx ky kz]. cbn [andb Z.eqb Pos.eqb].
  now repeat rewrite zero_plus. Qed.
Theorem first_absent m (hm : (0<m)%Z) nu : coeff (rhsRaw nu (input m)) (target m) = vzero.
Proof. extract_mixed m. reflexivity. Qed.

Definition mixedRaw m := realVec (-ofZ m * q 1 4) (-ofZ m * q 1 4) (q (-1) 4).
Definition mixedProjected m := vscale ((ofZ m * ofZ m - 1)/(ofZ 4*(ofZ m*ofZ m+ofZ 2)))
  (realVec (-ofZ m) (-ofZ m) (ofZ 2)).

Theorem family_projection m : leray (target m) (mixedRaw m) = mixedProjected m.
Proof.
  assert (hne : target m <> kz0) by discriminate.
  pose proof (sq_ne_zero _ hne) as hs. unfold ksq,target in hs. cbn [kx ky kz] in hs.
  change (ofZ 1) with (1%Qc) in hs.
  unfold leray. destruct wave_dec; [contradiction|].
  unfold mixedRaw,mixedProjected,realVec,target,ksq. apply vext; apply cext;
  cbn [kx ky kz vx vy vz re im along vadd vscale cadd cscale dotK];
  change (ofZ 1) with 1; change (ofZ 2) with (1+1); change (ofZ 4) with (1+1+1+1);
  change (q 1 4) with (1/(1+1+1+1)); change (q (-1) 4) with (-(1/(1+1+1+1)));
  field.
  all: split; [intro H; apply hs; replace (1*1+1*1+ofZ m*ofZ m)
    with (ofZ m*ofZ m+(1+1)) by ring; exact H | discriminate].
Qed.
Definition secondRaw nu a :=
  let d := rhsRaw nu a in add (laplacian nu d)
  (add (project (convolution advect d a)) (project (convolution advect a d))).

Theorem family_derivative m (hm : (0<m)%Z) nu :
  coeff (secondRaw nu (input m)) (target m) = mixedProjected m.
Proof.
  unfold secondRaw. rewrite !coeff_add, coeff_laplacian, first_absent by assumption.
  rewrite !coeff_project, raw_left, raw_right, <-leray_linear by assumption.
  set (b := realVec (-ofZ m*q 1 8) (-ofZ m*q 1 8) (q (-1) 8)).
  assert (hp : q 1 4 = q 1 8 + q 1 8) by (apply Qc_eq_bool_correct; vm_compute; reflexivity).
  assert (hn : q (-1) 4 = q (-1) 8 + q (-1) 8) by (apply Qc_eq_bool_correct; vm_compute; reflexivity).
  assert (sum : vadd b b = mixedRaw m).
  { unfold b,mixedRaw,realVec. apply vext; apply cext; cbn [vadd cadd vx vy vz re im];
    rewrite ?hp,?hn; ring. }
  assert (z : forall t, vscale t vzero = vzero) by (intro; coordinates).
  now rewrite sum,z,zero_plus,family_projection.
Qed.
