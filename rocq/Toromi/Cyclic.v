From Stdlib Require Import List Bool ZArith QArith Qcanon Lia Field Permutation.
From Toromi Require Import Fourier Algebra Energy Admissible Sparse ThreeShear.
Import ListNotations.
Open Scope Qc_scope.

Definition rotKey k := K (kz k) (kx k) (ky k).
Definition rotVec v := V (vz v) (vx v) (vy v).
Definition row m := M (rotKey (key m)) (rotVec (value m)).
Definition rotate (a : poly) := map row a.

Lemma key_inj p q : rotKey p = rotKey q -> p = q.
Proof. destruct p,q. unfold rotKey. cbn. congruence. Qed.
Theorem dot_rotate k u : dotK (rotKey k) (rotVec u) = dotK k u.
Proof. unfold rotKey,rotVec. coordinates. Qed.
Lemma sq_rotate k : ksq (rotKey k) = ksq k.
Proof. unfold ksq, rotKey. cbn [kx ky kz]. ring. Qed.
Theorem leray_rotate k u : leray (rotKey k) (rotVec u) = rotVec (leray k u).
Proof.
  unfold leray. destruct (wave_dec k kz0) as [->|h]; [reflexivity|].
  destruct (wave_dec (rotKey k) kz0) as [bad|_].
  - elim h. apply key_inj. exact bad.
  - rewrite dot_rotate, sq_rotate. reflexivity.
Qed.
Theorem advect_rotate p q : advect (row p) (row q) = rotVec (advect p q).
Proof. unfold advect,row. cbn [key value]. now rewrite dot_rotate. Qed.

Theorem coeff_rotate a k : coeff (rotate a) (rotKey k) = rotVec (coeff a k).
Proof.
  induction a as [|m ms IH]; [reflexivity|]. cbn [rotate map coeff]. fold (rotate ms).
  cbn [row key value]. rewrite IH. destruct (wave_dec (key m) k) as [->|ne];
    destruct wave_dec; try reflexivity; exfalso; auto using key_inj.
Qed.
Theorem lap_rotate nu a : laplacian nu (rotate a) = rotate (laplacian nu a).
Proof. unfold laplacian,rotate. rewrite !map_map. apply map_ext. intro m.
  unfold row. cbn [key value]. now rewrite sq_rotate. Qed.
Theorem raw_rotate a b :
 convolution advect (rotate a) (rotate b) = rotate (convolution advect a b).
Proof. induction a as [|p ps IH]; [reflexivity|].
  unfold convolution,rotate in *. cbn [map flat_map]. rewrite map_app,<-IH,!map_map.
  f_equal. apply map_ext. intro q. now rewrite advect_rotate. Qed.
Theorem project_rotate a : project (rotate a) = rotate (project a).
Proof. unfold project,rotate; rewrite !map_map. apply map_ext. intro m.
  unfold row at 1 2 3. cbn [key value]. now rewrite leray_rotate. Qed.
Theorem bilinear_rotate a b k :
  coeff (B (rotate a) (rotate b)) (rotKey k) = rotVec (coeff (B a b) k).
Proof. now rewrite !at_B,raw_rotate,coeff_rotate,leray_rotate. Qed.
Theorem rhs_rotate nu a k :
  coeff (rhs nu (rotate a)) (rotKey k) = rotVec (coeff (rhs nu a) k).
Proof. unfold rhs,rhsRaw,nonlinear.
  now rewrite !coeff_compact,!coeff_add,lap_rotate,raw_rotate,project_rotate,!coeff_rotate. Qed.

Local Lemma nz n : n <> 0%Z -> ofZ n <> 0.
Proof. intros h he. change (ofZ n = ofZ 0) in he. apply Q2Qc_eq_iff in he.
  unfold Qeq in he. cbn in he. lia. Qed.
Theorem diagonal_zero n (hn : n <> 0%Z) v :
  rotVec v = v -> dotK (K n n n) v = czero -> v = vzero.
Proof.
  destruct v as [x y z]. intro eq. inversion eq. subst. intro ht.
  assert (cancel : forall c, ofZ n*c + ofZ n*c + ofZ n*c = 0 -> c=0).
  { intros c h. apply (Qcmult_integral_l (ofZ n) _ (nz n hn)).
    apply (Qcmult_integral_l (ofZ 3)); [discriminate|].
    replace (ofZ 3 * (ofZ n*c)) with (ofZ n*c + ofZ n*c + ofZ n*c); [exact h|].
    change (ofZ 3) with (1+1+1). ring. }
  apply vext; apply cext; apply cancel; first [exact (f_equal re ht) | exact (f_equal im ht)].
Qed.
Theorem diagonal_field (u : wave -> vec)
  (equivariant : forall k, u (rotKey k) = rotVec (u k))
  (solenoidal : forall k, dotK k (u k) = czero) n (hn : n <> 0%Z) :
  u (K n n n) = vzero.
Proof. apply diagonal_zero with n; auto. symmetry; apply (equivariant (K n n n)). Qed.

Theorem equal_input : Permutation (rotate (input 1)) (input 1).
Proof.
  apply NoDup_Permutation.
  - repeat constructor; simpl; intuition discriminate.
  - repeat constructor; simpl; intuition discriminate.
  - intro a. cbn [rotate input map row rotKey rotVec key value vx vy vz kx ky kz In]. tauto.
Qed.
