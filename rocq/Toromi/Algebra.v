From Stdlib Require Import ZArith QArith Qcanon Lia Field.
From Toromi Require Import Fourier.
Open Scope Qc_scope.

Lemma cext a b : re a = re b -> im a = im b -> a=b.
Proof. destruct a,b; cbn; congruence. Qed.
Lemma vext a b : vx a = vx b -> vy a = vy b -> vz a = vz b -> a=b.
Proof. destruct a,b; cbn; congruence. Qed.
Lemma ofZ_add a b : ofZ (a+b) = ofZ a + ofZ b.
Proof. unfold ofZ, Qcplus. apply Q2Qc_eq_iff. change (inject_Z (a+b) == Qred (inject_Z a) + Qred (inject_Z b))%Q. rewrite !Qred_correct, inject_Z_plus. reflexivity. Qed.
Lemma ofZ_neg a : ofZ (-a) = -(ofZ a).
Proof. unfold ofZ, Qcopp. apply Q2Qc_eq_iff. change (inject_Z (-a) == -Qred (inject_Z a))%Q. rewrite Qred_correct, inject_Z_opp. reflexivity. Qed.
Lemma ofZ_mul a b : ofZ (a*b) = ofZ a * ofZ b.
Proof. unfold ofZ, Qcmult. apply Q2Qc_eq_iff. change (inject_Z (a*b) == Qred (inject_Z a) * Qred (inject_Z b))%Q. rewrite !Qred_correct, inject_Z_mult. reflexivity. Qed.

Ltac coordinates :=
  first [apply vext; apply cext | apply cext | idtac];
  cbn [dot dotK kadd kneg ksq along vadd vscale vcmul vconj vzero
       cadd cscale cmul conjugate czero vx vy vz kx ky kz re im key value];
  rewrite ?ofZ_neg, ?ofZ_add; ring.

Lemma dot_add u v w : dot u (vadd v w) = cadd (dot u v) (dot u w).
Proof. coordinates. Qed.
Lemma dot_symm u v : dot u v = dot v u.
Proof. coordinates. Qed.
Lemma dot_mul u v c : dot u (vcmul c v) = cmul c (dot u v).
Proof. coordinates. Qed.
Lemma dot_along u k c : dot u (along k c) = cmul c (dotK k u).
Proof. coordinates. Qed.
Lemma dotK_add k u v : dotK k (vadd u v) = cadd (dotK k u) (dotK k v).
Proof. coordinates. Qed.
Lemma dotK_kadd p q u : dotK (kadd p q) u = cadd (dotK p u) (dotK q u).
Proof. coordinates. Qed.
Lemma dotK_neg k u : dotK (kneg k) u = cscale (-(1%Qc)) (dotK k u).
Proof. coordinates. Qed.
Lemma dotK_along k c : dotK k (along k c) = cscale (ksq k) c.
Proof. unfold ksq; coordinates. Qed.
Lemma sq_ne_zero k : k <> kz0 -> ksq k <> 0.
Proof.
  intros h H. unfold ksq in H. rewrite <- !ofZ_mul, <- !ofZ_add in H.
  apply Q2Qc_eq_iff in H. unfold Qeq in H. cbn in H.
  destruct k as [x y z]. cbn in *. apply h. unfold kz0. f_equal; nia.
Qed.
Theorem leray_transverse k v : dotK k (leray k v) = czero.
Proof.
  unfold leray. destruct wave_dec as [->|h].
  - apply cext; cbn [dotK kz0 cadd cscale re im kx ky kz czero]; change (ofZ 0) with (0%Qc); ring.
  - rewrite dotK_add, dotK_along. apply cext; cbn [cadd cscale czero re im]; field; now apply sq_ne_zero.
Qed.
Theorem leray_fixes k v : dotK k v = czero -> leray k v = v.
Proof. intro h. unfold leray. destruct wave_dec; [reflexivity|]. rewrite h. coordinates. Qed.
Theorem leray_idempotent k v : leray k (leray k v) = leray k v.
Proof. apply leray_fixes, leray_transverse. Qed.
Theorem leray_linear k v w : leray k (vadd v w) = vadd (leray k v) (leray k w).
Proof. unfold leray. destruct wave_dec; [reflexivity|]. coordinates. Qed.
Lemma neg_sq k : ksq (kneg k) = ksq k.
Proof. unfold ksq. cbn [kneg kx ky kz]. rewrite !ofZ_neg. ring. Qed.
Theorem paired_leray k v : leray (kneg k) (vconj v) = vconj (leray k v).
Proof.
  unfold leray. destruct (wave_dec k kz0) as [->|h]; [reflexivity|].
  destruct (wave_dec (kneg k) kz0) as [bad|_].
  - exfalso. apply h. destruct k; inversion bad. unfold kz0. f_equal; lia.
  - rewrite neg_sq. coordinates.
Qed.
Theorem paired_advect p q :
  advect (M (kneg (key p)) (vconj (value p))) (M (kneg (key q)) (vconj (value q))) = vconj (advect p q).
Proof. unfold advect. coordinates. Qed.
Theorem pressure_work k u v : dotK k u = czero -> dot u (leray k v) = dot u v.
Proof.
  intro h. unfold leray. destruct wave_dec; [reflexivity|].
  rewrite dot_add, dot_along, h. coordinates.
Qed.
Lemma plus_zero v : vadd v vzero = v.
Proof. coordinates. Qed.
Lemma zero_plus v : vadd vzero v = v.
Proof. coordinates. Qed.
Lemma dot_zero v : dot v vzero = czero.
Proof. coordinates. Qed.
