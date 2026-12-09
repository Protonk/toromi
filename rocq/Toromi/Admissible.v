From Stdlib Require Import List Bool ZArith QArith Qcanon Lia Field Permutation.
From Toromi Require Import Fourier Algebra Energy.
Import ListNotations.
Open Scope Qc_scope.

Lemma keys_spec u k : In k (keys u) <-> exists m, In m u /\ (key m = k \/ kneg (key m) = k).
Proof.
  unfold keys. rewrite <- in_rev, nodup_In, <- in_rev, in_flat_map.
  cbn [In]. firstorder.
Qed.
Theorem real_iff u : realb u = true <-> forall k, coeff u (kneg k) = vconj (coeff u k).
Proof.
  unfold realb. rewrite forallb_forall. split.
  - intros h k. destruct (in_dec wave_dec k (keys u)) as [hk|hk].
    + specialize (h k hk). destruct vec_dec; congruence.
    + assert (other : ~ In (kneg k) (keys u)).
      { intro E. apply keys_spec in E as [m [hm [e|e]]]; apply hk, keys_spec; exists m; split; auto.
        - right. now rewrite e, neg_neg.
        - left. now rewrite <- (neg_neg k), <- e, neg_neg. }
      rewrite !outside_keys by assumption. coordinates.
  - intros h k _. destruct vec_dec as [e|e]; [reflexivity|exfalso; exact (e (h k))].
Qed.
Theorem compact_solenoidal u : solenoidalb u = true -> forall m, In m (compact u) -> dotK (key m) (value m) = czero.
Proof.
  unfold solenoidalb. rewrite forallb_forall. intros h m hm. apply filter_In in hm as [hm _].
  apply in_map_iff in hm as [k [<- hk]]. specialize (h k hk).
  cbn [key value]. destruct c_dec; congruence.
Qed.
Theorem checked_energy_identity nu u : realb u = true -> solenoidalb u = true ->
  energyRate (compact u) (rhs nu (compact u)) = -nu*dissipation (compact u).
Proof. intros h s. apply energy_identity; [intro k; rewrite !coeff_compact; now apply real_iff|now apply compact_solenoidal]. Qed.
Lemma dotK_scale k v t : dotK k (vscale t v) = cscale t (dotK k v).
Proof. coordinates. Qed.
Theorem coeff_project u k : coeff (project u) k = leray k (coeff u k).
Proof.
  induction u as [|m ms ih].
  - change (vzero = leray k vzero). symmetry. apply leray_fixes. coordinates.
  - change ((if wave_dec (key m) k then vadd (leray (key m) (value m)) (coeff (project ms) k)
      else coeff (project ms) k) = leray k (if wave_dec (key m) k then vadd (value m) (coeff ms k) else coeff ms k)).
    destruct wave_dec as [->|_]; [now rewrite ih,leray_linear|assumption].
Qed.
Theorem rhs_transverse nu u : (forall k, dotK k (coeff u k) = czero) -> forall k, dotK k (coeff (rhs nu u) k) = czero.
Proof.
  intros h k. unfold rhs,rhsRaw. rewrite coeff_compact, coeff_add, coeff_laplacian.
  unfold nonlinear. rewrite coeff_project, dotK_add, dotK_scale, h, leray_transverse. coordinates.
Qed.
Local Lemma coeff_allzero u k : (forall m, In m u -> key m = k -> value m = vzero) -> coeff u k = vzero.
Proof.
  induction u as [|m ms ih]; [reflexivity|]. intro h. cbn [coeff].
  rewrite ih by (intros; apply h; cbn; auto). destruct wave_dec as [e|e]; auto.
  rewrite (h m (or_introl eq_refl) e). apply zero_plus.
Qed.
Theorem rhs_mean_zero nu u : (forall m, In m u -> dotK (key m) (value m) = czero) ->
  coeff (rhs nu u) kz0 = vzero.
Proof.
  intro h. unfold rhs,rhsRaw,nonlinear. rewrite coeff_compact, coeff_add, coeff_laplacian, coeff_project.
  assert (c : coeff (convolution advect u u) kz0 = vzero).
  { apply coeff_allzero. intros m hm e. apply in_flat_map in hm as [p [hp hq]].
    apply in_map_iff in hq as [q [eq _]]. subst m. cbn [key] in e.
    assert (neg : key q = kneg (key p)).
    { destruct (key q), (key p). inversion e. unfold kneg; cbn. f_equal; lia. }
    cbn [value]. unfold advect. rewrite neg,dotK_neg,(h p hp). coordinates. }
  rewrite c. change (vadd (vscale (-nu*0) (coeff u kz0)) vzero = vzero). coordinates.
Qed.

Definition mirror m := M (kneg (key m)) (vconj (value m)).
Local Lemma kneg_add p q : kneg (kadd p q) = kadd (kneg p) (kneg q).
Proof. destruct p,q. unfold kadd,kneg; cbn; f_equal; lia. Qed.
Local Lemma mirror_lap nu m : mirror (M (key m) (vscale (-nu*ksq (key m)) (value m))) =
  M (key (mirror m)) (vscale (-nu * ksq (key (mirror m))) (value (mirror m))).
Proof. unfold mirror. cbn [key value]. rewrite neg_sq. f_equal. coordinates. Qed.
Local Lemma mirror_term p q : mirror (contribution p q) = contribution (mirror p) (mirror q).
Proof.
  unfold mirror,contribution. cbn [key value]. rewrite paired_advect, <- kneg_add, paired_leray. reflexivity.
Qed.
Local Lemma flat_map_perm {A B} (l : list A) (f g : A -> list B) :
  (forall a, In a l -> Permutation (f a) (g a)) -> Permutation (flat_map f l) (flat_map g l).
Proof. induction l; intros h; [reflexivity|]. cbn. apply Permutation_app; [apply h; now left|].
  apply IHl. intros. apply h; now right.
Qed.
Local Definition cross u v := flat_map (fun p => map (contribution p) v) u.
Local Lemma map_flat {A B C} (l : list A) (f : A -> list B) (g : B -> C) :
  map g (flat_map f l) = flat_map (fun a => map g (f a)) l.
Proof. induction l; [reflexivity|]. cbn. now rewrite map_app, IHl. Qed.
Local Lemma flat_map_input {A B C} (l : list A) (f : A -> B) (g : B -> list C) :
  flat_map g (map f l) = flat_map (fun a => g (f a)) l.
Proof. induction l; [reflexivity|]. cbn. now rewrite IHl. Qed.
Local Lemma nonlinear_cross u : nonlinear u = cross u u.
Proof. unfold nonlinear,project,convolution,cross. rewrite map_flat. apply List.flat_map_ext.
  intro p. now rewrite map_map.
Qed.
Local Lemma eq_rect_perm {A} (l m : list A) : l = m -> Permutation l m.
Proof. intros ->; reflexivity. Qed.
Local Lemma rhs_pairs nu u : Permutation (map mirror u) u -> Permutation (map mirror (rhsRaw nu u)) (rhsRaw nu u).
Proof.
  intro h. unfold rhsRaw,add. rewrite map_app. apply Permutation_app.
  - transitivity (laplacian nu (map mirror u)).
    + unfold laplacian. rewrite !map_map. apply eq_rect_perm. apply map_ext. apply mirror_lap.
    + apply Permutation_map,h.
  - rewrite nonlinear_cross. transitivity (cross (map mirror u) (map mirror u)).
    + apply eq_rect_perm. unfold cross. rewrite map_flat,flat_map_input. apply List.flat_map_ext.
      intro p. rewrite !map_map. apply map_ext. apply mirror_term.
    + unfold cross. transitivity (flat_map (fun p => map (contribution p) u) (map mirror u)).
      * apply flat_map_perm. intros. apply Permutation_map,h.
      * apply Permutation_flat_map,h.
Qed.
Local Lemma coeff_perm u v k : Permutation u v -> coeff u k = coeff v k.
Proof.
  intro h. induction h; try congruence. 
  - cbn [coeff]. now rewrite IHh.
  - cbn [coeff]. destruct (wave_dec (key x) k), (wave_dec (key y) k); auto. coordinates.
Qed.
Local Lemma coeff_mirror u k : coeff (map mirror u) (kneg k) = vconj (coeff u k).
Proof.
  induction u as [|m ms ih]; [change (vzero = vconj vzero); coordinates|].
  cbn [map coeff mirror key value]. rewrite ih.
  destruct (wave_dec (kneg (key m)) (kneg k)), (wave_dec (key m) k); try congruence.
  - coordinates.
  - exfalso. apply n. now rewrite <- (neg_neg (key m)), <- (neg_neg k), e.
Qed.
Theorem rhs_real nu u : Permutation (map mirror u) u -> forall k,
  coeff (rhs nu u) (kneg k) = vconj (coeff (rhs nu u) k).
Proof. intros h k. unfold rhs. rewrite !coeff_compact, <- coeff_mirror. symmetry.
  apply coeff_perm, rhs_pairs, h.
Qed.

Theorem solenoidal_iff u : solenoidalb u = true <-> forall k, dotK k (coeff u k) = czero.
Proof.
  unfold solenoidalb. rewrite forallb_forall. split.
  - intros h k. destruct (in_dec wave_dec k (keys u)) as [e|e].
    + specialize (h k e). destruct c_dec; congruence.
    + rewrite outside_keys by assumption. coordinates.
  - intros h k _. destruct c_dec as [e|e]; [reflexivity|exfalso; exact (e (h k))].
Qed.
Local Lemma conj_twice v : vconj (vconj v) = v.
Proof. coordinates. Qed.
Local Lemma mirror_twice m : mirror (mirror m) = m.
Proof. destruct m as [k v]. unfold mirror; cbn [key value]. now rewrite neg_neg,conj_twice. Qed.
Local Lemma compact_member u m : In m (compact u) <-> coeff u (key m) = value m /\ value m <> vzero.
Proof.
  unfold compact. rewrite filter_In, in_map_iff. split.
  - intros [[k [<- hk]] hn]. cbn in *. split; auto. destruct vec_dec; congruence.
  - intros [hv hn]. split.
    + exists (key m). split; [destruct m; cbn in *; congruence|].
      destruct (in_dec wave_dec (key m) (keys u)); auto. exfalso. apply hn.
      rewrite <- hv. now apply outside_keys.
    + destruct vec_dec; congruence.
Qed.
Local Lemma nodup_map_inj {A B} (f : A -> B) (l : list A) :
  (forall x y, f x = f y -> x=y) -> NoDup l -> NoDup (map f l).
Proof.
  intros inj h. induction h; cbn; constructor; auto.
  intro e. apply in_map_iff in e as [y [e hy]]. apply inj in e. congruence.
Qed.
Local Lemma compact_pairs u : realb u = true -> Permutation (map mirror (compact u)) (compact u).
Proof.
  intro hr. assert (keep : forall m, In m (compact u) -> In (mirror m) (compact u)).
  { intros m hm. apply compact_member in hm as [hv hn]. apply compact_member. cbn [mirror key value].
    split; [rewrite (proj1 (real_iff u) hr),hv; reflexivity|].
    intro e. apply hn. rewrite <- (conj_twice (value m)), e. coordinates. }
  assert (nd : NoDup (compact u)).
  { apply NoDup_filter, nodup_map_inj; [intros a b e; exact (f_equal key e)|apply keys_nodup]. }
  apply NoDup_Permutation; auto.
  - apply nodup_map_inj; auto. intros x y e. now rewrite <- (mirror_twice x), <- (mirror_twice y), e.
  - intro m. rewrite in_map_iff. split.
    + intros [n [<- hn]]. now apply keep.
    + intro hm. exists (mirror m). split; [apply mirror_twice|now apply keep].
Qed.
Theorem checked_rhs nu u : realb u = true -> solenoidalb u = true ->
  let a := rhs nu (compact u) in realb a = true /\ solenoidalb a = true /\ meanZerob a = true.
Proof.
  intros hr hs a. split; [apply real_iff,rhs_real,compact_pairs,hr|]. split.
  - apply solenoidal_iff,rhs_transverse. intro k. rewrite coeff_compact. now apply solenoidal_iff.
  - unfold meanZerob,a. rewrite rhs_mean_zero by (now apply compact_solenoidal). destruct vec_dec; congruence.
Qed.
