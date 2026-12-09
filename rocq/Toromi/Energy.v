From Stdlib Require Import List Bool ZArith QArith Qcanon Lia Field.
From Toromi Require Import Fourier Algebra.
Import ListNotations.
Open Scope Qc_scope.

Local Lemma total_cons {A} a (l : list A) f : total (a::l) f = f a + total l f.
Proof. reflexivity. Qed.
Lemma total_zero {A} (l : list A) : total l (fun _ => 0) = 0.
Proof. induction l; [reflexivity|change (0 + total l (fun _ => 0) = 0); rewrite IHl; ring]. Qed.
Lemma total_congr {A} (l : list A) (f g : A -> Qc) :
  (forall a, In a l -> f a = g a) -> total l f = total l g.
Proof. induction l; intro h; [reflexivity|]. change (f a + total l f = g a + total l g).
  rewrite (h a (or_introl eq_refl)), IHl; auto. intros t ht. apply h; now right.
Qed.
Lemma total_add {A} (l : list A) (f g : A -> Qc) :
  total l (fun a => f a + g a) = total l f + total l g.
Proof. induction l; [cbn [total fold_right]; ring|].
  rewrite !total_cons. rewrite IHl; ring. Qed.
Lemma total_swap {A B} (l : list A) (m : list B) f :
  total l (fun a => total m (f a)) = total m (fun b => total l (fun a => f a b)).
Proof. induction l; [symmetry; apply total_zero|].
  change (total m (f a) + total l (fun x => total m (f x)) = total m (fun b => f a b + total l (fun x => f x b))).
  now rewrite total_add, IHl. Qed.
Lemma total_map {A B} (l : list A) (f : A -> B) g :
  total (map f l) g = total l (fun a => g (f a)).
Proof. induction l; [reflexivity|]. cbn [map]; rewrite !total_cons. now rewrite IHl. Qed.
Lemma total_append {A} (l m : list A) f : total (l++m) f = total l f + total m f.
Proof. induction l; [apply eq_sym, Qcplus_0_l|].
  change (f a + total (l++m) f = (f a+total l f)+total m f). rewrite IHl; ring. Qed.
Lemma total_flat {A B} (l : list A) (f : A -> list B) g :
  total (flat_map f l) g = total l (fun a => total (f a) g).
Proof. induction l; [reflexivity|]. cbn [flat_map]. rewrite total_append, IHl. reflexivity. Qed.

Lemma keys_nodup u : NoDup (keys u).
Proof. apply NoDup_rev, NoDup_nodup. Qed.
Lemma outside_keys u k : ~In k (keys u) -> coeff u k = vzero.
Proof.
  intro h. induction u as [|m ms IH]; [reflexivity|].
  assert (contains : forall l j, In j (keys l) <-> In j (flat_map (fun t => [key t; kneg (key t)]) l)).
  { intros. unfold keys. rewrite <- in_rev, nodup_In, <- in_rev. reflexivity. }
  rewrite contains in h. cbn [flat_map app In] in h.
  cbn [coeff]. destruct (wave_dec (key m) k); [tauto|]. apply IH. rewrite contains. tauto.
Qed.
Lemma coeff_table ks w k : NoDup ks -> coeff (map (fun j => M j (w j)) ks) k =
  if in_dec wave_dec k ks then w k else vzero.
Proof.
  intro h. induction h as [|j js fresh nd IH]; [reflexivity|].
  cbn [map coeff key value]. rewrite IH. destruct (wave_dec j k), (in_dec wave_dec k (j::js)),
    (in_dec wave_dec k js); subst; try rewrite plus_zero; cbn [In] in *; intuition.
Qed.
Lemma coeff_filter u k :
  coeff (filter (fun m => if vec_dec (value m) vzero then false else true) u) k = coeff u k.
Proof. induction u as [|m ms IH]; [reflexivity|]. cbn [filter coeff].
  destruct (vec_dec (value m) vzero) as [e|e]; cbn [coeff]; rewrite IH; destruct wave_dec; auto.
  now rewrite e, zero_plus.
Qed.
Theorem coeff_compact u k : coeff (compact u) k = coeff u k.
Proof. unfold compact. rewrite coeff_filter, coeff_table by apply keys_nodup.
  destruct in_dec; auto. symmetry. now apply outside_keys. Qed.

Lemma dot_coeff v u k : re (dot v (coeff u k)) =
  total u (fun m => if wave_dec (key m) k then re (dot v (value m)) else 0).
Proof. induction u as [|m ms IH]; [now rewrite dot_zero|].
  change (re (dot v (if wave_dec (key m) k then vadd (value m) (coeff ms k) else coeff ms k)) =
    (if wave_dec (key m) k then re (dot v (value m)) else 0)+ total ms (fun t => if wave_dec (key t) k then re (dot v (value t)) else 0)).
  destruct wave_dec; [rewrite dot_add|]; cbn [cadd re]; rewrite IH; ring.
Qed.
Lemma total_at ks f k : NoDup ks ->
  total ks (fun j => if wave_dec k j then f j else 0) = if in_dec wave_dec k ks then f k else 0.
Proof.
  intro h. induction h as [|j js fresh nd IH]; [reflexivity|].
  rewrite total_cons. rewrite IH.
  destruct (wave_dec k j), (in_dec wave_dec k (j::js)), (in_dec wave_dec k js);
    subst; cbn [In] in *; try ring; exfalso; intuition congruence.
Qed.

Definition contribution p q := M (kadd (key p) (key q)) (leray (kadd (key p) (key q)) (advect p q)).
Definition work r m := if wave_dec (key r) (kneg (key m)) then re (dot (value m) (value r)) else 0.
Lemma neg_neg k : kneg (kneg k) = k.
Proof. destruct k. unfold kneg; cbn; f_equal; lia. Qed.
Lemma triad_swap p q r : r = kneg (kadd p q) <-> q = kneg (kadd p r).
Proof. destruct p,q,r; unfold kneg,kadd; cbn; split; intro h; inversion h; f_equal; lia. Qed.
Lemma triad_cancel p q r : dotK (key p) (value p) = czero -> dotK (key q) (value q) = czero ->
  dotK (key r) (value r) = czero -> work r (contribution p q) + work q (contribution p r) = 0.
Proof.
  intros hp hq hr. unfold work,contribution; cbn [key value].
  destruct (wave_dec (key r) (kneg (kadd (key p) (key q)))) as [e|e];
    destruct (wave_dec (key q) (kneg (kadd (key p) (key r)))) as [e'|e']; try ring;
    try (exfalso; apply e', triad_swap; assumption); try (exfalso; apply e, triad_swap; assumption).
  assert (pr : dotK (kadd (key p) (key q)) (value r) = czero).
  { rewrite <- (neg_neg (kadd (key p) (key q))), <- e, dotK_neg, hr. apply cext; reflexivity. }
  assert (pq : dotK (kadd (key p) (key r)) (value q) = czero).
  { rewrite <- (neg_neg (kadd (key p) (key r))), <- e', dotK_neg, hq. apply cext; reflexivity. }
  rewrite (dot_symm (leray _ _) (value r)), (dot_symm (leray _ _) (value q)),
    !pressure_work by assumption.
  unfold advect. rewrite !dot_mul, e, dotK_neg, dotK_kadd, hp, (dot_symm (value q) (value r)).
  cbn [czero cadd cmul cscale re im]; ring.
Qed.

Definition meanWork u a := total a (fun m => re (dot (value m) (coeff u (kneg (key m))))).
Lemma antisym_sum u (f : mode -> mode -> Qc) :
  (forall q, In q u -> forall r, In r u -> f q r + f r q = 0) -> total u (fun q => total u (f q)) = 0.
Proof.
  intro h. pose proof (total_swap u u f) as swap.
  assert (E : total u (fun q => total u (f q)) + total u (fun q => total u (fun r => f r q)) = 0).
  { rewrite <- total_add, <- (total_zero u). apply total_congr. intros q hq.
    rewrite <- total_add, <- (total_zero u). apply total_congr. now apply h. }
  rewrite <- swap in E.
  set (s := total u (fun q => total u (f q))) in *. transitivity ((s+s)/(1+1)).
  - field. intro bad. discriminate.
  - rewrite E. field. intro bad. discriminate.
Qed.
Theorem nonlinear_work_zero u : (forall m, In m u -> dotK (key m) (value m) = czero) ->
  meanWork u (nonlinear u) = 0.
Proof.
  intro h. unfold meanWork,nonlinear,project,convolution. rewrite total_map, total_flat, <- (total_zero u).
  apply total_congr. intros p hp. rewrite total_map.
  change (total u (fun q => re (dot (value (contribution p q)) (coeff u (kneg (key (contribution p q)))))) = 0).
  transitivity (total u (fun q => total u (fun r => work r (contribution p q)))).
  - apply total_congr. intros q _. apply dot_coeff.
  - apply antisym_sum. intros. apply triad_cancel; auto.
Qed.
Theorem energyRate_eq_meanWork u a : (forall k, coeff u (kneg k) = vconj (coeff u k)) ->
  energyRate u a = meanWork u a.
Proof.
  intro real. unfold energyRate,meanWork.
  transitivity (total (keys u) (fun k => total a (fun m =>
    if wave_dec (key m) k then re (dot (vconj (coeff u k)) (value m)) else 0))).
  - apply total_congr. intros. apply dot_coeff.
  - rewrite total_swap. apply total_congr. intros m _. rewrite total_at by apply keys_nodup.
    rewrite real, dot_symm. destruct in_dec; auto. rewrite outside_keys by assumption.
    assert (z : vconj vzero = vzero) by coordinates. rewrite z, dot_zero. reflexivity.
Qed.
Theorem nonlinear_energy_cancel u : (forall k, coeff u (kneg k) = vconj (coeff u k)) ->
  (forall m, In m u -> dotK (key m) (value m) = czero) -> energyRate u (nonlinear u) = 0.
Proof. intros. rewrite energyRate_eq_meanWork by assumption. now apply nonlinear_work_zero. Qed.

Local Lemma v_assoc a b c : vadd (vadd a b) c = vadd a (vadd b c).
Proof. coordinates. Qed.
Theorem coeff_add u v k : coeff (add u v) k = vadd (coeff u k) (coeff v k).
Proof. induction u as [|m ms IH]; [symmetry; apply zero_plus|].
  change ((if wave_dec (key m) k then vadd (value m) (coeff (add ms v) k) else coeff (add ms v) k) =
    vadd (if wave_dec (key m) k then vadd (value m) (coeff ms k) else coeff ms k) (coeff v k)).
  destruct wave_dec; rewrite IH; auto. symmetry; apply v_assoc.
Qed.
Theorem coeff_laplacian nu u k : coeff (laplacian nu u) k = vscale (-nu*ksq k) (coeff u k).
Proof. induction u as [|m ms IH]; [change (vzero = vscale (-nu*ksq k) vzero); coordinates|].
  change ((if wave_dec (key m) k then vadd (vscale (-nu*ksq (key m)) (value m)) (coeff (laplacian nu ms) k)
    else coeff (laplacian nu ms) k) = vscale (-nu*ksq k)
    (if wave_dec (key m) k then vadd (value m) (coeff ms k) else coeff ms k)).
  destruct wave_dec as [<-|_]; [rewrite IH; coordinates|exact IH].
Qed.
Local Lemma total_scale {A} (l : list A) (f : A -> Qc) t : total l (fun a => t*f a) = t*total l f.
Proof. induction l; [change (0 = t*0); ring|]. rewrite !total_cons, IHl; ring. Qed.
Theorem energy_identity nu u : (forall k, coeff u (kneg k) = vconj (coeff u k)) ->
  (forall m, In m u -> dotK (key m) (value m) = czero) -> energyRate u (rhs nu u) = -nu*dissipation u.
Proof.
  intros real sol. pose proof (nonlinear_energy_cancel u real sol) as cancel.
  transitivity (total (keys u) (fun k => (-nu)*(ksq k*norm2 (coeff u k)) +
    re (dot (vconj (coeff u k)) (coeff (nonlinear u) k)))).
  - unfold energyRate,rhs,rhsRaw. apply total_congr. intros k _.
    rewrite coeff_compact, coeff_add, coeff_laplacian, dot_add. cbn [cadd re].
    f_equal. unfold dot,vconj,vscale,norm2,abs2. cbn [cmul cadd cscale conjugate vx vy vz re im]. ring.
  - rewrite total_add, total_scale. unfold energyRate in cancel. rewrite cancel. unfold dissipation. ring.
Qed.
