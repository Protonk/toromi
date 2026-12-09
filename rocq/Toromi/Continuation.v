From Stdlib Require Import List.
Section Descent.
Context {T X Y : Type} (zero : T) (add : T -> T -> T).
Context (F : T -> X -> X) (R : X -> Y).
Hypothesis start : forall x, F zero x = x.
Hypothesis append : forall s t x, F (add s t) x = F t (F s x).

(* This graph treats a record as its value, without choosing any representative. *)
Definition graph t r r' := exists x, R x = r /\ R (F t x) = r'.
Theorem descent :
  (forall t r, (exists x, R x = r) -> exists! r', graph t r r') <->
  (forall t x y, R x = R y -> R (F t x) = R (F t y)).
Proof.
  split.
  - intros unique t x y eq. destruct (unique t (R x)) as [v [_ hv]]; [now exists x|].
    transitivity v; [symmetry|]; apply hv; [exists x|exists y]; auto.
  - intros compat t r [x <-]. exists (R (F t x)). split; [now exists x|].
    intros y [z [hz <-]]. apply compat; auto.
Qed.
(* An actual section supplies a function without introducing a choice axiom.
   Its input in the updater is the record. All laws hold on the attained values. *)
Theorem descent_with_section (rep : Y -> X)
  (section_law : forall x, R (rep (R x)) = R x)
  (compat : forall t x y, R x = R y -> R (F t x) = R (F t y)) :
  exists G : T -> Y -> Y,
    (forall t x, G t (R x) = R (F t x)) /\
    (forall x, G zero (R x) = R x) /\
    (forall s t x, G (add s t) (R x) = G t (G s (R x))).
Proof.
  exists (fun t r => R (F t (rep r))).
  assert (H : forall t x, R (F t (rep (R x))) = R (F t x)) by auto.
  repeat split; intros; rewrite !H; try rewrite start; try rewrite append; auto.
Qed.
End Descent.

Section Partial.
Context {T X Y : Type} (F : T -> X -> option X) (R : X -> Y).
Theorem partial_descent :
  (forall t r, (exists x, R x = r) -> exists! v,
    exists x, R x = r /\ option_map R (F t x) = v) <->
  forall t x y, R x = R y -> option_map R (F t x) = option_map R (F t y).
Proof.
  split.
  - intros unique t x y eq. destruct (unique t (R x)) as [v [_ hv]]; [now exists x|].
    transitivity v; [symmetry|]; apply hv; [exists x|exists y]; auto.
  - intros compat t r [x <-]. exists (option_map R (F t x)). split; [now exists x|].
    intros v [z [hz <-]]. apply compat; auto.
Qed.
End Partial.

Section Certificates.
Context {T X C : Type} (zero : T) (le lt : T -> T -> Prop)
  (path : T -> X -> option X) (cert : C -> X -> Prop).
Record procedure := {
  duration : C -> T; next : C -> C;
  positive : forall c, lt zero (duration c);
  realized : forall c, exists x, cert c x;
  through : forall c x, cert c x -> forall t, le zero t -> le t (duration c) ->
    exists y, path t x = Some y;
  endpoint : forall c x, cert c x -> exists y, path (duration c) x = Some y /\ cert (next c) y
}.
Theorem two_steps (P : procedure) (add : T -> T -> T)
  (law : forall s t x, path (add s t) x =
    match path s x with Some y => path t y | None => None end) c x (h : cert c x) :
  exists z, path (add (duration P c) (duration P (next P c))) x = Some z /\
    cert (next P (next P c)) z.
Proof. destruct (endpoint P c x h) as [y [ey hy]].
  destruct (endpoint P _ y hy) as [z [ez hz]]. exists z. now rewrite law,ey. Qed.
End Certificates.
Theorem same_solution {X} (A B : X -> Prop) (e : option X) :
  (exists x, e = Some x /\ A x) -> (exists y, e = Some y /\ B y) ->
  exists x, e = Some x /\ A x /\ B x.
Proof. intros [x [-> ax]] [y [h by']]. inversion h; subst. now exists y. Qed.
