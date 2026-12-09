From Stdlib Require Import List Bool.
Import ListNotations.
Set Implicit Arguments.

Inductive verdict (A : Type) := unattained | value (a : A) | ambiguous.
Arguments unattained {A}.
Arguments ambiguous {A}.
Arguments value {A} _.

Section Classify.
  Context {A : Type} (eqA : forall x y : A, {x=y}+{x<>y}).
  Definition classify (l : list A) : verdict A :=
    match l with
    | [] => unattained
    | a::xs => if forallb (fun b => if eqA b a then true else false) xs then value a else ambiguous
    end.

  Lemma attained_iff xs a : classify xs = value a <-> In a xs /\ forall b, In b xs -> b=a.
  Proof.
    destruct xs as [|x xs]; cbn; [intuition discriminate|].
    destruct (forallb _ xs) eqn:E.
    - rewrite forallb_forall in E. split.
      + intro h; inversion h; subst. split; [auto|]. intros b [<-|hin]; auto.
        specialize (E b hin). destruct (eqA b a); congruence.
      + intros [_ h]. now rewrite (h x (or_introl eq_refl)).
    - split; [discriminate|]. intros [_ h].
      assert (x=a) by (apply h; auto). subst x.
      assert (forallb (fun b => if eqA b a then true else false) xs = true).
      { apply forallb_forall. intros b hin. destruct (eqA b a); intuition. }
      congruence.
  Qed.
End Classify.

Section Record.
  Context {S R Q A : Type} (eqR : forall x y : R, {x=y}+{x<>y})
    (eqA : forall x y : A, {x=y}+{x<>y}).
  Variable legal : list S.
  Variable obs : S -> R.
  Variable ask : S -> Q -> A.
  Definition compatible r := filter (fun s => if eqR (obs s) r then true else false) legal.
  Definition lookup r q := classify eqA (map (fun s => ask s q) (compatible r)).
  Lemma fiber_spec r s : In s (compatible r) <-> In s legal /\ obs s = r.
  Proof. unfold compatible. rewrite filter_In. destruct (eqR (obs s) r); intuition discriminate. Qed.

  Theorem lookup_iff r q a : lookup r q = value a <->
    (exists s, In s legal /\ obs s = r) /\ forall s, In s legal -> obs s = r -> ask s q = a.
  Proof.
    unfold lookup. rewrite attained_iff, in_map_iff. split.
    - intros [[s [_ Hs]] all]. apply fiber_spec in Hs. split; [now exists s|].
      intros t ht he. apply all, in_map_iff. exists t. split; [reflexivity|now apply fiber_spec].
    - intros [[s [hs he]] all]. split.
      + exists s. split; [auto|now apply fiber_spec].
      + intros b Hb. apply in_map_iff in Hb as [t [<- Ht]]. apply fiber_spec in Ht. now apply all.
  Qed.
  Theorem unattained_iff r q : lookup r q = unattained <-> forall s, In s legal -> obs s <> r.
  Proof.
    unfold lookup. destruct (compatible r) as [|s rest] eqn:H.
    - split; auto. intros _ t ht same.
      assert (In t (compatible r)) by (apply fiber_spec; auto). now rewrite H in H0.
    - cbn. destruct (forallb _ _); split; try discriminate; intros impossible;
        assert (In s (compatible r)) by (rewrite H; now left);
        apply fiber_spec in H0 as [hs he]; now destruct (impossible s hs he).
  Qed.
  Theorem decoder_iff_same_answers :
    (exists read : R -> Q -> verdict A, forall s, In s legal -> forall q, read (obs s) q = value (ask s q)) <->
    forall s, In s legal -> forall t, In t legal -> obs s = obs t -> forall q, ask s q = ask t q.
  Proof.
    split.
    - intros [read h] s hs t ht e q. specialize (h s hs q) as a. rewrite e, (h t ht q) in a. congruence.
    - intros h. exists lookup. intros s hs q. apply lookup_iff. split; [now exists s|].
      intros t ht e. now apply h.
  Qed.
End Record.

Record machine (S : Type) := {
  states : list S;
  step : S -> S;
  closed : forall s, In s states -> In (step s) states
}.

Section Update.
  Context {S R A : Type} (eqR : forall x y : R, {x=y}+{x<>y})
    (eqA : forall x y : A, {x=y}+{x<>y}) (m : machine S) (obs : S -> R) (retain : S -> A).
  Definition nextRead := lookup eqR eqA (states m) obs (fun s (_ : unit) => retain (step m s)).
  Definition updateTest := forallb (fun s => match nextRead (obs s) tt with
    | value a => if eqA a (retain (step m s)) then true else false
    | _ => false end) (states m).
  Theorem update_iff : updateTest = true <->
    forall s, In s (states m) -> forall t, In t (states m) -> obs s = obs t -> retain (step m s) = retain (step m t).
  Proof.
    unfold updateTest. rewrite forallb_forall. split.
    - intros h s hs t ht e. specialize (h t ht).
      destruct (nextRead (obs t) tt) as [|a|] eqn:E; try discriminate.
      destruct (eqA a (retain (step m t))); [subst|discriminate].
      apply lookup_iff in E as [_ E]. now apply E.
    - intros h s hs.
      assert (E : nextRead (obs s) tt = value (retain (step m s))).
      { apply lookup_iff. split; [now exists s|]. intros t ht e. now apply h. }
      rewrite E. destruct eqA; congruence.
  Qed.
End Update.
