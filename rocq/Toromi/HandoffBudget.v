From Stdlib Require Import QArith Lqa.
From Toromi Require Import Handoff.
Open Scope Q_scope.

Definition offset (dropped : bool) : Q := if dropped then 1 else 2.
Definition rate (dropped : bool) := if dropped then growth 1 1 1 else growth 2 3 5.
Definition credit c t := c-80*t.
Definition radius dropped c t := 1 / credit c t - offset dropped.

Theorem clock c s t : credit (credit c s) t == credit c (s+t).
Proof. unfold credit; ring. Qed.

Theorem majorant dropped q : 1 <= q <= (13#4) ->
  rate dropped (q - offset dropped) < 80*q*q.
Proof.
  intros [lo hi]. assert (cap : 0 <= q*((13#4)-q)) by (apply Qmult_le_0_compat; lra).
  destruct dropped; cbn [rate offset]; unfold growth; nra.
Qed.

Theorem switch a b c t : a <= radius false c t -> b <= a+1 ->
  b <= radius true (credit c t) 0.
Proof. unfold radius. setoid_replace (credit (credit c t) 0) with (credit c t)
    by (unfold credit; ring). cbn [offset]. lra. Qed.

Theorem values : radius false (4#9) (1#2048) == (218#467) /\
  radius true (4#9) (3#2048) == (775#377) /\ radius true (2#5) (1#1024) == (217#103) /\
  (4#13) <= credit (2#5) (1#1024).
Proof. repeat split; discriminate || reflexivity. Qed.
