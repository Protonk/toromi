From Stdlib Require Import QArith Lqa.
Open Scope Q_scope.

Definition growth d3 d4 eta r := -r + (96*d3+64*d4)*r + 96*r*r + eta.
Definition firstRadius t := (1#4)+512*t.
Definition secondRadius t := (3#2)+1024*t.
Definition commonRadius t := 32+393216*t.
Theorem first_budget t : 0 <= t <= (1#1024) -> growth 2 3 5 (firstRadius t) < 512.
Proof. intro h. assert (v : 0 <= firstRadius t <= 1) by (unfold firstRadius; lra).
  assert (h2 : 0 <= (1-firstRadius t)*(1+firstRadius t)) by (apply Qmult_le_0_compat; lra).
  unfold growth; nra. Qed.
Theorem second_budget t : 0 <= t <= (1#1024) -> growth 1 1 1 (secondRadius t) < 1024.
Proof. intro h. assert (v : 0 <= secondRadius t <= (5#2)) by (unfold secondRadius; lra).
  assert (h2 : 0 <= ((5#2)-secondRadius t)*((5#2)+secondRadius t)) by (apply Qmult_le_0_compat; lra).
  unfold growth; nra. Qed.
Theorem common_budget t : 0 <= t <= (1#12288) -> growth 0 0 0 (commonRadius t) < 393216.
Proof. intro h. assert (v : 32 <= commonRadius t <= 64) by (unfold commonRadius; lra).
  assert (h2 : 0 <= (64-commonRadius t)*(64+commonRadius t)) by (apply Qmult_le_0_compat; lra).
  unfold growth; nra. Qed.
Theorem switch_values :
  firstRadius (1#2048)+1 == secondRadius 0 /\ (1#2048)+(1#1024) == (3#2048) /\
  secondRadius (1#1024) == (5#2).
Proof. repeat split; reflexivity. Qed.

Definition elapsed ell dt := ell*ell*dt.
Theorem physical_clock t ell a b :
  (t+ell*ell*b)-(t+ell*ell*a) == elapsed ell (b-a).
Proof. unfold elapsed; ring. Qed.
Fixpoint scale (n : nat) : Q := match n with O => 1 | S j => (1#2)*scale j end.
Fixpoint clock (n : nat) : Q :=
  match n with O => 0 | S j => clock j + elapsed (scale j) 1 end.
Theorem clock_prefix n : clock n == (4#3)*(1-scale n*scale n).
Proof. induction n; cbn [clock scale elapsed]; [reflexivity|].
  setoid_rewrite IHn. unfold elapsed. ring. Qed.
