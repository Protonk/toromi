From Stdlib Require Import QArith ConstructiveCauchyReals ConstructiveCauchyRealsMult.
Open Scope CReal_scope.

(* Physical time and the observed value may be arbitrary constructive reals.
The cubic majorant and the unit-norm receiver supply the one-sided premise. *)
Theorem receiver_real (t y : CReal) :
  0 <= t -> t <= inject_Q (1#32768) ->
  inject_Q (1#8)*(t*t) - inject_Q (1264#3)*t*(t*t) <= y ->
  inject_Q (1#16)*(t*t) <= y.
Proof.
  intros ht htime hread.
  assert (slope : inject_Q (1264#3)*t <= inject_Q (1#16)).
  { eapply CReal_le_trans.
    - apply CReal_mult_le_compat_l; [apply inject_Q_le; discriminate | exact htime].
    - rewrite <-inject_Q_mult. apply inject_Q_le. discriminate. }
  assert (gap : inject_Q (1#16) <= inject_Q (1#8) - inject_Q (1264#3)*t).
  { apply (CReal_plus_le_reg_r (inject_Q (1264#3)*t)).
    setoid_replace ((inject_Q (1#8) - inject_Q (1264#3)*t) + inject_Q (1264#3)*t)
      with (inject_Q (1#8)) by ring.
    eapply CReal_le_trans; [apply CReal_plus_le_compat_l; exact slope|].
    rewrite <-inject_Q_plus. apply inject_Q_le. discriminate. }
  eapply CReal_le_trans; [|exact hread].
  setoid_replace (inject_Q (1#8)*(t*t)-inject_Q (1264#3)*t*(t*t))
    with ((inject_Q (1#8)-inject_Q (1264#3)*t)*(t*t)) by ring.
  apply CReal_mult_le_compat_r; [now apply CReal_mult_le_0_compat|exact gap].
Qed.

Theorem positive_reading (t y : CReal) :
  0 < t -> inject_Q (1#16)*(t*t) <= y -> 0 < y.
Proof. intros ht hy. eapply CReal_lt_le_trans; [| exact hy].
  apply CReal_mult_lt_0_compat; [apply inject_Q_lt; reflexivity | now apply CReal_mult_lt_0_compat].
Qed.

(* Deduce the rate lower bound from the supplied one-sided discrepancy estimate. *)
Theorem cubic_rate_real (t actual : CReal) :
  0 <= t -> t <= inject_Q (let tau := (1#32768)%Q in (tau+tau*tau*tau)%Q) ->
  inject_Q (3#16)*(t*t*t) - inject_Q 5083*(t*t*t*t) <= actual ->
  inject_Q (1#32)*(t*t*t) <= actual.
Proof.
  intros ht htime hread.
  assert (slope : inject_Q 5083*t <= inject_Q (5#32)).
  { eapply CReal_le_trans.
    - apply CReal_mult_le_compat_l; [apply inject_Q_le; discriminate | exact htime].
    - rewrite <-inject_Q_mult. apply inject_Q_le. discriminate. }
  assert (gap : inject_Q (1#32) <= inject_Q (3#16) - inject_Q 5083*t).
  { apply (CReal_plus_le_reg_r (inject_Q 5083*t)).
    setoid_replace ((inject_Q (3#16) - inject_Q 5083*t) + inject_Q 5083*t)
      with (inject_Q (3#16)) by ring.
    eapply CReal_le_trans; [apply CReal_plus_le_compat_l; exact slope|].
    rewrite <-inject_Q_plus. apply inject_Q_le. discriminate. }
  eapply CReal_le_trans; [|exact hread].
  setoid_replace (inject_Q (3#16)*(t*t*t) - inject_Q 5083*(t*t*t*t))
    with ((inject_Q (3#16) - inject_Q 5083*t)*(t*t*t)) by ring.
  apply CReal_mult_le_compat_r; [|exact gap].
  apply CReal_mult_le_0_compat; [now apply CReal_mult_le_0_compat|exact ht].
Qed.
