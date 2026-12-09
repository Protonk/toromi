From Stdlib Require Import List Bool ZArith QArith Qcanon.
From Toromi Require Import Fourier Algebra PhasePair Sparse ThreeShear Collision ProducedMode.
Import ListNotations.
Open Scope Qc_scope.

Definition a := ThreeShear.input 2.
Definition j := first 1 a.
Definition h := scale half (second 1 a j).
Local Ltac calculate := repeat apply conj;
  first [apply (decision_true (vec_dec _ _)) | apply (decision_true (Qc_eq_dec _ _)) | idtac];
  vm_compute; first [reflexivity | discriminate].

Theorem rows : readB a a = 0 /\ readB a j = 0 /\ readB a h = q 1 4 /\
    readB j a = 0 /\ readB j j = q (-1) 8 /\ readB j h = 0 /\
    readB h a = q 1 16 /\ readB h j = q 9 16 /\ readB h h = q (-147) 128.
Proof. calculate. Qed.

Theorem quadratic_split : readB a (pairPart h) = q 1 4 /\ readB (pairPart h) a = q (-1) 16 /\
    readB a (remainder h) = 0 /\ readB j j = q (-1) 8 /\ readB (remainder h) a = q 1 8 /\
    pairPart a = [] /\ pairPart j = [].
Proof. calculate. Qed.

Definition collected (t : Qc) :=
  readB a a + t*(readB a j+readB j a) +
  t*t*(readB a h+readB j j+readB h a) + t*t*t*(readB j h+readB h j) + t*t*t*t*readB h h.
Theorem polynomial t : collected t = q 3 16*t*t+q 9 16*t*t*t-q 147 128*t*t*t*t.
Proof.
  destruct rows as [aa [aj [ah [ja [jj [jh [ha [hj hh]]]]]]]].
  unfold collected. rewrite aa, aj, ah, ja, jj, jh, ha, hj, hh.
  replace (q 1 4 + q (-1) 8 + q 1 16) with (q 3 16) by calculate.
  replace (q (-147) 128) with (-(q 147 128)) by calculate. ring.
Qed.

Theorem reference_data : coeff a outputKey = vzero /\ coeff j outputKey = vzero /\
    coeff h outputKey = vzero /\ hsq 0 a = q 3 2 /\
    majorant 0 j = ofZ 10 /\ majorant 0 h = ofZ 29 /\
    majorant 1 j = ofZ 21 /\ majorant 1 h = q 163 2 /\
    forallb (fun p => forallb (fun m => Z.ltb 0 (length1 (key m))) p) [a;j;h] = true.
Proof. calculate. Qed.

Definition d := tau*tau*tau.
Definition baseline := d/ofZ 192.
Definition n := K 2 2 2.
Definition thirdRead v := re (vy v)-re (vz v).
Definition thirdB a b := thirdRead (leray n (coeff (convolution advect a b) n)).
Theorem thirdB_spec u v : thirdB u v = thirdRead (coeff (B u v) n).
Proof. unfold thirdB. now rewrite at_B. Qed.

Definition pair (positive : bool) :=
  let z := if positive then ofZ 60*d else -(ofZ 60*d) in
  let y := z+baseline in let v := V (C 0 (-(ofZ 2)*(y+z))) (C 0 y) (C 0 z) in
  [M outputKey v;M (kneg outputKey) (vconj v)].
Definition candidate b := merge (pair b) reference.
Definition background := (1-tau/ofZ 2)*(1-tau/ofZ 2)/ofZ 2.
Definition oldRate := q 3 16*tau*tau*tau*tau.

Theorem third_reference : thirdB reference reference = oldRate /\
    coeff reference (K 1 0 0) = V czero (C background 0) czero /\
    coeff reference (K 3 4 4) = vzero.
Proof. calculate. Qed.

Theorem third_routes b :
    thirdB (pair b) reference = background*im (vx (coeff (pair b) outputKey)) /\
    thirdB reference (pair b) = ofZ 2*background*baseline /\ thirdB (pair b) (pair b) = 0 /\
    thirdB (candidate b) (candidate b) = oldRate-ofZ 4*background*im (vz (coeff (pair b) outputKey)) /\
    read (coeff (candidate b) outputKey) = baseline.
Proof. destruct b; calculate. Qed.

Theorem third_opposed : thirdB (candidate true) (candidate true)/d = q (-64422540303) 536870912 /\
    thirdB (candidate false) (candidate false)/d = q 64422546447 536870912.
Proof. calculate. Qed.

Definition vertical v := (ofZ 2*im (vx v)+ofZ 4*im (vy v)-ofZ 5*im (vz v))/ofZ 9.
Definition verticalB u v := vertical (leray outputKey (coeff (convolution advect u v) outputKey)).
Theorem verticalB_spec u v : verticalB u v = vertical (coeff (B u v) outputKey).
Proof. unfold verticalB. now rewrite at_B. Qed.

Theorem vertical_rows : verticalB a a = 0 /\ verticalB a j = 0 /\ verticalB a h = q 5 24 /\
    verticalB j a = 0 /\ verticalB j j = q (-1) 72 /\ verticalB j h = q (-25) 72 /\
    verticalB h a = q 1 48 /\ verticalB h j = q 31 144 /\ verticalB h h = q (-91) 1152.
Proof. calculate. Qed.

Theorem witness_bounds b : realb (candidate b) = true /\ solenoidalb (candidate b) = true /\
    meanZerob (candidate b) = true /\ hsq 0 (pair b) <= epsilon*epsilon /\
    hsq 0 (candidate b) <= q 3 2 /\ majorant 1 (candidate b) <= ofZ 5 /\
    hsq 0 (constantResidual (candidate b)) <= ofZ 16.
Proof. destruct b; calculate. Qed.
