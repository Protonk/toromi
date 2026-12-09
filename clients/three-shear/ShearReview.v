From Stdlib Require Import List ZArith QArith Qcanon.
From Toromi Require Import Fourier Sparse ThreeShear.
From Toromi.Client Require Import ShearData.
Import ListNotations.
Open Scope Qc_scope.
Local Definition eqb {A} (dec : forall x y : A, {x=y}+{x<>y}) (x y : A) :=
  if dec x y then true else false.
Local Lemma eqb_sound {A} dec (x y : A) : eqb dec x y = true -> x=y.
Proof. unfold eqb. destruct dec; congruence. Qed.
Local Ltac calculate := repeat apply conj;
  first [apply (eqb_sound (list_eq_dec mode_dec)) | apply (eqb_sound vec_dec) |
         apply (eqb_sound (list_eq_dec Qc_eq_dec)) | apply (eqb_sound Qc_eq_dec) | idtac];
  vm_compute; first [reflexivity | discriminate | fail 1 "false three-shear certificate obligation"].

Theorem control_jets : control_input = input 1 /\ first 1 control_input = control_j1 /\
  second 1 control_input control_j1 = control_j2.
Proof. calculate. Qed.
Theorem doubled_jets : doubled_input = input 2 /\ first 1 doubled_input = doubled_j1 /\
  second 1 doubled_input doubled_j1 = doubled_j2.
Proof. calculate. Qed.

Definition reads m a d e left right total deriv taylor amplitude :=
  let k := target m in
  eqb vec_dec (coeff a k) vzero && eqb vec_dec (coeff d k) vzero &&
  eqb vec_dec (coeff (raw d a) k) left && eqb vec_dec (coeff (raw a d) k) right &&
  eqb vec_dec (vadd left right) total && eqb vec_dec (leray k total) deriv &&
  eqb vec_dec (coeff e k) deriv && eqb vec_dec (coeff (scale half e) k) taylor &&
  eqb vec_dec (cosine taylor) amplitude.
Local Definition q (n : Z) (d : positive) := Q2Qc (n#d).
Theorem control_receiver : reads 1 control_input control_j1 control_j2 control_raw_left
    control_raw_right control_raw control_derivative control_quadratic control_cosine_quadratic = true /\
    control_raw = realVec (q (-1) 4) (q (-1) 4) (q (-1) 4) /\ control_derivative = vzero.
Proof. calculate. Qed.
Theorem doubled_receiver : reads 2 doubled_input doubled_j1 doubled_j2 doubled_raw_left
    doubled_raw_right doubled_raw doubled_derivative doubled_quadratic doubled_cosine_quadratic = true /\
    doubled_raw = realVec (q (-1) 2) (q (-1) 2) (q (-1) 4) /\
    doubled_derivative = realVec (q (-1) 4) (q (-1) 4) (q 1 4) /\
    doubled_quadratic = realVec (q (-1) 8) (q (-1) 8) (q 1 8) /\
    doubled_cosine_quadratic = realVec (q (-1) 4) (q (-1) 4) (q 1 4).
Proof. calculate. Qed.

Definition halfJet := scale half doubled_j2.
Theorem polynomial_receiver t :
  re (vz (coeff (polynomial doubled_input doubled_j1 halfJet t) (target 2))) = t*t*q 1 8.
Proof. rewrite polynomial_read.
  assert (h0 : re (vz (coeff doubled_input (target 2))) = 0) by calculate.
  assert (h1 : re (vz (coeff doubled_j1 (target 2))) = 0) by calculate.
  assert (h2 : re (vz (coeff halfJet (target 2))) = q 1 8) by calculate.
  rewrite h0,h1,h2. ring. Qed.
Theorem trial_admissible : forallb (fun a => realb a && solenoidalb a && meanZerob a)
    [doubled_input;doubled_j1;halfJet] = true.
Proof. calculate. Qed.
Definition defect := residual doubled_input doubled_j1 halfJet.
Theorem residual_zero : defect 0 = rho0 /\ rho0 = [] /\ defect 1 = rho1 /\ rho1 = [].
Proof. calculate. Qed.
Theorem residual_two : defect 2 = rho2. Proof. calculate. Qed.
Theorem residual_three : defect 3 = rho3. Proof. calculate. Qed.
Theorem residual_four : defect 4 = rho4. Proof. calculate. Qed.

Local Definition sum := fold_right Qcplus 0.
Theorem norm_sums : map gradSum [doubled_input;doubled_j1;halfJet] = gradient_sums /\
    map residualSum [rho0;rho1;rho2;rho3;rho4] = residual_sums /\
    sum gradient_sums <= g /\ sum residual_sums <= r /\ weightedSum doubled_input = initial_weighted_sum /\
    initial_weighted_sum = ofZ 8.
Proof. calculate. Qed.
Theorem lifespan_budget : 0 < Tloc /\ q 1 128 * q 1 128 = Tloc /\
    initial_weighted_sum + ofZ 2*q 1 128*ofZ 16*ofZ 16 <= ofZ 16 /\
    ofZ 2*q 1 128*(ofZ 16+ofZ 16) <= half.
Proof. calculate. Qed.
Theorem interval_budget : 0 < g /\ 0 < r /\ 0 < tau /\ tau <= 1 /\ ofZ 2*tau <= Tloc /\
    ofZ 2*g*tau <= 1 /\ ofZ 32*r*tau <= ofZ 3.
Proof. calculate. Qed.
Theorem receiver_margin : cubic_error_factor = ofZ 2*r/ofZ 3 /\ receiver_lower_factor = q 1 16 /\
    0 < receiver_lower_factor /\
    cubic_error_factor*tau <= re (vz doubled_quadratic) - receiver_lower_factor.
Proof. calculate. Qed.
Theorem interval_values : g = ofZ 107 /\ r = ofZ 632 /\ Tloc = q 1 16384 /\ tau = q 1 32768.
Proof. calculate. Qed.

From Stdlib Require Import ConstructiveCauchyReals ConstructiveCauchyRealsMult.
From Toromi Require Import Receiver.
Open Scope CReal_scope.
Theorem real_receiver_from_certificate (t y : CReal) :
  0 <= t -> t <= inject_Q tau ->
  inject_Q (re (vz doubled_quadratic))*(t*t) - inject_Q cubic_error_factor*t*(t*t) <= y ->
  inject_Q receiver_lower_factor*(t*t) <= y.
Proof.
  destruct interval_values as [_ [hr [_ htau]]].
  destruct receiver_margin as [hc [hl _]]. rewrite hc,hl,hr,htau.
  exact (receiver_real t y).
Qed.
