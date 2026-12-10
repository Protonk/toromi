From Stdlib Require Import List Bool ZArith QArith Qcanon Lia.
From Toromi Require Import Fourier Algebra Energy Admissible PhasePair Sparse ThreeShear Collision ProducedMode.
Import ListNotations.
Open Scope Qc_scope.

Definition C0 := ThreeShear.input 2.
Definition C1 := first 1 C0.
Definition C2 := scale half (second 1 C0 C1).
Definition driver2 := merge (laplacian 1 C2) (merge (B C0 C2) (merge (B C1 C1) (B C2 C0))).
Definition C3 := scale (q 1 3) driver2.
Definition jet (i : nat) : poly :=
  match i with O => C0 | 1%nat => C1 | 2%nat => C2 | 3%nat => C3 | _ => [] end.
Definition reference t :=
  merge C0 (merge (scale t C1) (merge (scale (t*t) C2) (scale (t*t*t) C3))).
Definition ordered i j := B (jet i) (jet j).
Definition layer (n : nat) : poly :=
  match n with
  | O => ordered 0%nat 0%nat
  | 1%nat => merge (ordered 0%nat 1%nat) (ordered 1%nat 0%nat)
  | 2%nat => merge (ordered 0%nat 2%nat) (merge (ordered 1%nat 1%nat) (ordered 2%nat 0%nat))
  | 3%nat => merge (ordered 0%nat 3%nat) (merge (ordered 1%nat 2%nat)
    (merge (ordered 2%nat 1%nat) (ordered 3%nat 0%nat)))
  | 4%nat => merge (ordered 1%nat 3%nat) (merge (ordered 2%nat 2%nat) (ordered 3%nat 1%nat))
  | 5%nat => merge (ordered 2%nat 3%nat) (ordered 3%nat 2%nat)
  | 6%nat => ordered 3%nat 3%nat
  | _ => []
  end.
Definition residual (n : nat) : poly :=
  match n with
  | O => merge C1 (scale (-(1%Qc)) (merge (laplacian 1 C0) (layer 0%nat)))
  | 1%nat => merge (scale (ofZ 2) C2) (scale (-(1%Qc)) (merge (laplacian 1 C1) (layer 1%nat)))
  | 2%nat => merge (scale (ofZ 3) C3) (scale (-(1%Qc)) (merge (laplacian 1 C2) (layer 2%nat)))
  | 3%nat => scale (-(1%Qc)) (merge (laplacian 1 C3) (layer 3%nat))
  | 4%nat => scale (-(1%Qc)) (layer 4%nat)
  | 5%nat => scale (-(1%Qc)) (layer 5%nat)
  | 6%nat => scale (-(1%Qc)) (layer 6%nat)
  | _ => []
  end.
Definition key := K 2 2 2.
Definition competing := K 2 1 2.
Definition read v := re (vy v)-re (vz v).
Definition readB a b := read (leray key (coeff (convolution advect a b) key)).
Theorem readB_spec a b : readB a b = read (coeff (B a b) key).
Proof. unfold readB. now rewrite at_B. Qed.
Definition expected (i j : nat) : Qc :=
  match i,j with
  | 0%nat,3%nat => q 4 27
  | 1%nat,2%nat => q 1 16 | 1%nat,3%nat => q (-289) 432
  | 2%nat,1%nat => q (-1) 16 | 2%nat,2%nat => q 3 16 | 2%nat,3%nat => q 653 1728
  | 3%nat,0%nat => q 11 216 | 3%nat,1%nat => q 35 108 | 3%nat,2%nat => q (-4301) 3456
  | 3%nat,3%nat => q 7 4 | _,_ => 0
  end.
Definition pair label k := if wave_dec k label then true else
  if wave_dec k (kneg label) then true else false.
Definition keepPair label := galerkin (pair label).
Definition omitPair label := galerkin (fun k => negb (pair label k)).
Definition tagged label a b := readB (keepPair label a) b + readB (omitPair label a) (keepPair label b).
Definition cubicSum (f : poly -> poly -> Qc) := f C0 C3 + f C1 C2 + f C2 C1 + f C3 C0.
Definition ellReading := cubicSum (tagged ProducedMode.outputKey).
Definition competitorReading := cubicSum (fun a b => tagged competing
  (omitPair ProducedMode.outputKey a) (omitPair ProducedMode.outputKey b)).
Definition remainingReading := cubicSum (fun a b => readB
  (omitPair competing (omitPair ProducedMode.outputKey a))
  (omitPair competing (omitPair ProducedMode.outputKey b))).
Definition horizon := tau+tau*tau*tau.

Local Ltac calculate :=
  repeat apply conj; first [apply (decision_true (Qc_eq_dec _ _)) | idtac];
  vm_compute; first [reflexivity | discriminate].

Theorem c3_legal : realb C3 = true /\ solenoidalb C3 = true /\ meanZerob C3 = true.
Proof. calculate. Qed.
Theorem support_counts : map (@length mode) [C0;C1;C2;C3] = [6;18;38;74]%nat.
Proof. calculate. Qed.
Theorem gradient_rows : majorant 1 C0 = ofZ 4 /\ majorant 1 C1 = ofZ 21 /\
  majorant 1 C2 = q 163 2 /\ majorant 1 C3 = q 4697 18.
Proof. calculate. Qed.
Theorem mass_rows : majorant 0 C1 = ofZ 10 /\ majorant 0 C2 = ofZ 29 /\ majorant 0 C3 = q 4171 54.
Proof. calculate. Qed.
Theorem residual_zero : residual 0 = [] /\ residual 1 = [] /\ residual 2 = [].
Proof. calculate. Qed.
Theorem rate_rows (i j : nat) (hi : (i < 4)%nat) (hj : (j < 4)%nat) :
  read (coeff (ordered i j) key) = expected i j.
Proof.
  unfold ordered. rewrite <- readB_spec.
  destruct i as [|[|[|[|i]]]]; try lia; destruct j as [|[|[|[|j]]]]; try lia; calculate.
Qed.
Theorem cubic_routes : ellReading = q 31 216 /\ competitorReading = q 1 18 /\ remainingReading = 0 /\
  cubicSum readB = ellReading+competitorReading+remainingReading.
Proof. calculate. Qed.
Theorem horizon_budget : hsq 0 C0 = q 3 2 /\ q 3 2 <= q 123 100*q 123 100 /\
  q 123 100 + ofZ 10*horizon + ofZ 29*horizon*horizon + ofZ 78*horizon*horizon*horizon <= q 5 4 /\
  ofZ 4 + ofZ 21*horizon + q 163 2*horizon*horizon + ofZ 261*horizon*horizon*horizon <= ofZ 5 /\
  ofZ 781 + ofZ 631*horizon + ofZ 1064*horizon*horizon + ofZ 1306*horizon*horizon*horizon <= ofZ 782.
Proof. calculate. Qed.

Theorem residual_counts : map (fun n => length (residual n)) [3;4;5;6]%nat = [146;250;388;556]%nat.
Proof. calculate. Qed.
Theorem residual_bounds : majorant 0 (residual 3) <= ofZ 781 /\ majorant 0 (residual 4) <= ofZ 631 /\
  majorant 0 (residual 5) <= ofZ 1064 /\ majorant 0 (residual 6) <= ofZ 1306.
Proof. calculate. Qed.

Theorem empty_receiver : coeff C0 key = vzero /\ coeff C1 key = vzero /\
  coeff C2 key = vzero /\ coeff C3 key = vzero.
Proof. repeat apply conj; apply (decision_true (vec_dec _ _)); vm_compute; reflexivity. Qed.

Definition axis := K 1 0 0.
Theorem axis_rows : re (vy (coeff C0 axis)) = q 1 2 /\ re (vy (coeff C1 axis)) = q (-1) 2 /\
  re (vy (coeff C2 axis)) = q 1 8 /\ re (vy (coeff C3 axis)) = q 17 24.
Proof. calculate. Qed.

Definition expectedDegree (n : nat) : Qc :=
  match n with
  | 3%nat => q 43 216 | 4%nat => q (-17) 108 | 5%nat => q (-2995) 3456 | 6%nat => q 7 4
  | _ => 0
  end.

Definition degrees := [0;1;2;3;4;5;6]%nat.
Definition rateCoefficients := map (fun n => read (coeff (layer n) key)) degrees.

Theorem rate_coefficients : rateCoefficients =
    [0; 0; 0; q 43 216; q (-17) 108; q (-2995) 3456; q 7 4].
Proof. apply (decision_true (list_eq_dec Qc_eq_dec _ _)); vm_compute; reflexivity. Qed.

Theorem rate_layers (n : nat) (hn : (n < 7)%nat) :
  read (coeff (layer n) key) = expectedDegree n.
Proof.
  pose proof (f_equal (fun xs => nth n xs 0) rate_coefficients) as H.
  destruct n as [|[|[|[|[|[|[|n]]]]]]]; try lia; exact H.
Qed.

Definition ratePolynomial (t : Qc) := fold_right (fun x rest => x + t*rest) 0 rateCoefficients.
Theorem rate_polynomial (t : Qc) : ratePolynomial t =
  q 43 216*t*t*t - q 17 108*t*t*t*t - q 2995 3456*t*t*t*t*t + q 7 4*t*t*t*t*t*t.
Proof. unfold ratePolynomial. rewrite rate_coefficients. cbn [fold_right].
  change (q (-17) 108) with (-(q 17 108)). change (q (-2995) 3456) with (-(q 2995 3456)).
  ring.
Qed.
