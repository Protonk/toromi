From Stdlib Require Import List Bool QArith Qcanon.
From Toromi Require Import Fourier PhasePair Records.
From Toromi.Client Require Import Certificate Inputs.
Import ListNotations.
Open Scope Qc_scope.

Theorem certificate_ok : accepts false minus = true /\ accepts true plus = true.
Proof. split; vm_compute; reflexivity. Qed.

Definition ask b (_ : unit) := selectedRate (input b) (rhs 1 (input b)).
Definition obs b := spectrum (input b).
Definition marked_dec (x y : list (wave * Qc) * bool) : {x=y}+{x<>y}.
Proof. decide equality; [apply Bool.bool_dec|apply list_eq_dec, row_dec]. Defined.
Theorem lookup_trial :
  lookup (list_eq_dec row_dec) Qc_eq_dec [false;true] obs ask (obs false) tt = ambiguous /\
  (forall b, lookup marked_dec Qc_eq_dec [false;true] (fun s => (obs s,s)) ask (obs b,b) tt =
    Records.value (if b then ofZ (-3) else ofZ 1)) /\
  lookup (list_eq_dec row_dec) Qc_eq_dec [false;true] obs ask [] tt = unattained.
Proof. split; [reflexivity|]. split; [intros []; vm_compute; f_equal; apply Qc_is_canon; reflexivity|reflexivity]. Qed.

Definition flipMachine : machine bool.
Proof. refine (@Build_machine bool [false;true] negb _); intros [] _; cbn; auto. Defined.
Definition unit_dec (x y : unit) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Theorem update_trial :
  updateTest unit_dec unit_dec flipMachine (fun _ => tt) (fun _ => tt) = true /\
  updateTest unit_dec Bool.bool_dec flipMachine (fun _ => tt) (fun b => b) = false.
Proof. split; reflexivity. Qed.

Theorem projection_trial :
  leray sumKey (V (C 1 0) czero czero) = V (C (Q2Qc (1#2)) 0) (C (Q2Qc ((-1)#2)) 0) czero /\
  advect (M ey (V (C 0 1) czero czero)) (M ex (V czero czero (C 1 0))) = V czero czero (C 1 0).
Proof. split; compute_eq vec_dec. Qed.
