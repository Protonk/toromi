From Stdlib Require Import List Bool ZArith Qcanon.
From Toromi Require Import Fourier Algebra Energy Admissible.
Import ListNotations.
Open Scope Qc_scope.

Definition before p q :=
  if Z.eqb (kx p) (kx q) then
    if Z.eqb (ky p) (ky q) then Z.ltb (kz p) (kz q) else Z.ltb (ky p) (ky q)
  else Z.ltb (kx p) (kx q).

Definition keep m (tail : poly) := if vec_dec (value m) vzero then tail else m :: tail.

Fixpoint mergeStep m (ms : poly) (next : poly -> poly) (b : poly) : poly :=
  match b with
  | [] => m :: ms
  | n :: ns =>
    if wave_dec (key m) (key n) then keep (M (key m) (vadd (value m) (value n))) (next ns)
    else if before (key m) (key n) then m :: next (n :: ns)
    else n :: mergeStep m ms next ns
  end.

Fixpoint merge (a b : poly) : poly :=
  match a with [] => b | m :: ms => mergeStep m ms (merge ms) b end.
Definition sparse (a : poly) : poly := fold_right keep [] a.
Definition scale t (a : poly) := map (fun m => M (key m) (vscale t (value m))) a.
Fixpoint raw (a b : poly) : poly :=
  match a with [] => [] | p :: ps =>
    merge (sparse (map (fun q => M (kadd (key p) (key q)) (advect p q)) b)) (raw ps b)
  end.
Definition B a b := sparse (project (raw a b)).

Lemma at_keep m s k : coeff (keep m s) k = coeff (m :: s) k.
Proof. unfold keep. destruct vec_dec as [h|h]; auto. cbn [coeff]; destruct wave_dec; auto. now rewrite h,zero_plus. Qed.
Local Lemma assoc a b c : vadd (vadd a b) c = vadd a (vadd b c).
Proof. coordinates. Qed.
Local Lemma swap a b c : vadd a (vadd b c) = vadd b (vadd a c).
Proof. coordinates. Qed.
Theorem at_merge a b k : coeff (merge a b) k = vadd (coeff a k) (coeff b k).
Proof.
  revert b. induction a as [|m ms IH]; intro b.
  - symmetry. apply zero_plus.
  - change (coeff (mergeStep m ms (merge ms) b) k = vadd (coeff (m :: ms) k) (coeff b k)).
    induction b as [|n ns inner]; [symmetry; apply plus_zero|].
    cbn [mergeStep]. destruct wave_dec as [eq|ne].
    + rewrite at_keep. cbn [coeff key value]. rewrite IH,eq.
      destruct wave_dec; try reflexivity; coordinates.
    + destruct before.
      * cbn [coeff]. rewrite IH. cbn [coeff]. destruct wave_dec; try reflexivity; coordinates.
      * cbn [coeff]. rewrite inner. cbn [coeff].
        destruct (wave_dec (key m) k), (wave_dec (key n) k); auto using swap.
Qed.
Theorem at_sparse a k : coeff (sparse a) k = coeff a k.
Proof. induction a as [|m ms IH]; auto. change (coeff (keep m (sparse ms)) k = coeff (m :: ms) k).
  rewrite at_keep. cbn [coeff]. now rewrite IH. Qed.
Theorem at_scale t a k : coeff (scale t a) k = vscale t (coeff a k).
Proof. induction a as [|m ms IH]; [cbn [scale map coeff]; coordinates|].
  cbn [scale map coeff key value]. fold (scale t ms). rewrite IH. destruct wave_dec; [coordinates|reflexivity].
Qed.
Theorem at_raw a b k : coeff (raw a b) k = coeff (convolution advect a b) k.
Proof. induction a as [|p ps IH]; auto. cbn [raw]. rewrite at_merge,at_sparse,IH.
  symmetry. apply coeff_add. Qed.
Theorem at_B a b k : coeff (B a b) k = leray k (coeff (convolution advect a b) k).
Proof. unfold B. now rewrite at_sparse,coeff_project,at_raw. Qed.
