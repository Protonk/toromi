From Stdlib Require Import List Bool ZArith QArith Qcanon.
Import ListNotations.
Open Scope Qc_scope.

Record wave := K { kx : Z; ky : Z; kz : Z }.
Record gaussian := C { re : Qc; im : Qc }.
Record vec := V { vx : gaussian; vy : gaussian; vz : gaussian }.
Record mode := M { key : wave; value : vec }.
Definition poly := list mode.
Definition wave_dec (a b : wave) : {a=b}+{a<>b}.
Proof. decide equality; apply Z.eq_dec. Defined.
Definition c_dec (a b : gaussian) : {a=b}+{a<>b}.
Proof. decide equality; apply Qc_eq_dec. Defined.
Definition vec_dec (a b : vec) : {a=b}+{a<>b}.
Proof. decide equality; apply c_dec. Defined.
Definition mode_dec (a b : mode) : {a=b}+{a<>b}.
Proof. decide equality; [apply vec_dec | apply wave_dec]. Defined.

Definition kz0 := K 0 0 0.
Definition kadd p q := K (kx p+kx q) (ky p+ky q) (kz p+kz q).
Definition kneg k := K (-kx k) (-ky k) (-kz k).
Definition ofZ (n : Z) := Q2Qc (inject_Z n).
Definition ksq k := ofZ (kx k)*ofZ (kx k) + ofZ (ky k)*ofZ (ky k) + ofZ (kz k)*ofZ (kz k).
Definition czero := C 0 0.
Definition cadd a b := C (re a+re b) (im a+im b).
Definition cmul a b := C (re a*re b-im a*im b) (im a*re b+re a*im b).
Definition cscale t a := C (t*re a) (t*im a).
Definition conjugate a := C (re a) (-im a).
Definition abs2 a := re a*re a+im a*im a.
Definition vzero := V czero czero czero.
Definition vadd u v := V (cadd (vx u) (vx v)) (cadd (vy u) (vy v)) (cadd (vz u) (vz v)).
Definition vscale t v := V (cscale t (vx v)) (cscale t (vy v)) (cscale t (vz v)).
Definition vcmul a v := V (cmul a (vx v)) (cmul a (vy v)) (cmul a (vz v)).
Definition vconj v := V (conjugate (vx v)) (conjugate (vy v)) (conjugate (vz v)).
Definition norm2 v := abs2 (vx v)+abs2 (vy v)+abs2 (vz v).
Definition dotK k v := cadd (cadd (cscale (ofZ (kx k)) (vx v))
  (cscale (ofZ (ky k)) (vy v))) (cscale (ofZ (kz k)) (vz v)).
Definition dot u v := cadd (cadd (cmul (vx u) (vx v)) (cmul (vy u) (vy v))) (cmul (vz u) (vz v)).
Definition along k c := V (cscale (ofZ (kx k)) c) (cscale (ofZ (ky k)) c) (cscale (ofZ (kz k)) c).
Definition leray k v := if wave_dec k kz0 then v else vadd v (along k (cscale ((-(1%Qc))/ksq k) (dotK k v))).

Fixpoint coeff (u : poly) (k : wave) : vec :=
  match u with
  | [] => vzero
  | m :: ms => if wave_dec (key m) k then vadd (value m) (coeff ms k) else coeff ms k
  end.
Definition add (u v : poly) := u ++ v.
Inductive axis := X | Y | Zaxis.
Definition diff j (u : poly) := map (fun m =>
  let k := key m in let n := match j with X => kx k | Y => ky k | Zaxis => kz k end in
  M k (vcmul (C 0 (ofZ n)) (value m))) u.
Definition laplacian nu (u : poly) := map (fun m => M (key m) (vscale (-nu*ksq (key m)) (value m))) u.
Definition convolution (f : mode -> mode -> vec) (u v : poly) :=
  flat_map (fun p => map (fun q => M (kadd (key p) (key q)) (f p q)) v) u.
Definition advect p q := vcmul (cmul (C 0 (-(1%Qc))) (dotK (key q) (value p))) (value q).
Definition project (u : poly) := map (fun m => M (key m) (leray (key m) (value m))) u.
Definition nonlinear u := project (convolution advect u u).
Definition keys (u : poly) := rev (nodup wave_dec (rev (flat_map (fun m => [key m; kneg (key m)]) u))).
Definition compact u := filter (fun m => if vec_dec (value m) vzero then false else true)
  (map (fun k => M k (coeff u k)) (keys u)).
Definition rhsRaw nu u := add (laplacian nu u) (nonlinear u).
Definition rhs nu u := compact (rhsRaw nu u).
Definition galerkin (keep : wave -> bool) (u : poly) := filter (fun m => keep (key m)) u.
Definition realb u := forallb (fun k => if vec_dec (coeff u (kneg k)) (vconj (coeff u k)) then true else false) (keys u).
Definition solenoidalb u := forallb (fun k => if c_dec (dotK k (coeff u k)) czero then true else false) (keys u).
Definition meanZerob u := if vec_dec (coeff u kz0) vzero then true else false.
Definition total {A} (l : list A) (f : A -> Qc) := fold_right (fun a s => f a+s) 0 l.
Definition energyAt u k := norm2 (coeff u k) / (ofZ 2).
Definition spectrum u := map (fun m => (key m, norm2 (value m)/ofZ 2)) (compact u).
Definition energy u := total (keys u) (energyAt u).
Definition dissipation u := total (keys u) (fun k => ksq k*norm2 (coeff u k)).
Definition energyRate u a := total (keys u) (fun k => re (dot (vconj (coeff u k)) (coeff a k))).
