(** Regression tests for reducing computations that use well-founded recursion. *)
From Coq Require Import ZArith List Arith.
Require Import Coqlib Iteration Intv Parmov AST Globalenvs Memory CminorSel.
Import ListNotations.
Open Scope Z_scope.

Example down_nonempty:
  CountedLoop.down (fun _ (n: nat) => S n) 1 0 O = 1%nat.
Proof. reflexivity. Qed.

Example down_empty:
  CountedLoop.down (fun _ (n: nat) => S n) 0 0 O = O.
Proof. reflexivity. Qed.

Example down_reversed:
  CountedLoop.down (fun _ (n: nat) => S n) 0 1 O = O.
Proof. reflexivity. Qed.

Example positive_rec_computes:
  Coqlib.positive_rec nat 0%nat (fun _ n => S n) 2%positive = 1%nat.
Proof. reflexivity. Qed.

Example interval_forall_success:
  (if Intv.forall_dec (fun x => x < 1) (fun x => ~ x < 1)
       (fun x => zlt x 1) (0, 1) then true else false) = true.
Proof. reflexivity. Qed.

Example interval_forall_failure:
  (if Intv.forall_dec (fun x => x < 1) (fun x => ~ x < 1)
       (fun x => zlt x 1) (0, 2) then true else false) = false.
Proof. reflexivity. Qed.

Example parmove_one:
  @Parmov.parmove nat Nat.eq_dec (fun _ => 0%nat) [(1%nat, 2%nat)] = [(1%nat, 2%nat)].
Proof. reflexivity. Qed.

Example parmove_cycle:
  @Parmov.parmove nat Nat.eq_dec (fun _ => 0%nat) [(1%nat, 2%nat); (2%nat, 1%nat)] =
    [(1%nat, 0%nat); (2%nat, 1%nat); (0%nat, 2%nat)].
Proof. reflexivity. Qed.

Example bind_exprs_one:
  match CminorSel.bind_exprs (CminorSel.Econs (CminorSel.Eletvar 0) CminorSel.Enil)
          (fun _ => CminorSel.Eletvar 0) with
  | CminorSel.Elet _ _ => true | _ => false
  end = true.
Proof. reflexivity. Qed.

Example bind_exprs_two:
  match CminorSel.bind_exprs
          (CminorSel.Econs (CminorSel.Eletvar 0)
            (CminorSel.Econs (CminorSel.Eletvar 0) CminorSel.Enil))
          (fun _ => CminorSel.Eletvar 0) with
  | CminorSel.Elet _ (CminorSel.Elet _ _) => true | _ => false
  end = true.
Proof. reflexivity. Qed.

Definition one_byte_global : AST.globvar unit :=
  {| AST.gvar_info := tt; AST.gvar_init := [AST.Init_space 1];
     AST.gvar_readonly := false; AST.gvar_volatile := false |}.
Definition one_byte_program : AST.program unit unit :=
  AST.mkprogram [(1%positive, AST.Gvar one_byte_global)] [1%positive] 1%positive.

Example init_one_byte_global:
  match Globalenvs.Genv.init_mem one_byte_program with
  | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.

Definition four_byte_global : AST.globvar unit :=
  {| AST.gvar_info := tt; AST.gvar_init := [AST.Init_space 4];
     AST.gvar_readonly := false; AST.gvar_volatile := false |}.
Definition four_byte_program : AST.program unit unit :=
  AST.mkprogram [(1%positive, AST.Gvar four_byte_global)] [1%positive] 1%positive.

Example init_four_byte_global:
  match Globalenvs.Genv.init_mem four_byte_program with
  | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
