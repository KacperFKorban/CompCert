(** Regression tests for computing counted loops with opaque accessibility proofs. *)
From Coq Require Import ZArith.
Require Import Iteration ValueDomain Maps.

Open Scope Z_scope.

Example up_counts_steps:
  CountedLoop.up (fun _ (n: nat) => S n) 25 32 O = 7%nat.
Proof. reflexivity. Qed.

Example up_empty_range:
  CountedLoop.up (fun _ (n: nat) => S n) 32 32 O = O.
Proof. reflexivity. Qed.

Example up_reversed_range:
  CountedLoop.up (fun _ (n: nat) => S n) 32 25 O = O.
Proof. reflexivity. Qed.

Example up_invalidates_before_stack_store:
  CountedLoop.up (inval_if 32) 25 32 (ZTree.empty acontent) = ZTree.empty acontent.
Proof. reflexivity. Qed.

Example up_removes_overlapping_entry:
  ZTree.get 31 (inval_before 32 25
    (ZTree.set 31 (ACval AST.Mint32 Vtop) (ZTree.empty acontent))) = None.
Proof. reflexivity. Qed.
