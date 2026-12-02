(** Regression tests for value analysis of a stack-to-stack memcpy. *)
From Stdlib Require Import ZArith List.
Require Import AST Maps Integers Compopts ValueDomain ValueAnalysis RTL.
Import ListNotations.
Open Scope Z_scope.
Definition opts : Compopts.config :=
  Compopts.mkconfig (mktarget_config false)
    (fun _ => false) (fun _ => true) (fun _ => true) (fun _ => false)
    (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
    (fun _ => false) (fun _ => false) (fun _ => false).
Definition observed :=
  match @ValueAnalysis.transfer_builtin opts AE.top ValueAnalysis.mfunction_entry
        (PTree.empty _) (EF_memcpy 32 4)
        [BA_addrstack (Ptrofs.repr 32); BA_addrstack (Ptrofs.repr 0)] BR_none with
  | VA.State _ m => ZTree.get 31 (ab_contents (am_stack m))
  | VA.Bot => None
  end.
Example memcpy_computes : observed = None.
Proof. reflexivity. Qed.
Definition small_rtl : RTL.function :=
  RTL.mkfunction (mksignature [] Xvoid cc_default) [] 64
    (PTree.set 1%positive
      (Ibuiltin (EF_memcpy 32 4)
        [BA_addrstack (Ptrofs.repr 32); BA_addrstack (Ptrofs.repr 0)] BR_none 2%positive)
      (PTree.set 2%positive (Ireturn None) (PTree.empty _))) 1%positive.
Definition analyzed_stack :=
  match PMap.get 2%positive (@ValueAnalysis.analyze opts (PTree.empty _) small_rtl) with
  | VA.State _ m => match ZTree.get 31 (ab_contents (am_stack m)) with None => true | Some _ => false end
  | VA.Bot => false
  end.
Example memcpy_analysis_computes : analyzed_stack = true.
Proof. reflexivity. Qed.
