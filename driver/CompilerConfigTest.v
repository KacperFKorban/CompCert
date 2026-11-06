(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

(** Executable checks for caller-supplied compiler configurations. *)

Require Import Coqlib Maps Errors AST Integers Op Registers.
Require Import Compopts Compiler ValueDomain.
Require RTL LTL Conventions1.

Local Open Scope string_scope.

(** Concrete options for the System V ABI, with optimizations disabled.
    The argument selects the abstract-value treatment of integer provenance. *)
Definition test_options (strict: bool) : Compopts.config :=
  {| Compopts.target := {| Compopts.win64 := false |};
     Compopts.optim_for_size := fun _ => false;
     Compopts.propagate_float_constants := fun _ => false;
     Compopts.generate_float_constants := fun _ => false;
     Compopts.va_strict := fun _ => strict;
     Compopts.optim_tailcalls := fun _ => false;
     Compopts.optim_constprop := fun _ => false;
     Compopts.optim_CSE := fun _ => false;
     Compopts.optim_redundancy := fun _ => false;
     Compopts.thumb := fun _ => false;
     Compopts.debug := fun _ => false;
     Compopts.symbol_is_relocatable := fun _ => false |}.

(** A complete executable configuration; the allocator is the only varying
    service.  Switch compilation is unused by the RTL fixture below. *)
Definition test_config (allocate: RTL.function -> res LTL.function)
    : Compiler.config :=
  {| Compiler.options := test_options false;
     Compiler.compile_switch := fun _ default _ => Switch.CTaction default;
     Compiler.regalloc := allocate;
     Compiler.enumerate_aux := fun _ _ => 3%positive :: 2%positive :: 1%positive :: nil;
     Compiler.if_conversion_heuristic := fun _ _ _ _ _ _ => false;
     Compiler.more_likely := fun _ _ _ => false;
     Compiler.inlining_heuristic := fun _ _ _ => false;
     Compiler.first_unused_ident := fun _ => 10%positive;
     Compiler.print_Clight := fun _ => tt;
     Compiler.print_Cminor := fun _ => tt;
     Compiler.print_RTL := fun _ _ => tt;
     Compiler.print_LTL := fun _ => tt;
     Compiler.print_Mach := fun _ => tt |}.

(** The fixture has one public function that returns the integer zero. *)
Definition test_rtl_function : RTL.function :=
  {| RTL.fn_sig := signature_main;
     RTL.fn_params := nil;
     RTL.fn_stacksize := 0;
     RTL.fn_code :=
       PTree.set 1%positive (RTL.Iop (Ointconst Int.zero) nil 1%positive 2%positive)
         (PTree.set 2%positive (RTL.Ireturn (Some 1%positive)) (PTree.empty _));
     RTL.fn_entrypoint := 1%positive |}.

(** Keep the function reachable through the program's public entry point. *)
Definition test_rtl_program : RTL.program :=
  {| prog_defs := (1%positive, Gfun (Internal test_rtl_function)) :: nil;
     prog_public := 1%positive :: nil;
     prog_main := 1%positive |}.

(** A candidate allocation only for this fixture's constant load and return.
    It keeps the renumbered CFG and adds the entry branch required by validation. *)
Definition test_allocation (f: RTL.function) : res LTL.function :=
  let code := PTree.map
    (fun _ i =>
      match i with
      | RTL.Iop (Ointconst n) nil _ s =>
          LTL.Lop (Ointconst n) nil Conventions1.dummy_int_reg :: LTL.Lbranch s :: nil
      | RTL.Ireturn (Some _) => LTL.Lreturn :: nil
      | _ => nil
      end) f.(RTL.fn_code) in
  OK {| LTL.fn_sig := f.(RTL.fn_sig);
        LTL.fn_stacksize := f.(RTL.fn_stacksize);
        LTL.fn_code := PTree.set 3%positive (LTL.Lbranch f.(RTL.fn_entrypoint) :: nil) code;
        LTL.fn_entrypoint := 3%positive |}.

(** The injected allocator is reached, and its exact error survives the driver. *)
Example compiler_uses_supplied_allocator:
  Compiler.transf_rtl_program
    (test_config (fun _ => Error (msg "injected allocator"))) test_rtl_program =
  Error (MSG "In function " :: CTX 1%positive :: MSG ": " :: msg "injected allocator").
Proof. vm_compute. reflexivity. Qed.

(** The supplied allocation and enumeration pass validation and produce assembly. *)
Example compiler_evaluates_successfully:
  match Compiler.transf_rtl_program (test_config test_allocation) test_rtl_program with
  | OK _ => true
  | Error _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** Joining a nonzero integer and a pointer consults the supplied strictness flag. *)
Example abstract_value_join_uses_options:
  @AVal.lub (test_options true) (I Int.one) (Ptr Pbot) = Ifptr Pbot /\
  @AVal.lub (test_options false) (I Int.one) (Ptr Pbot) = Ifptr Nonstack.
Proof. vm_compute. split; reflexivity. Qed.

(** The same option-dependent join is used inside register environments. *)
Example register_environment_join_uses_options:
  let left := AE.set 1%positive (I Int.one) AE.top in
  let right := AE.set 1%positive (Ptr Pbot) AE.top in
  AE.get 1%positive (@AE.lub (test_options true) left right) = Ifptr Pbot /\
  AE.get 1%positive (@AE.lub (test_options false) left right) = Ifptr Nonstack.
Proof. vm_compute. split; reflexivity. Qed.

(** Whole analysis states retain the selected join when combining environments. *)
Example analysis_state_join_uses_options:
  let left := VA.State (AE.set 1%positive (I Int.one) AE.top) mtop in
  let right := VA.State (AE.set 1%positive (Ptr Pbot) AE.top) mtop in
  let joined_register := fun strict =>
    match @VA.lub (test_options strict) left right with
    | VA.Bot => Vbot
    | VA.State env _ => AE.get 1%positive env
    end in
  joined_register true = Ifptr Pbot /\
  joined_register false = Ifptr Nonstack.
Proof. vm_compute. split; reflexivity. Qed.
