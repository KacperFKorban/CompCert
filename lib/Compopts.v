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

(** Compilation options *)

From Coq Require Import BinNums.

(** The x86 ABI used by calling conventions and target semantics.  It is
    separate from optimization options so those do not affect semantics. *)
Class target_config : Type := mktarget_config {
  win64: bool
}.

(** Runtime options and symbol queries used by the compiler.  The class
    mechanism infers the current record inside passes; callers supply it. *)
Class config : Type := mkconfig {

(** The ABI shared by the passes and their target semantics. *)
target: target_config;

(** Flag [-Os].  For instruction selection (mainly). *)
optim_for_size: unit -> bool;

(** Flag [-ffloat-const-prop].  For value analysis and constant propagation. *)
propagate_float_constants: unit -> bool;
generate_float_constants: unit -> bool;

(** For value analysis.  Currently always false. *)
va_strict: unit -> bool;

(** Flag -ftailcalls.  For tail call optimization. *)
optim_tailcalls: unit -> bool;

(** Flag -fconstprop.  For constant propagation. *)
optim_constprop: unit -> bool;

(** Flag -fcse.  For common subexpression elimination. *)
optim_CSE: unit -> bool;

(** Flag -fredundancy.  For dead code elimination. *)
optim_redundancy: unit -> bool;

(** Flag -fthumb.  For the ARM back-end. *)
thumb: unit -> bool;

(** Flag -g.  For insertion of debugging information. *)
debug: unit -> bool;

(** Whether a symbol needs indirect addressing in the target object format. *)
symbol_is_relocatable: positive -> bool
}.

Global Existing Instance target.
