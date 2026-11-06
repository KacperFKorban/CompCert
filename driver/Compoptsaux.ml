(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*      Bernhard Schommer, AbsInt Angewandte Informatik GmbH           *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

(* Runtime configuration shared by the driver and target-specific helpers. *)

(* The singleton target record extracts to its Boolean field. *)
let target : Compopts.target_config =
  Configuration.arch = "x86" && Archi.ptr64 && Configuration.system = "cygwin"

(* Keep option reads lazy, as in the original extracted accessors. *)
let options symbol_is_relocatable = {
  Compopts.target = target;
  optim_for_size = (fun () -> !Clflags.option_Osize);
  propagate_float_constants = (fun () -> !Clflags.option_ffloatconstprop >= 1);
  generate_float_constants = (fun () -> !Clflags.option_ffloatconstprop >= 2);
  va_strict = (fun () -> false);
  optim_tailcalls = (fun () -> !Clflags.option_ftailcalls);
  optim_constprop = (fun () -> !Clflags.option_fconstprop);
  optim_CSE = (fun () -> !Clflags.option_fcse);
  optim_redundancy = (fun () -> !Clflags.option_fredundancy);
  thumb = (fun () -> !Clflags.option_mthumb);
  debug = (fun () -> !Clflags.option_g);
  symbol_is_relocatable;
}
