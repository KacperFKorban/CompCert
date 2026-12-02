(* Executable services used by the extracted compiler. *)
let make () = {
  Compiler.options = Compoptsaux.options
    (match Configuration.system with
     | "macos" -> C2C.atom_is_external
     | "cygwin" -> if Archi.ptr64 then C2C.atom_is_external else (fun _ -> false)
     | _ -> C2C.atom_needs_GOT_access);
  compile_switch = Switchaux.compile_switch;
  regalloc = Regalloc.regalloc;
  enumerate_aux = Linearizeaux.enumerate_aux;
  if_conversion_heuristic = Selectionaux.if_conversion_heuristic;
  more_likely = RTLgenaux.more_likely;
  inlining_heuristic = (fun p ->
    let io = Inliningaux.inlining_analysis p in
    fun id f -> Inliningaux.should_inline io id f);
  first_unused_ident = Camlcoq.first_unused_ident;
  print_Clight = PrintClight.print_if;
  print_Cminor = PrintCminor.print_if;
  print_RTL = PrintRTL.print_if;
  print_LTL = PrintLTL.print_if;
  print_Mach = PrintMach.print_if;
}
