# Build the extracted OCaml library and raw Clight exporter for Rocq clients.
.PHONY: all
all:
	@test -n "$(OUTPUT)" || { echo 'Set OUTPUT to the package directory' >&2; exit 1; }
	@test -f Makefile.config || ./configure x86_64-linux
	@test -f .depend || $(MAKE) depend
	$(MAKE) -j4 ccomp
	$(MAKE) -j4 clightgen
	$(MAKE) -j4 runtime
	@mkdir -p "$(OUTPUT)"
	@set -e; for obj in $$(tools/modorder .depend.extr driver/Driver.cmx export/ExportDriver.cmx); do \
	  case "$$obj" in driver/Driver.cmx|export/ExportDriver.cmx) continue;; esac; \
	  base=$${obj%.cmx}; cp "$$base.ml" "$(OUTPUT)"; \
	  if test -f "$$base.mli"; then cp "$$base.mli" "$(OUTPUT)"; fi; \
	done
	@rm -f "$(OUTPUT)/AisAnnot.mli" "$(OUTPUT)/Asmexpandaux.mli"
	@cp cparser/C.mli debug/DebugTypes.mli debug/DwarfTypes.mli "$(OUTPUT)"
	@{ echo 'open Compcert_ocaml_lib'; cat export/ExportDriver.ml; } > "$(OUTPUT)/raw_clightgen.ml"
	@cp rocq-runner/dune rocq-runner/dune-project "$(OUTPUT)"
	dune build --root "$(OUTPUT)" -j5 @install raw_clightgen.exe
