(* TEST
 readonly_files = "inlining_flag_off_probe_def.ml";
 probes;
 arch_amd64;
 flambda2;
 setup-ocamlopt.opt-build-env;
 compile_only = "true";
 flags = "-no-flambda2-inlining";
 module = "inlining_flag_off_probe_def.ml";
 ocamlopt.opt;
 flags = "";
 module = "inlining_flag_off_probe.ml";
 ocamlopt.opt;
*)

(* The call of a probe handler must stay marked [@inlined never], even when
   -no-flambda2-inlining is given: [Inlining_flag_off_probe_def.f], compiled
   with that flag, is inlined here, where the probe is simplified again.
*)

let g x = Inlining_flag_off_probe_def.f x
