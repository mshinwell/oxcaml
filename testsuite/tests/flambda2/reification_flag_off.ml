(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-reification";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The fields of the pair are known after Simplify (both are 2).
   With -no-flambda2-reification the pair is allocated at each call
   (reification_flag_on.ml: a constant block, the default).
*)

let f () =
  let a = 1 + 1 in
  a, a
