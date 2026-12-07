(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The fields of the pair are known after Simplify (both are 2).
   By default the pair is reified: it becomes a symbol, a constant block
   (reification_flag_off.ml allocates it, with -no-flambda2-reification).
*)

let f () =
  let a = 1 + 1 in
  a, a
