(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-cse";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The product [x * y] is computed twice in the source. With
   -no-flambda2-cse both are computed; with the CSE of Simplify (the default,
   cse_flag_on.ml) the second is the first's result. *)

let f x y = (x * y) + (x * y)
