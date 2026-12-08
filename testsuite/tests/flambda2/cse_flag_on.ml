(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The product [x * y] is computed twice in the source. With the CSE of
   Simplify (the default) the second is the first's result; with
   -no-flambda2-cse (cse_flag_off.ml) both are computed. *)

let f x y = (x * y) + (x * y)
