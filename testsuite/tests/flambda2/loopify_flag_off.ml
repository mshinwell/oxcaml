(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-loopify";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* [sum] calls itself in tail position.
   With -no-flambda2-loopify the self tail call stays a call
   (loopify_flag_on.ml: a loop, the default).
*)

let rec sum n acc = if n = 0 then acc else sum (n - 1) (acc + n)
