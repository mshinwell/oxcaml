(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* [sum] calls itself in tail position.
   By default the self tail call becomes a loop (loopify_flag_off.ml keeps
   the call, with -no-flambda2-loopify).
*)

let rec sum n acc = if n = 0 then acc else sum (n - 1) (acc + n)
