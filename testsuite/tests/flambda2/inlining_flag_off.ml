(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-inlining";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* [add] is a small function, [twice] is marked [@inline] and [quad] calls
   [twice] once with [@inlined]. With -no-flambda2-inlining no call is inlined
   (inlining_flag_on.ml: all are inlined, the default).
*)

let add x y = x + y

let[@inline] twice x = add x x

let quad x = (twice [@inlined]) (twice x)
