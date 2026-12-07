(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* [add] is a small function, [twice] is marked [@inline] and [quad] calls
   [twice] once with [@inlined]. By default all three calls are inlined
   (inlining_flag_off.ml keeps every call, with -no-flambda2-inlining).
*)

let add x y = x + y

let[@inline] twice x = add x x

let quad x = (twice [@inlined]) (twice x)
