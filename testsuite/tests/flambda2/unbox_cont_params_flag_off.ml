(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-unbox-along-intra-function-control-flow";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* Both arms of the [if] give a boxed float to the join, which is unboxed
   again for the product. With
   -no-flambda2-unbox-along-intra-function-control-flow the parameter of
   the join stays boxed (unbox_cont_params_flag_on.ml: unboxed, the
   default). *)

let f b x y =
  let r = if b then x +. 1. else y +. 2. in
  r *. 3.
