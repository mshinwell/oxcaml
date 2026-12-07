(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* Both arms of the [if] give a boxed float to the join, which is unboxed
   again for the product. By default the parameter of the join is unboxed
   (unbox_cont_params_flag_off.ml has it boxed, with
   -no-flambda2-unbox-along-intra-function-control-flow). *)

let f b x y =
  let r = if b then x +. 1. else y +. 2. in
  r *. 3.
