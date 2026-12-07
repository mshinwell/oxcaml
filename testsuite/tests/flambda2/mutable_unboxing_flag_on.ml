(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The record [r], with mutable fields, does not escape. By default it is
   unboxed into variables carried by the loop (mutable_unboxing_flag_off.ml
   keeps the block, with -no-flambda2-mutable-unboxing). *)

type t =
  { mutable a : int;
    mutable b : int
  }

let f n =
  let r = { a = 0; b = 1 } in
  for i = 1 to n do
    r.a <- r.a + r.b;
    r.b <- i
  done;
  r.a
