(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-mutable-unboxing";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The record [r], with mutable fields, does not escape. With
   -no-flambda2-mutable-unboxing it stays a block that the loop reads and
   writes (mutable_unboxing_flag_on.ml: unboxed, the default). *)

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
