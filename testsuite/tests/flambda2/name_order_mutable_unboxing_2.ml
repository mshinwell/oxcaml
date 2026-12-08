(* TEST
 compile_only = "true";
 ocamlopt_flags += " -O3";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* Mutable unboxing turns the references [a] and [b] into parameters of the
   loop and of the join after it. Those parameters must come in an order
   given by the term, not in an order of the names, which moves with the
   name of the file and with unrelated definitions before [f]: this file and
   name_order_mutable_unboxing_1.ml differ only in that, and in their name. *)

let _u1 = Sys.opaque_identity 1

let[@inline] upd r i = r := !r + i

let f n =
  let a = ref 0 in
  let b = ref 1 in
  for i = 1 to n do
    upd a i;
    upd b i
  done;
  !a + !b
