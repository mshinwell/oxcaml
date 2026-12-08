(* TEST
 compile_only = "true";
 ocamlopt_flags += " -O3";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The closure [fun () -> a + b] is lifted; the variables of its value slots
   are known projections of symbols, bound again by lets next to the lifted
   closure. Those lets must come in an order given by the term, not in an
   order of the names, which moves with the name of the file and with
   unrelated definitions before: this file and
   name_order_lifted_projections_1.ml differ only in that, and in their
   name. *)

let _u1 = Sys.opaque_identity 1

let _u2 = Sys.opaque_identity 2

let _u3 = Sys.opaque_identity 3

let a = Sys.opaque_identity 1

let b = Sys.opaque_identity 2

let f () = fun () -> a + b
