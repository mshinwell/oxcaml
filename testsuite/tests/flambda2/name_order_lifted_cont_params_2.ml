(* TEST
 compile_only = "true";
 ocamlopt_flags += " -O3 -flambda2-match-in-match";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* The join after [match v] is lifted out of the join after [if c], which is
   specialised. The lifted continuation takes [a] and [b] as new parameters,
   which must come in an order given by the term (the order of their
   definitions), not in an order of the names, which moves with the name of
   the file and with unrelated definitions before [f]: this file and
   name_order_lifted_cont_params_1.ml differ only in that, and in their
   name. *)

let _u1 = Sys.opaque_identity 1

let f c y =
  let v = if c then Some y else None in
  let a = Sys.opaque_identity y in
  let b = Sys.opaque_identity c in
  let z = match v with None -> a | Some w -> w in
  if b then z + a else z
