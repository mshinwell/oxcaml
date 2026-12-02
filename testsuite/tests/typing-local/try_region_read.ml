(* TEST
 flambda2;
 ocamlopt_flags += " -O3";
 native;
*)

(* The handler of a [try] frees everything stack-allocated in the body. A
   field read in the body from a block allocated there must be read before
   that, also when the value is only used in the handler. Here the exception
   is raised in [f] itself, so the handler becomes an ordinary continuation
   that receives [x], and the only use of [x] is after the handler has
   allocated on the stack, in the slot that [q] occupied. If [fst q] were read
   there, it would read the new block. The expected output is 10. *)

exception E of int

let[@inline never] f a b =
  try
    let q = Sys.opaque_identity (stack_ (a, b)) in
    let x = fst q in
    if b > 0 then raise (E x) else 0
  with E y ->
    let p = Sys.opaque_identity (stack_ (b + 1000, b + 2000)) in
    let u, v = p in
    y + u + v - 3000 - (2 * b)

let () = Printf.printf "%d\n" (f 10 (Sys.opaque_identity 20))
