(* TEST
 flambda2;
 ocamlopt_flags += " -O3";
 native;
*)

(* The value of a local reference that an exception handler reads is passed
   to the handler as an extra argument of the call that may raise. When that
   value is a read of mutable state ([q.m] here, assigned to [r] just before
   the call), the read must be done before the call, not when the call has
   raised: [bump_and_raise] changes [q.m] before it raises. The expected
   output is 5. *)

type t = { mutable m : int }

let[@inline never] bump_and_raise (q : t) : unit =
  q.m <- q.m + 100;
  raise Exit

let[@inline never] f (q : t) =
  let r = ref 0 in
  try
    r := q.m;
    bump_and_raise q;
    r := 1;
    !r
  with Exit -> !r

let () = Printf.printf "%d\n" (f { m = 5 })

(* The same with a mutable variable ([let mutable]) in place of the local
   reference, read after the [try] and not in its handler: the value that
   the variable has when the call raises is an extra argument of the handler
   as well. The expected output is 7. *)

let[@inline never] g (q : t) =
  let mutable old = 0 in
  (try
     old <- q.m;
     bump_and_raise q
   with Exit -> ());
  old

let () = Printf.printf "%d\n" (g { m = 7 })
