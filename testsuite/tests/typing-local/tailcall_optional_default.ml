(* TEST
 stack-allocation;
 flambda2;
 {
   ocamlopt_flags = "-Oclassic";
   native;
 }{
   ocamlopt_flags = "-O3";
   native;
 }
*)

(* A function with an optional argument whose default may allocate on the
   stack of local allocations. Such a function is cut in two: the function
   itself, which computes the defaults, and an inner function with the body.
   The first keeps a region for the defaults; its call of the second must
   end that region first, or it is not a last call and a function that
   calls itself last through the defaults grows the stack. *)

(* The number of frames of the OCaml call stack, counted where the recursion
   ends. A function that calls itself last adds none, however many turns it
   made; one that does not adds at least one for each turn. *)
let[@inline never] frames () =
  Printexc.raw_backtrace_length (Printexc.get_callstack 1_000_000)

let turns = 100_000

let report name deepest =
  let added = deepest - frames () in
  if added < 100
  then Printf.printf "%s: constant stack\n" name
  else Printf.printf "%s: %d frames for %d turns\n" name added turns

let[@inline never] use (local_ p : int * int) = match p with a, _ -> a + 1

let one = Sys.opaque_identity 1

let rec omitted ?(step = use (stack_ (one, 2))) n acc =
  if n = 0 then frames () else omitted (n - 1) (acc + step)

let rec given ?(step = use (stack_ (one, 2))) n acc =
  if n = 0 then frames () else given ~step (n - 1) (acc + step)

(* No word of local allocation: the compiler puts the pair that is
   compared with the constant (1, 2), or the reference, on the stack of local
   allocations by itself. *)
let rec implicit ?(step = if (one, 2) = (1, 2) then 1 else 0) n acc =
  if n = 0 then frames () else implicit (n - 1) (acc + step)

let rec reference ?(step = !(ref one)) n acc =
  if n = 0 then frames () else reference (n - 1) (acc + step)

(* Two defaults, the second uses the first. *)
let rec two ?(a = use (stack_ (one, 2))) ?(b = a + use (stack_ (one, 3))) n acc =
  if n = 0 then frames () else two (n - 1) (acc + a + b)

(* A default that allocates nothing. *)
let rec constant ?(step = 1) n acc =
  if n = 0 then frames () else constant (n - 1) (acc + step)

let () =
  report "omitted" (omitted turns 0);
  report "given" (given turns 0);
  report "implicit" (implicit turns 0);
  report "reference" (reference turns 0);
  report "two" (two turns 0);
  report "constant" (constant turns 0)
