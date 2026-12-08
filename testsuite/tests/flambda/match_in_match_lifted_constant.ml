(* TEST
 flambda2;
 flags += "-flambda2-match-in-match -O3";
 native;
*)

(* The specialisation of continuations needs join points, hence O3 (see
   match_in_match_seq.ml). *)
[@@@ocaml.flambda_o3]

(* [f] is inlined at each of the values below, in the toplevel code of the
   unit. The cases after the guarded one are reached both when the guarded
   case does not apply and when its guard is false, and match-in-match
   specialises a handler of the match that has two uses: one copy for each
   use. The block of [Some z] is lifted to a symbol; its field is a variable,
   so it is written by the binding of the symbol, when that binding runs. The
   binding must stand where every path to a use of the symbol passes. It was
   put inside one of the copies, and the other copy is the one that runs
   here: the block was read with its field never written, as [Some A]. The
   records are mutable so that their fields are read when the code runs;
   nothing is written to them.

   Which copy received the binding depended on the order of two continuations
   in a map whose keys hash the name of the compilation unit together with a
   counter, so each value below was right or wrong by the name of this file
   and by what is compiled before it. With sixteen values some were wrong
   under each of forty file names that were tried, this one among them. Do
   not rename the file or remove values without checking that the test still
   fails with a compiler that has the fault. *)

type v = A | B | C of int | S of string

type cell = { mutable m : v }

let f c0 c1 =
  match c0, c1 with
  | { m = B }, _ -> None
  | { m = C _ | _ }, { m = S _ } when false -> None
  | { m = C _ as z }, _ -> Some z
  | { m = (A | S _) }, _ -> None

let r1 = f { m = C 101 } { m = C 101 }

let r2 = f { m = C 102 } { m = C 101 }

let r3 = f { m = C 103 } { m = C 101 }

let r4 = f { m = C 104 } { m = C 101 }

let r5 = f { m = C 105 } { m = C 101 }

let r6 = f { m = C 106 } { m = C 101 }

let r7 = f { m = C 107 } { m = C 101 }

let r8 = f { m = C 108 } { m = C 101 }

let r9 = f { m = C 109 } { m = C 101 }

let r10 = f { m = C 110 } { m = C 101 }

let r11 = f { m = C 111 } { m = C 101 }

let r12 = f { m = C 112 } { m = C 101 }

let r13 = f { m = C 113 } { m = C 101 }

let r14 = f { m = C 114 } { m = C 101 }

let r15 = f { m = C 115 } { m = C 101 }

let r16 = f { m = C 116 } { m = C 101 }

let show r =
  print_endline
    (match r with
     | None -> "None"
     | Some A -> "Some A"
     | Some B -> "Some B"
     | Some (C n) -> "Some (C " ^ string_of_int n ^ ")"
     | Some (S _) -> "Some (S _)")

let () =
  List.iter show
    [r1; r2; r3; r4; r5; r6; r7; r8; r9; r10; r11; r12; r13; r14; r15; r16]
