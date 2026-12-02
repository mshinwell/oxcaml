(* TEST
 flambda2;
 flags += "-flambda2-match-in-match -O3";
 native;
*)

(* The specialisation of continuations needs join points, hence O3 (see
   match_in_match_seq.ml). *)
[@@@ocaml.flambda_o3]

(* As match_in_match_lifted_constant.ml, with a type that has no constant
   constructor. The field of the lifted block of [Some z] that was never
   written held the immediate 0, which [show] read as a block: the program
   ended with a segmentation fault. As there, the name of this file and the
   number of values are part of the test. *)

type v = C of int | D of int | S of string

type cell = { mutable m : v }

let f c0 c1 =
  match c0, c1 with
  | { m = D _ }, _ -> None
  | { m = C _ | _ }, { m = S _ } when false -> None
  | { m = C _ as z }, _ -> Some z
  | { m = S _ }, _ -> None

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
     | Some (C n) -> "Some (C " ^ string_of_int n ^ ")"
     | Some (D _) -> "Some (D _)"
     | Some (S _) -> "Some (S _)")

let () =
  List.iter show
    [r1; r2; r3; r4; r5; r6; r7; r8; r9; r10; r11; r12; r13; r14; r15; r16]
