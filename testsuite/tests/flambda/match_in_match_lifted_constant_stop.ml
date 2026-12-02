(* TEST
 flambda2;
 flags += "-flambda2-match-in-match -O3";
 native;
*)

(* The specialisation of continuations needs join points, hence O3 (see
   match_in_match_seq.ml). *)
[@@@ocaml.flambda_o3]

(* As match_in_match_lifted_constant.ml, for a block whose field is a variable
   bound inside a copy of a specialised handler. [f] is inlined at each call,
   in the toplevel code of the unit, and match-in-match specialises a handler
   of its match. The copies were simplified as if they were the toplevel of
   the unit, so the [z] bound in one copy counted as defined at toplevel and
   the block of [Some z] was lifted to a symbol; the binding of the symbol was
   then put inside the other copy, where that [z] is not bound, and the
   compiler stopped with "Variable z not expected to be free in
   whole-compilation-unit term". Nothing is written to the references. As
   there, the name of this file and the number of calls are part of the
   test: with sixteen calls the compiler stopped under thirty-nine of forty
   file names that were tried, this one among them. *)

type v = A | B | C of int | S of string

let show_v = function
  | A -> print_string "A"
  | B -> print_string "B"
  | C a -> print_string "C("; print_int a; print_string ")"
  | S s -> print_string "S("; print_int (String.length s); print_string ")"

let show_res (k, x, y, l, z) =
  print_string "r"; print_int k;
  print_string " x="; print_int x;
  print_string " y="; print_int y;
  print_string " l="; print_int l;
  print_string " z=";
  (match z with None -> print_string "-" | Some z -> show_v z)

let f c0 c1 c2 =
  let t = (c0, c1, c2) in
  match t with
  | (_, _, S s)
  | (_, { contents = (S s) }, B)
    when false ->
    (2, 0, 0, String.length s, None)
  | ({ contents = z }, _, S _) ->
    (3, 0, 0, 0, Some z)
  | _ ->
    (4, 0, 0, 0, None)

let () =
  let c0 = ref (C 101) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 201) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 102) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 202) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 103) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 203) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 104) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 204) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 105) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 205) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 106) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 206) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 107) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 207) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 108) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 208) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 109) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 209) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 110) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 210) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 111) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 211) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 112) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 212) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 113) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 213) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 114) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 214) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 115) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 215) in
  show_res (f c0 c1 c2);
  print_newline ()

let () =
  let c0 = ref (C 116) in
  let c1 = ref B in
  let c2 = Sys.opaque_identity (C 216) in
  show_res (f c0 c1 c2);
  print_newline ()
