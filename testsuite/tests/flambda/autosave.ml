(* TEST
 flambda2;
 flags += "-flambda2-match-in-match -O3";
 native;
*)

(* The specialisation of continuations needs join points, hence O3 (see
   match_in_match_seq.ml). *)
[@@@ocaml.flambda_o3]

(* A natural form of match_in_match_lifted_constant.ml: an if-chain over two
   settings in the toplevel code of a unit, with no mutable state and no
   pattern matching. Match-in-match specialises the handler of the [else]
   branch, which tests [autosave] again and is reached both when [autosave]
   is false and when [on_blur] is: one copy for each. The block of
   [After delay_s] is lifted to a symbol, and its binding was put inside one
   copy while the other copy is the one that runs: "autosave 0 s" was printed
   where 2 s is right. [delay_s] is used once, so the write of the field is
   not moved to where [delay_s] is bound.

   This file has one place only where the fault can show, and whether it
   showed depended on the name of the file (see
   match_in_match_lifted_constant.ml): the name autosave.ml is part of the
   test. If this test no longer fails with a compiler that has the fault, the
   tests match_in_match_lifted_constant*.ml, which have sixteen places each,
   are the ones to rely on. *)

(* Autosave policy of the editor. *)

type policy = Disabled | After of int | On_blur of int * bool

let config = [ ("autosave", "true"); ("blur", "false"); ("delay_ms", "1500") ]
let bool key = List.assoc key config = "true"
let autosave = bool "autosave"
let on_blur = bool "blur"
let delay_ms = int_of_string (List.assoc "delay_ms" config)

let policy =
  let delay_s = (delay_ms + 999) / 1000 in
  if autosave && on_blur then On_blur (delay_ms, true)
  else if autosave then After delay_s
  else Disabled

let show = function
  | Disabled -> print_endline "autosave off"
  | After s -> Printf.printf "autosave %d s after the last change\n" s
  | On_blur (ms, _) -> Printf.printf "autosave when focus is lost, or after %d ms\n" ms

let () = List.iter show [ policy ]
