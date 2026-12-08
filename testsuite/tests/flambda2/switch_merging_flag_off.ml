(* TEST
 compile_only = "true";
 ocamlopt_flags += " -no-flambda2-switch-merging-and-shortcuts";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* Each arm of the two matches jumps to the same place with one constant.
   With -no-flambda2-switch-merging-and-shortcuts both switches stay switches
   (switch_merging_flag_on.ml: one jump each, the default).
*)

type t =
  | A
  | B
  | C

let affine x =
  match x with
  | A -> 7
  | B -> 8
  | C -> 9

let lookup_table x =
  match x with
  | A -> 1
  | B -> 2
  | C -> 4
