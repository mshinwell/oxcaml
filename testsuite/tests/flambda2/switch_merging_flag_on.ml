(* TEST
 compile_only = "true";
 flambda2;
 setup-ocamlopt.byte-build-env;
 ocamlopt.byte with dump-simplify;
 check-fexpr-dump;
*)

(* Each arm of the two matches jumps to the same place with one constant.
   By default each switch becomes one jump: an affine function of the
   scrutinee, or a lookup table (switch_merging_flag_off.ml keeps both
   switches, with -no-flambda2-switch-merging-and-shortcuts).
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
