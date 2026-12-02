(* TEST
 compile_only = "true";
 ocamlopt_flags += " -O3 -dflambda-heavy-invariants";
 flambda2;
 setup-ocamlopt.opt-build-env;
 ocamlopt.opt;
 check-ocamlopt.opt-output;
*)

(* A constant lifted out of the body of the recursive function [f] has a type
   that mentions the symbol of the closure of [f]. With the heavy invariant
   checks, Simplify stopped with "New equation ... has unbound local names"
   when it added that type to the environment outside [f] before the symbol
   was defined there. *)

type t = Node of t list list

let rec f (Node l) = List.iter (fun x -> List.iter (fun y -> f y) x) l
