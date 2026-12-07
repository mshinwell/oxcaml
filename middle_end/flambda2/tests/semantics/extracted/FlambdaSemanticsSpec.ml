open Datatypes
open FlambdaSemanticsStateSpec
open FlambdaSemanticsStepSpec

(** val run : nat -> state -> step_result **)

let rec run fuel s =
  match fuel with
  | O -> Step s
  | S fuel0 -> ( match step s with Step s' -> run fuel0 s' | x -> x)
