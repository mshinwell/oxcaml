open Datatypes
open FlambdaKind
open List
open ListDef

type arity_component =
  | Singleton of flambda_kind
  | Unboxed_product of arity_component list

type arity = arity_component list

(** val unarize_component : arity_component -> flambda_kind list **)

let rec unarize_component = function
  | Singleton k -> k :: []
  | Unboxed_product components -> flat_map unarize_component components

(** val unarize : arity -> flambda_kind list **)

let unarize a = flat_map unarize_component a

(** val unarize_per_parameter : arity -> flambda_kind list list **)

let unarize_per_parameter a = map unarize_component a

(** val arity_of_kinds : flambda_kind list -> arity **)

let arity_of_kinds kinds = map (fun x -> Singleton x) kinds

(** val arity_component_eq_dec : arity_component -> arity_component -> bool **)

let rec arity_component_eq_dec c c' =
  match c with
  | Singleton k -> (
    match c' with
    | Singleton k0 -> kind_eq_dec k k0
    | Unboxed_product _ -> false)
  | Unboxed_product components -> (
    match c' with
    | Singleton _ -> false
    | Unboxed_product components0 ->
      list_eq_dec arity_component_eq_dec components components0)

(** val arity_eqb : arity -> arity -> bool **)

let arity_eqb a a' =
  if list_eq_dec arity_component_eq_dec a a' then true else false

(** val kinds_per_parameter_eqb : flambda_kind list list -> flambda_kind list
    list -> bool **)

let kinds_per_parameter_eqb kinds kinds' =
  if list_eq_dec (list_eq_dec kind_eq_dec) kinds kinds' then true else false

(** val cardinal_unarized : arity -> nat **)

let cardinal_unarized a = length (unarize a)

(** val partially_apply : arity -> nat -> arity **)

let partially_apply a provided = skipn provided a
