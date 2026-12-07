open Datatypes
open FlambdaKind
open List
open ListDef

type arity_component =
  | Singleton of flambda_kind
  | Unboxed_product of arity_component list

type arity = arity_component list

val unarize_component : arity_component -> flambda_kind list

val unarize : arity -> flambda_kind list

val unarize_per_parameter : arity -> flambda_kind list list

val arity_of_kinds : flambda_kind list -> arity

val arity_component_eq_dec : arity_component -> arity_component -> bool

val arity_eqb : arity -> arity -> bool

val kinds_per_parameter_eqb :
  flambda_kind list list -> flambda_kind list list -> bool

val cardinal_unarized : arity -> nat

val partially_apply : arity -> nat -> arity
