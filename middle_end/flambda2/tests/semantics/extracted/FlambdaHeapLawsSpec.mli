open Datatypes
open FlambdaModel
open FlambdaPrimitiveModel
open FlambdaValueSpec
open List
open ListDef

val named_changes_heap : named -> bool

val locations_of_value : value -> location list

val values_of_static : statically_allocated_value -> value list
