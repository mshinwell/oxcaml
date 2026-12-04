open BinInt
open BinNums
open Datatypes
open FlambdaKindModel
open FlambdaModel
open FlambdaPrimitiveModel
open FlambdaPrimitiveSpec
open List

val tag_in_range : coq_Z -> bool

val byte_in_range : coq_Z -> bool

val ocaml_int_in_range : coq_Z -> bool

val const_in_range : const -> bool

val known_in_range : (coq_Z -> bool) -> coq_Z option -> bool

val unary_primitive_in_range : unary_primitive -> bool

val binary_primitive_in_range : binary_primitive -> bool

val variadic_primitive_in_range : variadic_primitive -> bool

val access_in_range : block_access_kind -> coq_Z -> bool

val heap_primitive_in_range : heap_primitive -> bool

val prim_in_range : prim -> bool

val naked_immediate_kind : flambda_kind

val arg_kind_of_unary_primitive : unary_primitive -> flambda_kind

val result_kind_of_unary_primitive : unary_primitive -> flambda_kind

val args_kind_of_binary_primitive :
  binary_primitive -> flambda_kind * flambda_kind

val result_kind_of_binary_primitive : binary_primitive -> flambda_kind

val args_kind_of_variadic_primitive : variadic_primitive -> flambda_kind

val result_kind_of_variadic_primitive : variadic_primitive -> flambda_kind

val result_kind_of_heap_primitive : heap_primitive -> flambda_kind

val result_kind_of_region_primitive : region_primitive -> flambda_kind

val prim_result_kind : prim -> flambda_kind

val prim_args_well_kinded : prim -> flambda_kind list -> bool

val prim_eq_dec : prim -> prim -> bool

val prim_eqb : prim -> prim -> bool
