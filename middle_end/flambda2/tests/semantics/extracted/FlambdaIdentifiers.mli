open BinInt
open BinNums
open BinPos
open FlambdaKind

type variable = positive

type continuation = positive

type symbol = positive

type code_id = positive

type value_slot = positive

type function_slot = positive

type const =
  | Naked_immediate of coq_Z
  | Tagged_immediate of coq_Z
  | Naked_float32 of coq_Z
  | Naked_float of coq_Z
  | Naked_int8 of coq_Z
  | Naked_int16 of coq_Z
  | Naked_int32 of coq_Z
  | Naked_int64 of coq_Z
  | Naked_nativeint of coq_Z
  | Naked_vec128 of coq_Z
  | Naked_vec256 of coq_Z
  | Naked_vec512 of coq_Z
  | Naked_mask of coq_Z
  | Null
  | Poison of flambda_kind

val kind_of_const : const -> flambda_kind

type simple =
  | Var of variable
  | Symbol of symbol
  | Const of const

val simple_eq_dec : simple -> simple -> bool
