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

(** val kind_of_const : const -> flambda_kind **)

let kind_of_const = function
  | Naked_immediate _ -> Naked_number Kind_naked_immediate
  | Naked_float32 _ -> Naked_number Kind_naked_float32
  | Naked_float _ -> Naked_number Kind_naked_float
  | Naked_int8 _ -> Naked_number Kind_naked_int8
  | Naked_int16 _ -> Naked_number Kind_naked_int16
  | Naked_int32 _ -> Naked_number Kind_naked_int32
  | Naked_int64 _ -> Naked_number Kind_naked_int64
  | Naked_nativeint _ -> Naked_number Kind_naked_nativeint
  | Naked_vec128 _ -> Naked_number Kind_naked_vec128
  | Naked_vec256 _ -> Naked_number Kind_naked_vec256
  | Naked_vec512 _ -> Naked_number Kind_naked_vec512
  | Naked_mask _ -> Naked_number Kind_naked_mask
  | Poison kind -> kind
  | _ -> Value

type simple =
  | Var of variable
  | Symbol of symbol
  | Const of const

(** val simple_eq_dec : simple -> simple -> bool **)

let simple_eq_dec s s' =
  match s with
  | Var x -> ( match s' with Var x0 -> Pos.eq_dec x x0 | _ -> false)
  | Symbol s0 -> ( match s' with Symbol s1 -> Pos.eq_dec s0 s1 | _ -> false)
  | Const c -> (
    match s' with
    | Const c0 -> (
      match c with
      | Naked_immediate i -> (
        match c0 with Naked_immediate i0 -> Z.eq_dec i i0 | _ -> false)
      | Tagged_immediate i -> (
        match c0 with Tagged_immediate i0 -> Z.eq_dec i i0 | _ -> false)
      | Naked_float32 bits -> (
        match c0 with Naked_float32 bits0 -> Z.eq_dec bits bits0 | _ -> false)
      | Naked_float bits -> (
        match c0 with Naked_float bits0 -> Z.eq_dec bits bits0 | _ -> false)
      | Naked_int8 i -> (
        match c0 with Naked_int8 i0 -> Z.eq_dec i i0 | _ -> false)
      | Naked_int16 i -> (
        match c0 with Naked_int16 i0 -> Z.eq_dec i i0 | _ -> false)
      | Naked_int32 i -> (
        match c0 with Naked_int32 i0 -> Z.eq_dec i i0 | _ -> false)
      | Naked_int64 i -> (
        match c0 with Naked_int64 i0 -> Z.eq_dec i i0 | _ -> false)
      | Naked_nativeint i -> (
        match c0 with Naked_nativeint i0 -> Z.eq_dec i i0 | _ -> false)
      | Naked_vec128 bits -> (
        match c0 with Naked_vec128 bits0 -> Z.eq_dec bits bits0 | _ -> false)
      | Naked_vec256 bits -> (
        match c0 with Naked_vec256 bits0 -> Z.eq_dec bits bits0 | _ -> false)
      | Naked_vec512 bits -> (
        match c0 with Naked_vec512 bits0 -> Z.eq_dec bits bits0 | _ -> false)
      | Naked_mask bits -> (
        match c0 with Naked_mask bits0 -> Z.eq_dec bits bits0 | _ -> false)
      | Null -> ( match c0 with Null -> true | _ -> false)
      | Poison kind -> (
        match c0 with
        | Poison kind0 -> (
          match kind with
          | Value -> ( match kind0 with Value -> true | _ -> false)
          | Naked_number k -> (
            match kind0 with
            | Naked_number k0 -> (
              match k with
              | Kind_naked_immediate -> (
                match k0 with Kind_naked_immediate -> true | _ -> false)
              | Kind_naked_float32 -> (
                match k0 with Kind_naked_float32 -> true | _ -> false)
              | Kind_naked_float -> (
                match k0 with Kind_naked_float -> true | _ -> false)
              | Kind_naked_int8 -> (
                match k0 with Kind_naked_int8 -> true | _ -> false)
              | Kind_naked_int16 -> (
                match k0 with Kind_naked_int16 -> true | _ -> false)
              | Kind_naked_int32 -> (
                match k0 with Kind_naked_int32 -> true | _ -> false)
              | Kind_naked_int64 -> (
                match k0 with Kind_naked_int64 -> true | _ -> false)
              | Kind_naked_nativeint -> (
                match k0 with Kind_naked_nativeint -> true | _ -> false)
              | Kind_naked_vec128 -> (
                match k0 with Kind_naked_vec128 -> true | _ -> false)
              | Kind_naked_vec256 -> (
                match k0 with Kind_naked_vec256 -> true | _ -> false)
              | Kind_naked_vec512 -> (
                match k0 with Kind_naked_vec512 -> true | _ -> false)
              | Kind_naked_mask -> (
                match k0 with Kind_naked_mask -> true | _ -> false))
            | _ -> false)
          | Region -> ( match kind0 with Region -> true | _ -> false)
          | Rec_info -> ( match kind0 with Rec_info -> true | _ -> false))
        | _ -> false))
    | _ -> false)
