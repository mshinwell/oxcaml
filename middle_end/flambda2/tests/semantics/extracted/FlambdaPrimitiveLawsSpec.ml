open BinInt
open BinNums
open Datatypes
open FlambdaKindModel
open FlambdaModel
open FlambdaPrimitiveModel
open FlambdaPrimitiveSpec
open List

(** val tag_in_range : coq_Z -> bool **)

let tag_in_range tag =
  Z.leb Z0 tag
  && Z.ltb tag
       (Zpos
          (Coq_xI (Coq_xI (Coq_xO (Coq_xI (Coq_xI (Coq_xI (Coq_xI Coq_xH))))))))

(** val byte_in_range : coq_Z -> bool **)

let byte_in_range byte =
  Z.leb Z0 byte
  && Z.ltb byte
       (Zpos
          (Coq_xO
             (Coq_xO
                (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))))))

(** val ocaml_int_in_range : coq_Z -> bool **)

let ocaml_int_in_range i = in_range (int_width Standard_tagged_immediate) i

(** val const_in_range : const -> bool **)

let const_in_range = function
  | Naked_immediate i -> ocaml_int_in_range i
  | Tagged_immediate i -> ocaml_int_in_range i
  | Naked_float32 i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))) i
  | Naked_float i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))))
      i
  | Naked_int8 i -> in_range (Zpos (Coq_xO (Coq_xO (Coq_xO Coq_xH)))) i
  | Naked_int16 i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH))))) i
  | Naked_int32 i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))) i
  | Naked_int64 i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))))
      i
  | Naked_nativeint i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))))
      i
  | Naked_vec128 bits ->
    in_range
      (Zpos
         (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH))))))))
      bits
  | Naked_vec256 bits ->
    in_range
      (Zpos
         (Coq_xO
            (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))))))
      bits
  | Naked_vec512 bits ->
    in_range
      (Zpos
         (Coq_xO
            (Coq_xO
               (Coq_xO
                  (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH))))))))))
      bits
  | Naked_mask i ->
    in_range (Zpos (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO (Coq_xO Coq_xH)))))))
      i
  | _ -> true

(** val known_in_range : (coq_Z -> bool) -> coq_Z option -> bool **)

let known_in_range test = function Some z -> test z | None -> true

(** val unary_primitive_in_range : unary_primitive -> bool **)

let unary_primitive_in_range = function
  | Block_load (kind, _, field) ->
    let (Block_access_values (tag, size, _)) = kind in
    (known_in_range tag_in_range tag && known_in_range ocaml_int_in_range size)
    && ocaml_int_in_range field
  | _ -> true

(** val binary_primitive_in_range : binary_primitive -> bool **)

let binary_primitive_in_range _ = true

(** val variadic_primitive_in_range : variadic_primitive -> bool **)

let variadic_primitive_in_range = function
  | Make_block kind ->
    let (Block_kind_values tag) = kind in
    tag_in_range tag
  | Make_immutable_array _ -> true

(** val access_in_range : block_access_kind -> coq_Z -> bool **)

let access_in_range kind field =
  let (Block_access_values (tag, size, _)) = kind in
  (known_in_range tag_in_range tag && known_in_range ocaml_int_in_range size)
  && ocaml_int_in_range field

(** val heap_primitive_in_range : heap_primitive -> bool **)

let heap_primitive_in_range = function
  | Make_block_with_identity (_, tag) -> tag_in_range tag
  | Block_set (kind, _, field) -> access_in_range kind field
  | _ -> true

(** val prim_in_range : prim -> bool **)

let prim_in_range = function
  | Unary p0 -> unary_primitive_in_range p0
  | Binary p0 -> binary_primitive_in_range p0
  | Variadic p0 -> variadic_primitive_in_range p0
  | Heap p0 -> heap_primitive_in_range p0
  | Region_primitive _ -> true

(** val naked_immediate_kind : flambda_kind **)

let naked_immediate_kind = Naked_number Kind_naked_immediate

(** val arg_kind_of_unary_primitive : unary_primitive -> flambda_kind **)

let arg_kind_of_unary_primitive = function
  | Opaque_identity kind -> kind
  | Unary_int_arith (kind, _) -> kind_of_standard_int kind
  | Num_conv (src, _) -> kind_of_standard_int src
  | Box_number kind -> unboxed_kind kind
  | Tag_immediate -> naked_immediate_kind
  | Reinterpret_64_bit_word reinterpret -> (
    match reinterpret with
    | Tagged_int63_as_unboxed_int64 -> Value
    | Unboxed_int64_as_tagged_int63 -> Naked_number Kind_naked_int64)
  | _ -> Value

(** val result_kind_of_unary_primitive : unary_primitive -> flambda_kind **)

let result_kind_of_unary_primitive = function
  | Block_load (_, _, _) -> Value
  | Array_length _ -> Value
  | Opaque_identity kind -> kind
  | Unary_int_arith (kind, _) -> kind_of_standard_int kind
  | Num_conv (_, dst) -> kind_of_standard_int dst
  | Boolean_not -> Value
  | Unbox_number kind -> unboxed_kind kind
  | Box_number _ -> Value
  | Tag_immediate -> Value
  | Reinterpret_64_bit_word reinterpret -> (
    match reinterpret with
    | Tagged_int63_as_unboxed_int64 -> Naked_number Kind_naked_int64
    | Unboxed_int64_as_tagged_int63 -> Value)
  | _ -> naked_immediate_kind

(** val args_kind_of_binary_primitive : binary_primitive -> flambda_kind *
    flambda_kind **)

let args_kind_of_binary_primitive = function
  | String_or_bigstring_load _ -> Value, Naked_number Kind_naked_nativeint
  | Int_arith (kind, _) -> kind_of_standard_int kind, kind_of_standard_int kind
  | Int_shift (kind, _) -> kind_of_standard_int kind, naked_immediate_kind
  | Int_comp (kind, _) -> kind_of_standard_int kind, kind_of_standard_int kind
  | _ -> Value, Value

(** val result_kind_of_binary_primitive : binary_primitive -> flambda_kind **)

let result_kind_of_binary_primitive = function
  | Array_load (_, _, _) -> Value
  | String_or_bigstring_load width -> (
    match width with
    | Eight_signed -> Naked_number Kind_naked_int8
    | Sixteen_signed -> Naked_number Kind_naked_int16
    | Thirty_two -> Naked_number Kind_naked_int32
    | Sixty_four -> Naked_number Kind_naked_int64
    | _ -> naked_immediate_kind)
  | Int_arith (kind, _) -> kind_of_standard_int kind
  | Int_shift (kind, _) -> kind_of_standard_int kind
  | _ -> naked_immediate_kind

(** val args_kind_of_variadic_primitive : variadic_primitive -> flambda_kind **)

let args_kind_of_variadic_primitive _ = Value

(** val result_kind_of_variadic_primitive : variadic_primitive -> flambda_kind **)

let result_kind_of_variadic_primitive _ = Value

(** val result_kind_of_heap_primitive : heap_primitive -> flambda_kind **)

let result_kind_of_heap_primitive _ = Value

(** val result_kind_of_region_primitive : region_primitive -> flambda_kind **)

let result_kind_of_region_primitive = function
  | Begin_region -> Region
  | Begin_try_region -> Region
  | _ -> Value

(** val prim_result_kind : prim -> flambda_kind **)

let prim_result_kind = function
  | Unary p0 -> result_kind_of_unary_primitive p0
  | Binary p0 -> result_kind_of_binary_primitive p0
  | Variadic p0 -> result_kind_of_variadic_primitive p0
  | Heap p0 -> result_kind_of_heap_primitive p0
  | Region_primitive p0 -> result_kind_of_region_primitive p0

(** val prim_args_well_kinded : prim -> flambda_kind list -> bool **)

let prim_args_well_kinded p kinds =
  match p with
  | Unary p0 -> (
    match kinds with
    | [] -> false
    | kind :: l -> (
      match l with
      | [] -> kind_eqb kind (arg_kind_of_unary_primitive p0)
      | _ :: _ -> false))
  | Binary p0 -> (
    match kinds with
    | [] -> false
    | kind1 :: l -> (
      match l with
      | [] -> false
      | kind2 :: l0 -> (
        match l0 with
        | [] ->
          kind_eqb kind1 (fst (args_kind_of_binary_primitive p0))
          && kind_eqb kind2 (snd (args_kind_of_binary_primitive p0))
        | _ :: _ -> false)))
  | Variadic p0 ->
    forallb
      (fun kind -> kind_eqb kind (args_kind_of_variadic_primitive p0))
      kinds
  | _ -> false

(** val prim_eq_dec : prim -> prim -> bool **)

let prim_eq_dec p p' =
  match p with
  | Unary p0 -> (
    match p' with
    | Unary p1 -> (
      match p0 with
      | Block_load (kind, mut, field) -> (
        match p1 with
        | Block_load (kind0, mut0, field0) ->
          let (Block_access_values (tag, size, field_kind)) = kind in
          let (Block_access_values (tag0, size0, field_kind0)) = kind0 in
          if
            match tag with
            | Some a -> (
              match tag0 with
              | Some z -> (
                match a with
                | Z0 -> ( match z with Z0 -> true | _ -> false)
                | Zpos p2 -> (
                  match z with
                  | Zpos p3 ->
                    let rec f p4 x =
                      match p4 with
                      | Coq_xI p5 -> (
                        match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                      | Coq_xO p5 -> (
                        match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                      | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                    in
                    f p2 p3
                  | _ -> false)
                | Zneg p2 -> (
                  match z with
                  | Zneg p3 ->
                    let rec f p4 x =
                      match p4 with
                      | Coq_xI p5 -> (
                        match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                      | Coq_xO p5 -> (
                        match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                      | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                    in
                    f p2 p3
                  | _ -> false))
              | None -> false)
            | None -> ( match tag0 with Some _ -> false | None -> true)
          then
            if
              match size with
              | Some a -> (
                match size0 with
                | Some z -> (
                  match a with
                  | Z0 -> ( match z with Z0 -> true | _ -> false)
                  | Zpos p2 -> (
                    match z with
                    | Zpos p3 ->
                      let rec f p4 x =
                        match p4 with
                        | Coq_xI p5 -> (
                          match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                        | Coq_xO p5 -> (
                          match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                        | Coq_xH -> (
                          match x with Coq_xH -> true | _ -> false)
                      in
                      f p2 p3
                    | _ -> false)
                  | Zneg p2 -> (
                    match z with
                    | Zneg p3 ->
                      let rec f p4 x =
                        match p4 with
                        | Coq_xI p5 -> (
                          match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                        | Coq_xO p5 -> (
                          match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                        | Coq_xH -> (
                          match x with Coq_xH -> true | _ -> false)
                      in
                      f p2 p3
                    | _ -> false))
                | None -> false)
              | None -> ( match size0 with Some _ -> false | None -> true)
            then
              match field_kind with
              | Any_value -> (
                match field_kind0 with
                | Any_value -> (
                  match mut with
                  | Mutable -> (
                    match mut0 with
                    | Mutable -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | _ -> false)
                  | Immutable -> (
                    match mut0 with
                    | Immutable -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with
                    | Immutable_unique -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | _ -> false))
                | Immediate -> false)
              | Immediate -> (
                match field_kind0 with
                | Any_value -> false
                | Immediate -> (
                  match mut with
                  | Mutable -> (
                    match mut0 with
                    | Mutable -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | _ -> false)
                  | Immutable -> (
                    match mut0 with
                    | Immutable -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with
                    | Immutable_unique -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | _ -> false)))
            else false
          else false
        | _ -> false)
      | Is_int variant_only -> (
        match p1 with
        | Is_int variant_only0 ->
          if variant_only
          then if variant_only0 then true else false
          else if variant_only0
          then false
          else true
        | _ -> false)
      | Is_null -> ( match p1 with Is_null -> true | _ -> false)
      | Get_tag -> ( match p1 with Get_tag -> true | _ -> false)
      | Array_length kind -> (
        match p1 with
        | Array_length kind0 -> (
          match kind with
          | Array_kind kind1 -> (
            match kind0 with
            | Array_kind kind2 -> (
              match kind1 with
              | Array_immediates -> (
                match kind2 with Array_immediates -> true | _ -> false)
              | Array_gc_ignorable_values -> (
                match kind2 with
                | Array_gc_ignorable_values -> true
                | _ -> false)
              | Array_values -> (
                match kind2 with Array_values -> true | _ -> false))
            | Float_array_opt_dynamic -> false)
          | Float_array_opt_dynamic -> (
            match kind0 with
            | Array_kind _ -> false
            | Float_array_opt_dynamic -> true))
        | _ -> false)
      | String_length -> ( match p1 with String_length -> true | _ -> false)
      | Opaque_identity kind -> (
        match p1 with
        | Opaque_identity kind0 -> (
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
        | _ -> false)
      | Unary_int_arith (kind, op) -> (
        match p1 with
        | Unary_int_arith (kind0, op0) -> (
          match kind with
          | Standard_tagged_immediate -> (
            match kind0 with
            | Standard_tagged_immediate -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false)
          | Standard_naked_immediate -> (
            match kind0 with
            | Standard_naked_immediate -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false)
          | Standard_naked_int8 -> (
            match kind0 with
            | Standard_naked_int8 -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false)
          | Standard_naked_int16 -> (
            match kind0 with
            | Standard_naked_int16 -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false)
          | Standard_naked_int32 -> (
            match kind0 with
            | Standard_naked_int32 -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false)
          | Standard_naked_int64 -> (
            match kind0 with
            | Standard_naked_int64 -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false)
          | Standard_naked_nativeint -> (
            match kind0 with
            | Standard_naked_nativeint -> (
              match op with
              | Not -> (
                match op0 with Not -> true | Swap_byte_endianness -> false)
              | Swap_byte_endianness -> (
                match op0 with Not -> false | Swap_byte_endianness -> true))
            | _ -> false))
        | _ -> false)
      | Num_conv (src, dst) -> (
        match p1 with
        | Num_conv (src0, dst0) -> (
          match src with
          | Standard_tagged_immediate -> (
            match src0 with
            | Standard_tagged_immediate -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false)
          | Standard_naked_immediate -> (
            match src0 with
            | Standard_naked_immediate -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int8 -> (
            match src0 with
            | Standard_naked_int8 -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int16 -> (
            match src0 with
            | Standard_naked_int16 -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int32 -> (
            match src0 with
            | Standard_naked_int32 -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int64 -> (
            match src0 with
            | Standard_naked_int64 -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false)
          | Standard_naked_nativeint -> (
            match src0 with
            | Standard_naked_nativeint -> (
              match dst with
              | Standard_tagged_immediate -> (
                match dst0 with Standard_tagged_immediate -> true | _ -> false)
              | Standard_naked_immediate -> (
                match dst0 with Standard_naked_immediate -> true | _ -> false)
              | Standard_naked_int8 -> (
                match dst0 with Standard_naked_int8 -> true | _ -> false)
              | Standard_naked_int16 -> (
                match dst0 with Standard_naked_int16 -> true | _ -> false)
              | Standard_naked_int32 -> (
                match dst0 with Standard_naked_int32 -> true | _ -> false)
              | Standard_naked_int64 -> (
                match dst0 with Standard_naked_int64 -> true | _ -> false)
              | Standard_naked_nativeint -> (
                match dst0 with Standard_naked_nativeint -> true | _ -> false))
            | _ -> false))
        | _ -> false)
      | Boolean_not -> ( match p1 with Boolean_not -> true | _ -> false)
      | Unbox_number kind -> (
        match p1 with
        | Unbox_number kind0 -> (
          match kind with
          | Boxable_naked_float32 -> (
            match kind0 with Boxable_naked_float32 -> true | _ -> false)
          | Boxable_naked_float -> (
            match kind0 with Boxable_naked_float -> true | _ -> false)
          | Boxable_naked_int32 -> (
            match kind0 with Boxable_naked_int32 -> true | _ -> false)
          | Boxable_naked_int64 -> (
            match kind0 with Boxable_naked_int64 -> true | _ -> false)
          | Boxable_naked_nativeint -> (
            match kind0 with Boxable_naked_nativeint -> true | _ -> false)
          | Boxable_naked_vec128 -> (
            match kind0 with Boxable_naked_vec128 -> true | _ -> false)
          | Boxable_naked_vec256 -> (
            match kind0 with Boxable_naked_vec256 -> true | _ -> false)
          | Boxable_naked_vec512 -> (
            match kind0 with Boxable_naked_vec512 -> true | _ -> false)
          | Boxable_naked_mask -> (
            match kind0 with Boxable_naked_mask -> true | _ -> false))
        | _ -> false)
      | Box_number kind -> (
        match p1 with
        | Box_number kind0 -> (
          match kind with
          | Boxable_naked_float32 -> (
            match kind0 with Boxable_naked_float32 -> true | _ -> false)
          | Boxable_naked_float -> (
            match kind0 with Boxable_naked_float -> true | _ -> false)
          | Boxable_naked_int32 -> (
            match kind0 with Boxable_naked_int32 -> true | _ -> false)
          | Boxable_naked_int64 -> (
            match kind0 with Boxable_naked_int64 -> true | _ -> false)
          | Boxable_naked_nativeint -> (
            match kind0 with Boxable_naked_nativeint -> true | _ -> false)
          | Boxable_naked_vec128 -> (
            match kind0 with Boxable_naked_vec128 -> true | _ -> false)
          | Boxable_naked_vec256 -> (
            match kind0 with Boxable_naked_vec256 -> true | _ -> false)
          | Boxable_naked_vec512 -> (
            match kind0 with Boxable_naked_vec512 -> true | _ -> false)
          | Boxable_naked_mask -> (
            match kind0 with Boxable_naked_mask -> true | _ -> false))
        | _ -> false)
      | Untag_immediate -> (
        match p1 with Untag_immediate -> true | _ -> false)
      | Tag_immediate -> ( match p1 with Tag_immediate -> true | _ -> false)
      | Reinterpret_64_bit_word reinterpret -> (
        match p1 with
        | Reinterpret_64_bit_word reinterpret0 -> (
          match reinterpret with
          | Tagged_int63_as_unboxed_int64 -> (
            match reinterpret0 with
            | Tagged_int63_as_unboxed_int64 -> true
            | Unboxed_int64_as_tagged_int63 -> false)
          | Unboxed_int64_as_tagged_int63 -> (
            match reinterpret0 with
            | Tagged_int63_as_unboxed_int64 -> false
            | Unboxed_int64_as_tagged_int63 -> true))
        | _ -> false))
    | _ -> false)
  | Binary p0 -> (
    match p' with
    | Binary p1 -> (
      match p0 with
      | Array_load (kind, load_kind, mut) -> (
        match p1 with
        | Array_load (kind0, load_kind0, mut0) -> (
          match kind with
          | Array_immediates -> (
            match kind0 with
            | Array_immediates -> (
              match load_kind with
              | Load_immediates -> (
                match load_kind0 with
                | Load_immediates -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false)
              | Load_gc_ignorable_values -> (
                match load_kind0 with
                | Load_gc_ignorable_values -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false)
              | Load_values -> (
                match load_kind0 with
                | Load_values -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false))
            | _ -> false)
          | Array_gc_ignorable_values -> (
            match kind0 with
            | Array_gc_ignorable_values -> (
              match load_kind with
              | Load_immediates -> (
                match load_kind0 with
                | Load_immediates -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false)
              | Load_gc_ignorable_values -> (
                match load_kind0 with
                | Load_gc_ignorable_values -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false)
              | Load_values -> (
                match load_kind0 with
                | Load_values -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false))
            | _ -> false)
          | Array_values -> (
            match kind0 with
            | Array_values -> (
              match load_kind with
              | Load_immediates -> (
                match load_kind0 with
                | Load_immediates -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false)
              | Load_gc_ignorable_values -> (
                match load_kind0 with
                | Load_gc_ignorable_values -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false)
              | Load_values -> (
                match load_kind0 with
                | Load_values -> (
                  match mut with
                  | Mutable -> ( match mut0 with Mutable -> true | _ -> false)
                  | Immutable -> (
                    match mut0 with Immutable -> true | _ -> false)
                  | Immutable_unique -> (
                    match mut0 with Immutable_unique -> true | _ -> false))
                | _ -> false))
            | _ -> false))
        | _ -> false)
      | String_or_bigstring_load width -> (
        match p1 with
        | String_or_bigstring_load width0 -> (
          match width with
          | Eight -> ( match width0 with Eight -> true | _ -> false)
          | Eight_signed -> (
            match width0 with Eight_signed -> true | _ -> false)
          | Sixteen -> ( match width0 with Sixteen -> true | _ -> false)
          | Sixteen_signed -> (
            match width0 with Sixteen_signed -> true | _ -> false)
          | Thirty_two -> ( match width0 with Thirty_two -> true | _ -> false)
          | Sixty_four -> ( match width0 with Sixty_four -> true | _ -> false))
        | _ -> false)
      | Phys_equal op -> (
        match p1 with
        | Phys_equal op0 -> (
          match op with
          | Phys_eq -> ( match op0 with Phys_eq -> true | Phys_neq -> false)
          | Phys_neq -> ( match op0 with Phys_eq -> false | Phys_neq -> true))
        | _ -> false)
      | Int_arith (kind, op) -> (
        match p1 with
        | Int_arith (kind0, op0) -> (
          match kind with
          | Standard_tagged_immediate -> (
            match kind0 with
            | Standard_tagged_immediate -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false)
          | Standard_naked_immediate -> (
            match kind0 with
            | Standard_naked_immediate -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int8 -> (
            match kind0 with
            | Standard_naked_int8 -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int16 -> (
            match kind0 with
            | Standard_naked_int16 -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int32 -> (
            match kind0 with
            | Standard_naked_int32 -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int64 -> (
            match kind0 with
            | Standard_naked_int64 -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false)
          | Standard_naked_nativeint -> (
            match kind0 with
            | Standard_naked_nativeint -> (
              match op with
              | Add -> ( match op0 with Add -> true | _ -> false)
              | Sub -> ( match op0 with Sub -> true | _ -> false)
              | Mul -> ( match op0 with Mul -> true | _ -> false)
              | Div s -> (
                match op0 with
                | Div s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | Mod s -> (
                match op0 with
                | Mod s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))
                | _ -> false)
              | And -> ( match op0 with And -> true | _ -> false)
              | Or -> ( match op0 with Or -> true | _ -> false)
              | Xor -> ( match op0 with Xor -> true | _ -> false))
            | _ -> false))
        | _ -> false)
      | Int_shift (kind, op) -> (
        match p1 with
        | Int_shift (kind0, op0) -> (
          match kind with
          | Standard_tagged_immediate -> (
            match kind0 with
            | Standard_tagged_immediate -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false)
          | Standard_naked_immediate -> (
            match kind0 with
            | Standard_naked_immediate -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int8 -> (
            match kind0 with
            | Standard_naked_int8 -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int16 -> (
            match kind0 with
            | Standard_naked_int16 -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int32 -> (
            match kind0 with
            | Standard_naked_int32 -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false)
          | Standard_naked_int64 -> (
            match kind0 with
            | Standard_naked_int64 -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false)
          | Standard_naked_nativeint -> (
            match kind0 with
            | Standard_naked_nativeint -> (
              match op with
              | Lsl -> ( match op0 with Lsl -> true | _ -> false)
              | Lsr -> ( match op0 with Lsr -> true | _ -> false)
              | Asr -> ( match op0 with Asr -> true | _ -> false))
            | _ -> false))
        | _ -> false)
      | Int_comp (kind, behaviour) -> (
        match p1 with
        | Int_comp (kind0, behaviour0) -> (
          match kind with
          | Standard_tagged_immediate -> (
            match kind0 with
            | Standard_tagged_immediate -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false)
          | Standard_naked_immediate -> (
            match kind0 with
            | Standard_naked_immediate -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false)
          | Standard_naked_int8 -> (
            match kind0 with
            | Standard_naked_int8 -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false)
          | Standard_naked_int16 -> (
            match kind0 with
            | Standard_naked_int16 -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false)
          | Standard_naked_int32 -> (
            match kind0 with
            | Standard_naked_int32 -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false)
          | Standard_naked_int64 -> (
            match kind0 with
            | Standard_naked_int64 -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false)
          | Standard_naked_nativeint -> (
            match kind0 with
            | Standard_naked_nativeint -> (
              match behaviour with
              | Yielding_bool c -> (
                match behaviour0 with
                | Yielding_bool c0 -> (
                  match c with
                  | Int_eq -> ( match c0 with Int_eq -> true | _ -> false)
                  | Int_neq -> ( match c0 with Int_neq -> true | _ -> false)
                  | Int_lt s -> (
                    match c0 with
                    | Int_lt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_gt s -> (
                    match c0 with
                    | Int_gt s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_le s -> (
                    match c0 with
                    | Int_le s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false)
                  | Int_ge s -> (
                    match c0 with
                    | Int_ge s0 -> (
                      match s with
                      | Signed -> (
                        match s0 with Signed -> true | Unsigned -> false)
                      | Unsigned -> (
                        match s0 with Signed -> false | Unsigned -> true))
                    | _ -> false))
                | Yielding_int_like_compare_functions _ -> false)
              | Yielding_int_like_compare_functions s -> (
                match behaviour0 with
                | Yielding_bool _ -> false
                | Yielding_int_like_compare_functions s0 -> (
                  match s with
                  | Signed -> (
                    match s0 with Signed -> true | Unsigned -> false)
                  | Unsigned -> (
                    match s0 with Signed -> false | Unsigned -> true))))
            | _ -> false))
        | _ -> false))
    | _ -> false)
  | Variadic p0 -> (
    match p' with
    | Variadic p1 -> (
      match p0 with
      | Make_block kind -> (
        match p1 with
        | Make_block kind0 -> (
          let (Block_kind_values tag) = kind in
          let (Block_kind_values tag0) = kind0 in
          match tag with
          | Z0 -> ( match tag0 with Z0 -> true | _ -> false)
          | Zpos p2 -> (
            match tag0 with
            | Zpos p3 ->
              let rec f p4 x =
                match p4 with
                | Coq_xI p5 -> (
                  match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                | Coq_xO p5 -> (
                  match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
              in
              f p2 p3
            | _ -> false)
          | Zneg p2 -> (
            match tag0 with
            | Zneg p3 ->
              let rec f p4 x =
                match p4 with
                | Coq_xI p5 -> (
                  match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                | Coq_xO p5 -> (
                  match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
              in
              f p2 p3
            | _ -> false))
        | Make_immutable_array _ -> false)
      | Make_immutable_array kind -> (
        match p1 with
        | Make_block _ -> false
        | Make_immutable_array kind0 -> (
          match kind with
          | Array_immediates -> (
            match kind0 with Array_immediates -> true | _ -> false)
          | Array_gc_ignorable_values -> (
            match kind0 with Array_gc_ignorable_values -> true | _ -> false)
          | Array_values -> (
            match kind0 with Array_values -> true | _ -> false))))
    | _ -> false)
  | Heap p0 -> (
    match p' with
    | Heap p1 -> (
      match p0 with
      | Make_block_with_identity (mut, tag) -> (
        match p1 with
        | Make_block_with_identity (mut0, tag0) -> (
          match mut with
          | Cell_mutable -> (
            match mut0 with
            | Cell_mutable -> (
              match tag with
              | Z0 -> ( match tag0 with Z0 -> true | _ -> false)
              | Zpos p2 -> (
                match tag0 with
                | Zpos p3 ->
                  let rec f p4 x =
                    match p4 with
                    | Coq_xI p5 -> (
                      match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                    | Coq_xO p5 -> (
                      match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                    | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                  in
                  f p2 p3
                | _ -> false)
              | Zneg p2 -> (
                match tag0 with
                | Zneg p3 ->
                  let rec f p4 x =
                    match p4 with
                    | Coq_xI p5 -> (
                      match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                    | Coq_xO p5 -> (
                      match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                    | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                  in
                  f p2 p3
                | _ -> false))
            | Cell_immutable_unique -> false)
          | Cell_immutable_unique -> (
            match mut0 with
            | Cell_mutable -> false
            | Cell_immutable_unique -> (
              match tag with
              | Z0 -> ( match tag0 with Z0 -> true | _ -> false)
              | Zpos p2 -> (
                match tag0 with
                | Zpos p3 ->
                  let rec f p4 x =
                    match p4 with
                    | Coq_xI p5 -> (
                      match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                    | Coq_xO p5 -> (
                      match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                    | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                  in
                  f p2 p3
                | _ -> false)
              | Zneg p2 -> (
                match tag0 with
                | Zneg p3 ->
                  let rec f p4 x =
                    match p4 with
                    | Coq_xI p5 -> (
                      match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                    | Coq_xO p5 -> (
                      match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                    | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                  in
                  f p2 p3
                | _ -> false))))
        | _ -> false)
      | Block_set (kind, init, field) -> (
        match p1 with
        | Block_set (kind0, init0, field0) ->
          let (Block_access_values (tag, size, field_kind)) = kind in
          let (Block_access_values (tag0, size0, field_kind0)) = kind0 in
          if
            match tag with
            | Some a -> (
              match tag0 with
              | Some z -> (
                match a with
                | Z0 -> ( match z with Z0 -> true | _ -> false)
                | Zpos p2 -> (
                  match z with
                  | Zpos p3 ->
                    let rec f p4 x =
                      match p4 with
                      | Coq_xI p5 -> (
                        match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                      | Coq_xO p5 -> (
                        match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                      | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                    in
                    f p2 p3
                  | _ -> false)
                | Zneg p2 -> (
                  match z with
                  | Zneg p3 ->
                    let rec f p4 x =
                      match p4 with
                      | Coq_xI p5 -> (
                        match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                      | Coq_xO p5 -> (
                        match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                      | Coq_xH -> ( match x with Coq_xH -> true | _ -> false)
                    in
                    f p2 p3
                  | _ -> false))
              | None -> false)
            | None -> ( match tag0 with Some _ -> false | None -> true)
          then
            if
              match size with
              | Some a -> (
                match size0 with
                | Some z -> (
                  match a with
                  | Z0 -> ( match z with Z0 -> true | _ -> false)
                  | Zpos p2 -> (
                    match z with
                    | Zpos p3 ->
                      let rec f p4 x =
                        match p4 with
                        | Coq_xI p5 -> (
                          match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                        | Coq_xO p5 -> (
                          match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                        | Coq_xH -> (
                          match x with Coq_xH -> true | _ -> false)
                      in
                      f p2 p3
                    | _ -> false)
                  | Zneg p2 -> (
                    match z with
                    | Zneg p3 ->
                      let rec f p4 x =
                        match p4 with
                        | Coq_xI p5 -> (
                          match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                        | Coq_xO p5 -> (
                          match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                        | Coq_xH -> (
                          match x with Coq_xH -> true | _ -> false)
                      in
                      f p2 p3
                    | _ -> false))
                | None -> false)
              | None -> ( match size0 with Some _ -> false | None -> true)
            then
              match field_kind with
              | Any_value -> (
                match field_kind0 with
                | Any_value -> (
                  match init with
                  | Initialization -> (
                    match init0 with
                    | Initialization -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | Assignment -> false)
                  | Assignment -> (
                    match init0 with
                    | Initialization -> false
                    | Assignment -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))))
                | Immediate -> false)
              | Immediate -> (
                match field_kind0 with
                | Any_value -> false
                | Immediate -> (
                  match init with
                  | Initialization -> (
                    match init0 with
                    | Initialization -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false))
                    | Assignment -> false)
                  | Assignment -> (
                    match init0 with
                    | Initialization -> false
                    | Assignment -> (
                      match field with
                      | Z0 -> ( match field0 with Z0 -> true | _ -> false)
                      | Zpos p2 -> (
                        match field0 with
                        | Zpos p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)
                      | Zneg p2 -> (
                        match field0 with
                        | Zneg p3 ->
                          let rec f p4 x =
                            match p4 with
                            | Coq_xI p5 -> (
                              match x with Coq_xI p6 -> f p5 p6 | _ -> false)
                            | Coq_xO p5 -> (
                              match x with Coq_xO p6 -> f p5 p6 | _ -> false)
                            | Coq_xH -> (
                              match x with Coq_xH -> true | _ -> false)
                          in
                          f p2 p3
                        | _ -> false)))))
            else false
          else false
        | _ -> false)
      | Make_mutable_array kind -> (
        match p1 with
        | Make_mutable_array kind0 -> (
          match kind with
          | Array_immediates -> (
            match kind0 with Array_immediates -> true | _ -> false)
          | Array_gc_ignorable_values -> (
            match kind0 with Array_gc_ignorable_values -> true | _ -> false)
          | Array_values -> (
            match kind0 with Array_values -> true | _ -> false))
        | _ -> false)
      | Array_set (kind, set_kind) -> (
        match p1 with
        | Array_set (kind0, set_kind0) -> (
          match kind with
          | Array_immediates -> (
            match kind0 with
            | Array_immediates -> (
              match set_kind with
              | Set_immediates -> (
                match set_kind0 with Set_immediates -> true | _ -> false)
              | Set_gc_ignorable_values -> (
                match set_kind0 with
                | Set_gc_ignorable_values -> true
                | _ -> false)
              | Set_values init -> (
                match set_kind0 with
                | Set_values init0 -> (
                  match init with
                  | Initialization -> (
                    match init0 with
                    | Initialization -> true
                    | Assignment -> false)
                  | Assignment -> (
                    match init0 with
                    | Initialization -> false
                    | Assignment -> true))
                | _ -> false))
            | _ -> false)
          | Array_gc_ignorable_values -> (
            match kind0 with
            | Array_gc_ignorable_values -> (
              match set_kind with
              | Set_immediates -> (
                match set_kind0 with Set_immediates -> true | _ -> false)
              | Set_gc_ignorable_values -> (
                match set_kind0 with
                | Set_gc_ignorable_values -> true
                | _ -> false)
              | Set_values init -> (
                match set_kind0 with
                | Set_values init0 -> (
                  match init with
                  | Initialization -> (
                    match init0 with
                    | Initialization -> true
                    | Assignment -> false)
                  | Assignment -> (
                    match init0 with
                    | Initialization -> false
                    | Assignment -> true))
                | _ -> false))
            | _ -> false)
          | Array_values -> (
            match kind0 with
            | Array_values -> (
              match set_kind with
              | Set_immediates -> (
                match set_kind0 with Set_immediates -> true | _ -> false)
              | Set_gc_ignorable_values -> (
                match set_kind0 with
                | Set_gc_ignorable_values -> true
                | _ -> false)
              | Set_values init -> (
                match set_kind0 with
                | Set_values init0 -> (
                  match init with
                  | Initialization -> (
                    match init0 with
                    | Initialization -> true
                    | Assignment -> false)
                  | Assignment -> (
                    match init0 with
                    | Initialization -> false
                    | Assignment -> true))
                | _ -> false))
            | _ -> false))
        | _ -> false))
    | _ -> false)
  | Region_primitive p0 -> (
    match p' with
    | Region_primitive p1 -> (
      match p0 with
      | Begin_region -> ( match p1 with Begin_region -> true | _ -> false)
      | Begin_try_region -> (
        match p1 with Begin_try_region -> true | _ -> false)
      | End_region -> ( match p1 with End_region -> true | _ -> false)
      | End_try_region -> ( match p1 with End_try_region -> true | _ -> false)
      | Local_allocation -> (
        match p1 with Local_allocation -> true | _ -> false))
    | _ -> false)

(** val prim_eqb : prim -> prim -> bool **)

let prim_eqb p p' = if prim_eq_dec p p' then true else false
