open BinInt
open BinNums
open BinPos
open Bool
open FlambdaApplyContExpr
open FlambdaApplyExpr
open FlambdaCodeMetadata
open FlambdaIdentifiers
open FlambdaKind
open FlambdaPrimitive
open List

type named =
  | Simple of simple
  | Prim of prim * simple list
  | Set_of_closures of code_id * (value_slot * simple) list
  | Closure_of_set of
      function_slot
      * (function_slot * code_id) list
      * (value_slot * simple) list
  | Project_value_slot of value_slot * simple
  | Project_value_slot_from of function_slot * value_slot * simple
  | Project_function_slot of function_slot * function_slot * simple

type static_const =
  | Static_const_set_of_closures of code_id * (value_slot * simple) list
  | Static_const_closure_of_set of
      function_slot
      * (function_slot * symbol) list
      * (function_slot * code_id) list
      * (value_slot * simple) list
  | Static_const_block of coq_Z * simple list
  | Static_const_boxed_number of simple
  | Static_const_immutable_string of coq_Z list
  | Static_const_immutable_value_array of simple list

(** val static_const_eq_dec : static_const -> static_const -> bool **)

let static_const_eq_dec const const' =
  match const with
  | Static_const_set_of_closures (code0, value_slots) -> (
    match const' with
    | Static_const_set_of_closures (code1, value_slots0) ->
      if Pos.eq_dec code0 code1
      then
        list_eq_dec
          (fun x y ->
            let a, b = x in
            let v, s = y in
            if Pos.eq_dec a v then simple_eq_dec b s else false)
          value_slots value_slots0
      else false
    | _ -> false)
  | Static_const_closure_of_set
      (slot, closure_symbols, function_decls, value_slots) -> (
    match const' with
    | Static_const_closure_of_set
        (slot0, closure_symbols0, function_decls0, value_slots0) ->
      if Pos.eq_dec slot slot0
      then
        if
          list_eq_dec
            (fun x y ->
              let a, b = x in
              let f, s = y in
              if Pos.eq_dec a f then Pos.eq_dec b s else false)
            closure_symbols closure_symbols0
        then
          if
            list_eq_dec
              (fun x y ->
                let a, b = x in
                let f, c = y in
                if Pos.eq_dec a f then Pos.eq_dec b c else false)
              function_decls function_decls0
          then
            list_eq_dec
              (fun x y ->
                let a, b = x in
                let v, s = y in
                if Pos.eq_dec a v then simple_eq_dec b s else false)
              value_slots value_slots0
          else false
        else false
      else false
    | _ -> false)
  | Static_const_block (tag, fields) -> (
    match const' with
    | Static_const_block (tag0, fields0) ->
      if Z.eq_dec tag tag0
      then list_eq_dec simple_eq_dec fields fields0
      else false
    | _ -> false)
  | Static_const_boxed_number contents -> (
    match const' with
    | Static_const_boxed_number contents0 -> simple_eq_dec contents contents0
    | _ -> false)
  | Static_const_immutable_string bytes -> (
    match const' with
    | Static_const_immutable_string bytes0 -> list_eq_dec Z.eq_dec bytes bytes0
    | _ -> false)
  | Static_const_immutable_value_array elements -> (
    match const' with
    | Static_const_immutable_value_array elements0 ->
      list_eq_dec simple_eq_dec elements elements0
    | _ -> false)

type handler_metadata =
  { hm_params_kinds : flambda_kind list;
    hm_params_subkinds : param_subkind list;
    hm_is_exn_handler : bool
  }

(** val make_handler_metadata : flambda_kind list -> handler_metadata **)

let make_handler_metadata params_kinds =
  { hm_params_kinds = params_kinds;
    hm_params_subkinds = [];
    hm_is_exn_handler = false
  }

(** val make_exn_handler_metadata : flambda_kind list -> handler_metadata **)

let make_exn_handler_metadata params_kinds =
  { hm_params_kinds = params_kinds;
    hm_params_subkinds = [];
    hm_is_exn_handler = true
  }

(** val handler_metadata_eqb : handler_metadata -> handler_metadata -> bool **)

let handler_metadata_eqb m m' =
  (kinds_eqb m.hm_params_kinds m'.hm_params_kinds
  && param_subkinds_eqb m.hm_params_subkinds m'.hm_params_subkinds)
  && eqb m.hm_is_exn_handler m'.hm_is_exn_handler

type expr =
  | Let of variable * flambda_kind * named * expr
  | Let_set_of_closures of
      variable list
      * (function_slot * code_id) list
      * (value_slot * simple) list
      * expr
  | Let_static of static_binding list * expr
  | Let_cont_non_recursive of continuation * continuation_handler * expr
  | Let_cont_recursive of (continuation * continuation_handler) list * expr
  | Apply of apply_expr
  | Apply_cont of apply_cont
  | Switch of simple * (coq_Z * apply_cont) list
  | Invalid

and continuation_handler = Handler of variable list * handler_metadata * expr

and static_binding =
  | Bind_code of code_id * code
  | Bind_deleted_code of code_id
  | Bind_symbol of symbol * static_const

and code =
  | Code of
      variable list
      * variable
      * continuation
      * continuation
      * code_metadata
      * expr

(** val handler_kinds : continuation_handler -> flambda_kind list **)

let handler_kinds = function
  | Handler (_, metadata, _) -> metadata.hm_params_kinds

(** val handler_is_exn_handler : continuation_handler -> bool **)

let handler_is_exn_handler = function
  | Handler (_, metadata, _) -> metadata.hm_is_exn_handler

(** val handler_params_subkinds : continuation_handler -> param_subkind list **)

let handler_params_subkinds = function
  | Handler (_, metadata, _) -> metadata.hm_params_subkinds
