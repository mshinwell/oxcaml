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

val static_const_eq_dec : static_const -> static_const -> bool

type handler_metadata =
  { hm_params_kinds : flambda_kind list;
    hm_params_subkinds : param_subkind list;
    hm_is_exn_handler : bool
  }

val make_handler_metadata : flambda_kind list -> handler_metadata

val make_exn_handler_metadata : flambda_kind list -> handler_metadata

val handler_metadata_eqb : handler_metadata -> handler_metadata -> bool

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

val handler_kinds : continuation_handler -> flambda_kind list

val handler_is_exn_handler : continuation_handler -> bool

val handler_params_subkinds : continuation_handler -> param_subkind list
