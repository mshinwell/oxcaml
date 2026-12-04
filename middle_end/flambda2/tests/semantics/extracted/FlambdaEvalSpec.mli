open Datatypes
open FlambdaHeapSpec
open FlambdaKindModel
open FlambdaMapSpec
open FlambdaModel
open FlambdaPrimitiveSpec
open FlambdaStateSpec
open FlambdaValueSpec
open List
open ListDef

val eval_simple : env -> simple -> value option

val eval_simples : env -> simple list -> value list option

val eval_value_slots :
  env -> (value_slot * simple) list -> (value_slot * value) list option

val eval_named : static_env -> env -> named -> value option

val exec_named :
  static_env ->
  heap ->
  read_record ->
  env ->
  named ->
  ((value * heap) * read_record) option

val eval_static_const : env -> static_const -> statically_allocated_value option

val eval_static_bindings :
  env -> static_binding list -> static_env -> static_env option

val binding_binds : static_binding -> bool

val binds_statics : expr -> bool

val handler_binds_statics : continuation_handler -> bool

val handlers_bind_statics : (continuation * continuation_handler) list -> bool

val bind_params : variable list -> value list -> env -> env option

val set_closure_values :
  (function_slot * code_id) list -> (value_slot * value) list -> value list

val rule_let :
  variable ->
  flambda_kind ->
  named ->
  expr ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_let_set_of_closures :
  variable list ->
  (function_slot * code_id) list ->
  (value_slot * simple) list ->
  expr ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_let_static :
  static_binding list ->
  expr ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result
