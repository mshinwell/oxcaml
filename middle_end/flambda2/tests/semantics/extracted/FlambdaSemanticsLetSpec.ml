open Datatypes
open FlambdaContainerTypesSpec
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaPrimitiveSpec
open FlambdaSemanticsStateSpec
open FlambdaTermLanguage
open FlambdaValueSpec
open ListDef

(** val eval_value_slots : env -> (value_slot * simple) list -> (value_slot *
    value) list option **)

let rec eval_value_slots vars = function
  | [] -> Some []
  | p :: value_slots0 -> (
    let slot, s = p in
    match eval_simple vars s with
    | Some v -> (
      match eval_value_slots vars value_slots0 with
      | Some vs -> Some ((slot, v) :: vs)
      | None -> None)
    | None -> None)

(** val eval_named : static_env -> env -> named -> value option **)

let eval_named statics vars = function
  | Simple s -> eval_simple vars s
  | Prim (p, args) -> (
    match eval_simples vars args with
    | Some vs -> eval_prim statics p vs
    | None -> None)
  | Set_of_closures (code, value_slots) -> (
    match eval_value_slots vars value_slots with
    | Some vs -> Some (Value_closure (code, vs))
    | None -> None)
  | Closure_of_set (slot, function_decls, value_slots) -> (
    match lookup slot function_decls with
    | Some _ -> (
      match eval_value_slots vars value_slots with
      | Some vs -> Some (Value_closure_of_set (slot, function_decls, vs))
      | None -> None)
    | None -> None)
  | Project_value_slot (slot, closure) -> (
    match eval_simple vars closure with
    | Some v -> (
      match closure_of statics v with
      | Some called -> lookup slot (snd called)
      | None -> None)
    | None -> None)
  | Project_value_slot_from (project_from, slot, closure) -> (
    match eval_simple vars closure with
    | Some v -> project_value_slot statics project_from slot v
    | None -> None)
  | Project_function_slot (move_from, move_to, closure) -> (
    match eval_simple vars closure with
    | Some v -> project_function_slot statics move_from move_to v
    | None -> None)

(** val exec_named : static_env -> heap -> read_record -> env -> named ->
    ((value * heap) * read_record) option **)

let exec_named statics hp rd vars defining_expr =
  match defining_expr with
  | Prim (p, args) -> (
    match eval_simples vars args with
    | Some vs -> (
      match exec_prim statics hp p vs with
      | Some p0 -> Some (p0, rd)
      | None -> None)
    | None -> None)
  | _ -> (
    match eval_named statics vars defining_expr with
    | Some v -> Some ((v, hp), rd)
    | None -> None)

(** val eval_static_const : env -> static_const -> statically_allocated_value
    option **)

let eval_static_const vars = function
  | Static_const_set_of_closures (code, value_slots) -> (
    match eval_value_slots vars value_slots with
    | Some vs -> Some (Static_closure (code, vs))
    | None -> None)
  | Static_const_closure_of_set
      (slot, closure_symbols, function_decls, value_slots) -> (
    match lookup slot function_decls with
    | Some _ -> (
      match eval_value_slots vars value_slots with
      | Some vs ->
        Some (Static_closure_of_set (slot, closure_symbols, function_decls, vs))
      | None -> None)
    | None -> None)
  | Static_const_block (tag, fields) -> (
    match eval_simples vars fields with
    | Some vs -> Some (Static_block (tag, vs))
    | None -> None)
  | Static_const_boxed_number contents -> (
    match eval_simple vars contents with
    | Some v -> Some (Static_boxed_number v)
    | None -> None)
  | Static_const_immutable_string bytes -> Some (Static_string bytes)
  | Static_const_immutable_value_array elements -> (
    match eval_simples vars elements with
    | Some vs -> Some (Static_immutable_array vs)
    | None -> None)

(** val eval_static_bindings : env -> static_binding list -> static_env ->
    static_env option **)

let rec eval_static_bindings vars bindings statics =
  match bindings with
  | [] -> Some statics
  | s0 :: bindings0 -> (
    match s0 with
    | Bind_code (id, c) -> (
      match lookup id statics.static_code with
      | Some _ -> None
      | None ->
        eval_static_bindings vars bindings0
          { static_code = (id, c) :: statics.static_code;
            static_values = statics.static_values
          })
    | Bind_deleted_code _ -> eval_static_bindings vars bindings0 statics
    | Bind_symbol (s, const) -> (
      match lookup s statics.static_values with
      | Some _ -> None
      | None -> (
        match eval_static_const vars const with
        | Some allocated ->
          eval_static_bindings vars bindings0
            { static_code = statics.static_code;
              static_values = (s, allocated) :: statics.static_values
            }
        | None -> None)))

(** val set_closure_values : (function_slot * code_id) list -> (value_slot *
    value) list -> value list **)

let set_closure_values function_decls value_slots =
  map
    (fun pat ->
      let slot, _ = pat in
      Value_closure_of_set (slot, function_decls, value_slots))
    function_decls

(** val rule_let : variable -> flambda_kind -> named -> expr -> env -> cont_env
    -> static_env -> heap -> read_record -> step_result **)

let rule_let x kind defining_expr body vars conts statics hp rd =
  match exec_named statics hp rd vars defining_expr with
  | Some p ->
    let p0, rd' = p in
    let v, hp' = p0 in
    if kind_eqb (kind_of_value v) kind
    then
      Step
        { state_expr = body;
          state_vars = (x, v) :: vars;
          state_conts = conts;
          state_statics = statics;
          state_heap = hp';
          state_reads = rd'
        }
    else Undefined
  | None -> Undefined

(** val rule_let_set_of_closures : variable list -> (function_slot * code_id)
    list -> (value_slot * simple) list -> expr -> env -> cont_env -> static_env
    -> heap -> read_record -> step_result **)

let rule_let_set_of_closures bound_vars function_decls value_slots body vars
    conts statics hp rd =
  match function_decls with
  | [] -> Undefined
  | _ :: _ -> (
    match eval_value_slots vars value_slots with
    | Some vs -> (
      match
        bind_params bound_vars (set_closure_values function_decls vs) vars
      with
      | Some vars' ->
        Step
          { state_expr = body;
            state_vars = vars';
            state_conts = conts;
            state_statics = statics;
            state_heap = hp;
            state_reads = rd
          }
      | None -> Undefined)
    | None -> Undefined)

(** val rule_let_static : static_binding list -> expr -> env -> cont_env ->
    static_env -> heap -> read_record -> step_result **)

let rule_let_static bindings body vars conts statics hp rd =
  match eval_static_bindings vars bindings statics with
  | Some statics' ->
    Step
      { state_expr = body;
        state_vars = vars;
        state_conts = conts;
        state_statics = statics';
        state_heap = hp;
        state_reads = rd
      }
  | None -> Undefined
