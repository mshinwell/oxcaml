(******************************************************************************
 *                                  OxCaml                                    *
 *                                Jane Street                                 *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

module L = Lcnf
module K = Flambda_kind
module KS = Flambda_kind.With_subkind
module P = Flambda_primitive
module RE = Flambda2_simplify.Rebuilt_expr
module String_map = Misc.Stdlib.String.Map
module Int = Numbers.Int
module SCC = Strongly_connected_components.Make (Int)

type result =
  { unit : Flambda_unit.t;
    code_slot_offsets : Slot_offsets.t Code_id.Map.t;
    module_block_size : int;
    required_globals : Compilation_unit.t list
  }

let are_rebuilding = Are_rebuilding_terms.are_rebuilding

type global =
  | Function of
      { decl : L.decl;
        code_id : Code_id.t;
        function_slot : Function_slot.t;
        closure_symbol : Symbol.t
      }
  | Constant of
      { decl : L.decl;
        symbol : Symbol.t
      }
  | Imported of
      { decl : L.decl;
        closure_symbol : Symbol.t
      }  (** A function compiled from another Lean module. *)
  | Runtime of
      { decl : L.decl;
        field : int
      }
      (** A function of the Lean runtime implemented in OxCaml: a field of the
          [Lean_runtime] module. *)
  | External of
      { decl : L.decl;
        symbol : Symbol.t
      }
  | Missing_extern of
      { decl : L.decl;
        c_name : string
      }
      (** A function that the Lean runtime lacks, under
          [-lean-stub-missing-externs]: calling it fails. *)
  | Unsupported_global of string

(** A constructor with its number at run time: see [number_ctors]. *)
type ctor =
  { layout : L.ctor;
    tag : int
  }

type t =
  { machine_width : Target_system.Machine_width.t;
    compilation_unit : Compilation_unit.t;
    globals : global String_map.t;
    inductives : ctor list String_map.t;
        (** The constructors of the inductive types, by name of the type. *)
    constructors : ctor String_map.t;  (** By name of the constructor. *)
    mutable strings : (Symbol.t * string) list;
    mutable unsupported : string list
  }

type env =
  { vars : (Simple.t * L.ty) Int.Map.t;
    ctors : ctor Int.Map.t;
        (** Variables known to hold a block made by a given constructor. *)
    join_points : Continuation.t Int.Map.t;
    return_continuation : Continuation.t;
    exn_continuation : Exn_continuation.t;
    alloc_region : Variable.t;
    recursive_group : (string list * Coercion.t) option;
        (** The declarations being defined together with the current one, and
            the coercion to apply to references to their closures (which is how
            Flambda 2 tracks recursive uses). *)
    dbg : Debuginfo.t
        (** That of the declaration being translated: LCNF code has no finer
            locations. *)
  }

let mangle name =
  let buf = Buffer.create (String.length name) in
  String.iter
    (fun c ->
      match c with
      | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' -> Buffer.add_char buf c
      | '.' -> Buffer.add_string buf "__"
      | _ -> Printf.bprintf buf "_x%02x" (Char.code c))
    name;
  Buffer.contents buf

(* [Void] is only expected as the type of a parameter: see [param_arity]. *)
let kind_of_ty (ty : L.ty) : KS.t =
  match ty with
  | Object | Tobject | Tagged | Erased | Void -> KS.any_value
  | Uint8 | Uint16 | Uint32 -> KS.naked_immediate
  | Uint64 -> KS.naked_int64
  | Usize -> KS.naked_nativeint
  | Float -> KS.naked_float
  | Float32 -> KS.naked_float32

let result_arity ty = Flambda_arity.create_singletons [kind_of_ty ty]

let is_void (ty : L.ty) =
  match ty with
  | Void -> true
  | Object | Tobject | Tagged | Erased | Uint8 | Uint16 | Uint32 | Uint64
  | Usize | Float | Float32 ->
    false

(** The arity of a declaration's parameters. Parameters of type [Void] (such as
    the "world" of [IO] actions) are nullary unboxed products: they have no
    runtime representation, but still count as parameters. *)
let param_arity (params : L.binder list) : [`Complex] Flambda_arity.t =
  Flambda_arity.create
    (List.map
       (fun (param : L.binder) : _ Flambda_arity.Component_for_creation.t ->
         if is_void param.ty
         then Unboxed_product []
         else Singleton (kind_of_ty param.ty))
       params)

(** Whether a parameter of this type is passed to functions that are not
    compiled from Lean code. As in Lean's C backend, [Void] and erased
    parameters are not. *)
let is_passed_to_extern (ty : L.ty) =
  match ty with
  | Void | Erased -> false
  | Object | Tobject | Tagged | Uint8 | Uint16 | Uint32 | Uint64 | Usize | Float
  | Float32 ->
    true

(** The parameters of an extern declaration that are really passed, and the
    corresponding arguments. *)
let extern_params_and_args (params : L.binder list) args =
  List.combine params args
  |> List.filter (fun ((param : L.binder), _) -> is_passed_to_extern param.ty)
  |> List.split

(** Drops the arguments that correspond to [Void] parameters. *)
let non_void_args (params : L.binder list) args =
  List.combine params args
  |> List.filter_map (fun ((param : L.binder), arg) ->
      if is_void param.ty then None else Some arg)

let target_int t n = Target_ocaml_int.of_int t.machine_width n

let tagged_int t n =
  Simple.const (Reg_width_const.tagged_immediate (target_int t n))

let zero_of_ty t (ty : L.ty) =
  match ty with
  | Object | Tobject | Tagged | Erased | Void -> tagged_int t 0
  | Uint8 | Uint16 | Uint32 ->
    Simple.const (Reg_width_const.naked_immediate (target_int t 0))
  | Uint64 -> Simple.const (Reg_width_const.naked_int64 0L)
  | Usize ->
    Simple.const
      (Reg_width_const.naked_nativeint (Targetint_32_64.zero t.machine_width))
  | Float ->
    Simple.const
      (Reg_width_const.naked_float Numeric_types.Float_by_bit_pattern.zero)
  | Float32 ->
    Simple.const
      (Reg_width_const.naked_float32 Numeric_types.Float32_by_bit_pattern.zero)

let unsupported t fmt =
  Format.kasprintf
    (fun msg ->
      if not (List.mem msg t.unsupported)
      then t.unsupported <- msg :: t.unsupported;
      RE.create_invalid (Message ("Unsupported LCNF: " ^ msg)))
    fmt

let find_var env var =
  match Int.Map.find_opt var env.vars with
  | Some binding -> binding
  | None -> Misc.fatal_errorf "LCNF: unbound variable %d" var

let simple_of_var env var = fst (find_var env var)

let simple_of_arg t env (arg : L.arg) =
  match arg with
  | Var var -> simple_of_var env var
  | Erased_arg -> tagged_int t 0

let add_var env (binder : L.binder) simple =
  { env with vars = Int.Map.add binder.var (simple, binder.ty) env.vars }

let cost_metrics_of_named t (named : Flambda.Named.t) =
  match named with
  | Simple simple -> Cost_metrics.from_size (Code_size.simple simple)
  | Prim (prim, _) ->
    Cost_metrics.from_size (Code_size.prim ~machine_width:t.machine_width prim)
  | Set_of_closures _ | Static_consts _ | Rec_info _ -> Cost_metrics.zero

let create_let t bound named ~body =
  RE.create_let are_rebuilding bound (Or_null.this named) ~body
    ~free_names_of_defining_expr:(Flambda.Named.free_names named)
    ~cost_metrics_of_defining_expr:(cost_metrics_of_named t named)

let bind_prim t env name prim ~(body : Simple.t -> RE.t) =
  let var = Variable.create name (P.result_kind' prim) in
  let bound =
    Bound_pattern.singleton
      (Bound_var.create var Flambda_debug_uid.none Name_mode.normal)
  in
  let body = body (Simple.var var) in
  create_let t bound (Flambda.Named.create_prim prim env.dbg) ~body

let create_static_let t patterns static_consts ~body =
  create_let t
    (Bound_pattern.static (Bound_static.create patterns))
    (Flambda.Named.create_static_consts
       (Flambda.Static_const_group.create static_consts))
    ~body

let static_block fields =
  Flambda.Static_const_or_code.create_static_const
    (Static_const.block Tag.Scannable.zero Immutable Value_only
       (List.map
          (fun field -> Simple.With_debuginfo.create field Debuginfo.none)
          fields))

let heap env = Alloc_mode.For_allocations.heap ~alloc_region:env.alloc_region

(* Lean's [box] and [unbox]. Small unsigned integers are tagged; other scalars
   use the OxCaml boxed representations. *)

let bind_boxed t env (ty : L.ty) simple ~body =
  let box boxable =
    bind_prim t env "boxed"
      (Unary (Box_number (boxable, heap env), simple))
      ~body
  in
  match ty with
  | Object | Tobject | Tagged | Erased | Void -> body simple
  | Uint8 | Uint16 | Uint32 ->
    bind_prim t env "tagged" (Unary (Tag_immediate, simple)) ~body
  | Uint64 -> box Naked_int64
  | Usize -> box Naked_nativeint
  | Float -> box Naked_float
  | Float32 -> box Naked_float32

let bind_unboxed t env (ty : L.ty) simple ~body =
  let unbox boxable =
    bind_prim t env "unboxed" (Unary (Unbox_number boxable, simple)) ~body
  in
  match ty with
  | Object | Tobject | Tagged | Erased | Void -> body simple
  | Uint8 | Uint16 | Uint32 ->
    bind_prim t env "untagged" (Unary (Untag_immediate, simple)) ~body
  | Uint64 -> unbox Naked_int64
  | Usize -> unbox Naked_nativeint
  | Float -> unbox Naked_float
  | Float32 -> unbox Naked_float32

let ctor_is_block (ctor : L.ctor) =
  ctor.size > 0 || ctor.usize > 0 || ctor.ssize > 0

(** Constructors are numbered as OxCaml numbers them: those without fields are
    immediates, the others are blocks, and the number of a constructor is its
    position among the constructors of its type that are of the same kind. *)
let ctor_tag (ctors : L.ctor list) (ctor : L.ctor) =
  let same_kind_before (other : L.ctor) =
    other.cidx < ctor.cidx
    && Bool.equal (ctor_is_block other) (ctor_is_block ctor)
  in
  List.length (List.filter same_kind_before ctors)

let number_ctors (inductive : L.inductive) =
  List.map
    (fun layout -> { layout; tag = ctor_tag inductive.ctors layout })
    inductive.ctors

let find_ctor t name = String_map.find_opt name t.constructors

(** All constructors of a type; none if the type is not in the table. *)
let ctors_of_type t type_name =
  Option.value (String_map.find_opt type_name t.inductives) ~default:[]

let sorted_scalars (ctor : L.ctor) =
  List.sort
    (fun (offset1, _) (offset2, _) -> Int.compare offset1 offset2)
    ctor.scalars

(** The unboxed fields of a constructor in the order they are stored, which is
    after the pointer fields: the word-sized ones, then the others by byte
    offset in Lean's layout. *)
let unboxed_field_types (ctor : L.ctor) : L.ty list =
  List.init ctor.usize (fun _ : L.ty -> Usize)
  @ List.map snd (sorted_scalars ctor)

let flat_suffix_element (ty : L.ty) : K.Flat_suffix_element.t =
  match ty with
  | Uint8 | Uint16 | Uint32 -> Naked_immediate
  | Uint64 -> Naked_int64
  | Usize -> Naked_nativeint
  | Float -> Naked_float
  | Float32 -> Naked_float32
  | Object | Tobject | Tagged | Erased | Void ->
    Misc.fatal_error "LCNF: boxed type for an unboxed constructor field"

(** A constructor with unboxed fields is a mixed block. *)
let mixed_shape (ctor : L.ctor) =
  match unboxed_field_types ctor with
  | [] -> None
  | _ :: _ as types ->
    Some
      (K.Mixed_block_shape.from_prefix_size_and_suffix_elements ctor.size
         (List.map flat_suffix_element types))

(** The field holding the scalar at byte [offset] of the scalar area. *)
let scalar_field (ctor : L.ctor) ~offset =
  let rec find index = function
    | [] -> None
    | (offset', ty) :: rest ->
      if Int.equal offset offset'
      then Some (index, ty)
      else find (index + 1) rest
  in
  find (ctor.size + ctor.usize) (sorted_scalars ctor)

(** Loads a pointer field. [ctor] is the constructor of the block, if known; it
    is always known for blocks with unboxed fields. *)
let block_load t ?(ctor : ctor option) ~field block : P.t =
  let values : P.Block_access_kind.t =
    Values { tag = Unknown; size = Unknown; field_kind = Any_value }
  in
  let kind : P.Block_access_kind.t =
    match
      Option.bind ctor (fun ctor ->
          Option.map (fun s -> ctor, s) (mixed_shape ctor.layout))
    with
    | None -> values
    | Some (ctor, shape) ->
      Mixed
        { tag = Known (Tag.Scannable.create_exn ctor.tag);
          size = Unknown;
          field_kind = Value_prefix Any_value;
          shape
        }
  in
  Unary (Block_load { kind; mut = Immutable; field = target_int t field }, block)

(** Loads an unboxed field of a constructor. *)
let unboxed_load t (ctor : ctor) ~field ~(ty : L.ty) block : P.t option =
  Option.map
    (fun shape : P.t ->
      Unary
        ( Block_load
            { kind =
                Mixed
                  { tag = Known (Tag.Scannable.create_exn ctor.tag);
                    size = Unknown;
                    field_kind = Flat_suffix (flat_suffix_element ty);
                    shape
                  };
              mut = Immutable;
              field = target_int t field
            },
          block ))
    (mixed_shape ctor.layout)

let string_symbol t contents =
  match List.find_opt (fun (_, s) -> String.equal s contents) t.strings with
  | Some (symbol, _) -> symbol
  | None ->
    let symbol =
      Symbol.create t.compilation_unit
        (Linkage_name.of_string
           (Printf.sprintf "lean_string_%d" (List.length t.strings)))
    in
    t.strings <- (symbol, contents) :: t.strings;
    symbol

let apply_cont cont args =
  RE.create_apply_cont ~is_cold:false
    (Flambda.Apply_cont.create cont ~args ~dbg:Debuginfo.none)

let let_cont cont params ~handler ~body =
  let handler =
    RE.Continuation_handler.create
      (Bound_parameters.create params)
      ~handler ~is_exn_handler:false
  in
  RE.create_non_recursive_let_cont are_rebuilding cont handler ~body

let fresh_param name kind =
  let var = Variable.create name (KS.kind kind) in
  var, Bound_parameter.create var kind Flambda_debug_uid.none

(** Returns [None] for natural numbers that do not fit in an immediate. *)
let literal t (lit : L.lit) =
  match lit with
  | Nat n -> Option.map (tagged_int t) (int_of_string_opt n)
  | Str s -> Some (Simple.symbol (string_symbol t s))
  | U8 n | U16 n | U32 n ->
    Some (Simple.const (Reg_width_const.naked_immediate (target_int t n)))
  | U64 n -> Some (Simple.const (Reg_width_const.naked_int64 n))
  | Usize_lit n ->
    Some
      (Simple.const
         (Reg_width_const.naked_nativeint
            (Targetint_32_64.of_int64 t.machine_width n)))

(** Binds parameters to fresh variables. Parameters of type [Void] have no
    variable; Lean replaces their uses by "erased", so they are bound to that.
*)
let bind_params t env (params : L.binder list) =
  let env, bound =
    List.fold_left
      (fun (env, bound) (param : L.binder) ->
        if is_void param.ty
        then add_var env param (tagged_int t 0), bound
        else
          let var, bound_param = fresh_param param.hint (kind_of_ty param.ty) in
          add_var env param (Simple.var var), bound_param :: bound)
      (env, []) params
  in
  env, List.rev bound

let known_ctor env var (ctor : ctor) =
  if ctor_is_block ctor.layout
  then { env with ctors = Int.Map.add var ctor env.ctors }
  else env

(* The runtime *)

let runtime_unit =
  Compilation_unit.create Compilation_unit.Prefix.empty
    (Compilation_unit.Name.of_string "Lean_runtime")

let runtime_symbol =
  lazy
    (Flambda2_import.Symbol.for_compilation_unit runtime_unit
    |> Symbol.create_wrapped)

(** The position in the [Lean_runtime] module of the OxCaml implementation of a
    runtime function, if there is one. *)
let runtime_field name =
  let lid : Longident.t =
    Ldot
      (Location.mknoloc (Longident.Lident "Lean_runtime"), Location.mknoloc name)
  in
  match Env.find_value_by_name lid (Lazy.force Env.initial) with
  | exception Not_found -> None
  | path, _ -> (
    let env = Lazy.force Env.initial in
    match Env.find_value_address ~loc:Location.none path env with
    | Adot (Aunit _, _, field) -> Some field
    | Adot ((Alocal _ | Adot _), _, _) | Aunit _ | Alocal _ -> None)

(* Applications *)

type callee =
  | Closure of Simple.t
  | Runtime_field of int

type call =
  { callee : callee;
    call_kind : Call_kind.t;
    args : Simple.t list;
    args_arity : [`Complex] Flambda_arity.t;
    result : L.ty;
    returns : bool
        (** If not, the callee is an OxCaml function that only raises. It is
            called as a function that returns a value, so that nothing is
            deduced from the call, and that value is dropped. *)
  }

type application =
  | Call of call
  | Closure_value of callee
      (** A partial application to no arguments: just the closure. *)
  | Load_constant of
      { symbol : Symbol.t;
        ty : L.ty
      }
  | Unsupported_application of string

let simples_of_args t env args = List.map (simple_of_arg t env) args

let closure_reference env name closure_symbol =
  let closure = Simple.symbol closure_symbol in
  match env.recursive_group with
  | Some (names, coercion) when List.mem name names ->
    Simple.apply_coercion closure coercion
  | Some _ | None -> closure

(** A call to a closure about which nothing is known. Lean ensures that such
    calls only pass and return boxed values. *)
let closure_call' ~callee args =
  { callee;
    call_kind = Call_kind.indirect_function_call_unknown_arity;
    args;
    args_arity =
      Flambda_arity.create_singletons (List.map (fun _ -> KS.any_value) args);
    result = Tobject;
    returns = true
  }

let closure_call ~callee args = Call (closure_call' ~callee args)

(** A call to a function of another unit. Simplify makes it a direct call when
    that unit's .cmx file is available. *)
let imported_call closure_symbol (decl : L.decl) args =
  Call
    { callee = Closure (Simple.symbol closure_symbol);
      call_kind = Call_kind.indirect_function_call_known_arity ~code_ids:Unknown;
      args = non_void_args decl.params args;
      args_arity = param_arity decl.params;
      result = decl.result;
      returns = true
    }

let direct_call ~callee code_id (decl : L.decl) args =
  Call
    { callee = Closure callee;
      call_kind = Call_kind.direct_function_call code_id;
      args = non_void_args decl.params args;
      args_arity = param_arity decl.params;
      result = decl.result;
      returns = true
    }

(** A call to a C function. *)
let c_call symbol (decl : L.decl) args =
  let params, args = extern_params_and_args decl.params args in
  Call
    { callee = Closure (Simple.symbol symbol);
      call_kind =
        Call_kind.c_call ~needs_caml_c_call:true ~is_c_builtin:false
          ~effects:Arbitrary_effects ~coeffects:Has_coeffects
          ~fat_ptr_arg_starts:[];
      args;
      args_arity = param_arity params;
      result = decl.result;
      returns = true
    }

(** A call to a function of the Lean runtime that is implemented in OxCaml.
    Unboxed scalars are passed as such. A function with no parameter that is
    really passed takes a unit value. *)
let runtime_call t field (decl : L.decl) args =
  let args, args_arity =
    match extern_params_and_args decl.params args with
    | _, [] -> [tagged_int t 0], Flambda_arity.create_singletons [KS.any_value]
    | params, (_ :: _ as args) -> args, param_arity params
  in
  Call
    { callee = Runtime_field field;
      call_kind = Call_kind.indirect_function_call_known_arity ~code_ids:Unknown;
      args;
      args_arity;
      result = decl.result;
      returns = true
    }

(** What stands for a function that the runtime lacks: a call of the runtime
    function [stub] on the name of the missing one. *)
let missing_extern_call t ~stub ~c_name ~result ~returns =
  match runtime_field stub with
  | None -> Unsupported_application ("the Lean runtime lacks " ^ stub)
  | Some field ->
    Call
      { (closure_call' ~callee:(Runtime_field field)
           [Simple.symbol (string_symbol t c_name)])
        with
        result;
        returns
      }

(** Whether a function takes and returns only boxed values. *)
let is_boxed_only (decl : L.decl) =
  (not (L.ty_is_scalar decl.result))
  && List.for_all
       (fun (param : L.binder) ->
         not (L.ty_is_scalar param.ty || is_void param.ty))
       decl.params

(** Whether a runtime function can be used as a closure by Lean code, which
    passes every parameter of the Lean declaration. *)
let is_closure_compatible (decl : L.decl) =
  is_boxed_only decl
  && List.for_all
       (fun (param : L.binder) -> is_passed_to_extern param.ty)
       decl.params

let full_application t env name args =
  let args = simples_of_args t env args in
  let check_arity (decl : L.decl) call =
    if List.compare_lengths args decl.params = 0
    then call ()
    else Unsupported_application ("wrong number of arguments for " ^ name)
  in
  match String_map.find_opt name t.globals with
  | Some (Function { decl; code_id; closure_symbol; function_slot = _ }) ->
    check_arity decl (fun () ->
        let callee = closure_reference env name closure_symbol in
        direct_call ~callee code_id decl args)
  | Some (Constant { decl; symbol }) ->
    check_arity decl (fun () -> Load_constant { symbol; ty = decl.result })
  | Some (Imported { decl; closure_symbol }) ->
    check_arity decl (fun () -> imported_call closure_symbol decl args)
  | Some (Runtime { decl; field }) ->
    check_arity decl (fun () -> runtime_call t field decl args)
  | Some (External { decl; symbol }) ->
    check_arity decl (fun () -> c_call symbol decl args)
  | Some (Missing_extern { decl; c_name }) ->
    check_arity decl (fun () ->
        missing_extern_call t ~stub:"lean_missing_extern" ~c_name
          ~result:decl.result ~returns:false)
  | Some (Unsupported_global reason) ->
    Unsupported_application (name ^ ": " ^ reason)
  | None -> Unsupported_application ("unknown declaration " ^ name)

let partial_application t env name args =
  let apply callee =
    match args with
    | [] -> Closure_value callee
    | _ :: _ -> closure_call ~callee (simples_of_args t env args)
  in
  match String_map.find_opt name t.globals with
  | Some (Function { closure_symbol; _ }) ->
    apply (Closure (closure_reference env name closure_symbol))
  | Some (Imported { decl; closure_symbol }) when is_boxed_only decl ->
    apply (Closure (Simple.symbol closure_symbol))
  | Some (Runtime { decl; field }) when is_closure_compatible decl ->
    apply (Runtime_field field)
  | Some (Missing_extern { c_name; decl = _ }) ->
    (* The closure fails when it is called, so the arguments are dropped. *)
    missing_extern_call t ~stub:"lean_missing_extern_closure" ~c_name
      ~result:Tobject ~returns:true
  | Some
      (Imported _ | Runtime _ | Constant _ | External _ | Unsupported_global _)
  | None ->
    Unsupported_application ("partial application of " ^ name)

let closure_application t env closure args =
  closure_call
    ~callee:(Closure (simple_of_var env closure))
    (simples_of_args t env args)

let application t env (value : L.value) =
  match value with
  | Fap (name, args) -> Some (full_application t env name args)
  | Pap (name, args) -> Some (partial_application t env name args)
  | Ap (closure, args) -> Some (closure_application t env closure args)
  | Lit _ | Erased_value | Mk _ | Plain_object _ | Oproj _ | Uproj _ | Sproj _
  | Box _ | Unbox _ | Ctor_index _ | Unsupported_value _ ->
    None

let bind_callee t env callee ~body =
  match callee with
  | Closure closure -> body closure
  | Runtime_field field ->
    bind_prim t env "runtime"
      (block_load t ~field (Simple.symbol (Lazy.force runtime_symbol)))
      ~body

let create_apply t env { callee; call_kind; args; args_arity; result; returns }
    ~continuation =
  let apply ~continuation ~result =
    bind_callee t env callee ~body:(fun callee ->
        let apply =
          Flambda.Apply.create ~callee:(Some callee)
            ~continuation:(Return continuation) env.exn_continuation ~args
            ~args_arity ~return_arity:(result_arity result) ~call_kind
            ~return_mode:
              (Alloc_mode.For_applications.not_alloc_stack
                 ~alloc_region:env.alloc_region)
            env.dbg ~callsite_counter:None ~inlined:Default_inlined
            ~inlining_state:(Inlining_state.default ~round:0)
            ~probe:None ~position:Normal ~yielding:May_yield
            ~relative_history:Inlining_history.Relative.empty
        in
        RE.create_apply are_rebuilding ~is_cold:false apply)
  in
  if returns
  then apply ~continuation ~result
  else
    let raised = Continuation.create ~name:"raised" () in
    let _, param = fresh_param "raised" KS.any_value in
    let_cont raised [param]
      ~handler:(apply_cont continuation [zero_of_ty t result])
      ~body:(apply ~continuation:raised ~result:Tobject)

(* Matching on constructors *)

type shape =
  | Immediate
  | Block

(** Where to go, and with what arguments, for a constructor. *)
type arm =
  { cidx : int;
    tag : int;
    shape : shape;
    cont : Continuation.t;
    args : Simple.t list
  }

let arm_of_ctor (ctor : ctor) cont args =
  let shape = if ctor_is_block ctor.layout then Block else Immediate in
  { cidx = ctor.layout.cidx; tag = ctor.tag; shape; cont; args }

let arms_of_shape arms (shape : shape) =
  List.filter
    (fun arm ->
      match shape, arm.shape with
      | Immediate, Immediate | Block, Block -> true
      | Immediate, Block | Block, Immediate -> false)
    arms

(** The arms of a match: those for the constructors it names, then, if it has a
    default, one for each other constructor of the type. Returns [None] if the
    latter are needed but the constructors of the type are not known. *)
let match_arms ~(all_ctors : ctor list) ~explicit_arms ~default_cont =
  let is_explicit (ctor : ctor) =
    List.exists (fun arm -> Int.equal arm.cidx ctor.layout.cidx) explicit_arms
  in
  match default_cont, all_ctors with
  | None, _ -> Some explicit_arms
  | Some _, [] -> None
  | Some cont, _ :: _ ->
    let default_arms =
      List.filter_map
        (fun ctor ->
          if is_explicit ctor then None else Some (arm_of_ctor ctor cont []))
        all_ctors
    in
    Some (explicit_arms @ default_arms)

(** Switches on [scrutinee], which holds the [discriminant] of an arm. *)
let switch t ~scrutinee ~(discriminant : arm -> int) arms =
  match arms with
  | [] -> unsupported t "match with no alternatives"
  | [arm] -> apply_cont arm.cont arm.args
  | _ :: _ :: _ ->
    let arms =
      List.fold_left
        (fun arms arm ->
          Target_ocaml_int.Map.add
            (target_int t (discriminant arm))
            (Switch_arm.from_apply_cont
               (Flambda.Apply_cont.create arm.cont ~args:arm.args
                  ~dbg:Debuginfo.none))
            arms)
        Target_ocaml_int.Map.empty arms
    in
    RE.create_switch are_rebuilding ~is_cold:false
      (Flambda.Switch.create ~condition_dbg:Debuginfo.none ~scrutinee ~arms)

(** Switches on the result of [prim], unless there is only one arm. *)
let switch_on_prim t env name prim arms =
  match arms with
  | [arm] -> apply_cont arm.cont arm.args
  | [] | _ :: _ :: _ ->
    bind_prim t env name prim ~body:(fun scrutinee ->
        switch t ~scrutinee ~discriminant:(fun arm -> arm.tag) arms)

(** Jumps to the arm for the constructor of [scrutinee]. A scalar holds the
    constructor index; otherwise constructors without fields are immediates
    holding the index and the others are blocks tagged with it. *)
let dispatch t env ~scrutinee ~(ty : L.ty) arms =
  if L.ty_is_scalar ty
  then switch t ~scrutinee ~discriminant:(fun arm -> arm.cidx) arms
  else
    let on_immediate =
      switch_on_prim t env "ctor_index" (Unary (Untag_immediate, scrutinee))
    in
    let on_block = switch_on_prim t env "tag" (Unary (Get_tag, scrutinee)) in
    match arms_of_shape arms Immediate, arms_of_shape arms Block with
    | immediates, [] -> on_immediate immediates
    | [], blocks -> on_block blocks
    | (_ :: _ as immediates), (_ :: _ as blocks) ->
      let immediate_cont = Continuation.create ~name:"is_immediate" () in
      let block_cont = Continuation.create ~name:"is_block" () in
      let is_int_arms =
        [ { cidx = 0; tag = 0; shape = Immediate; cont = block_cont; args = [] };
          { cidx = 1;
            tag = 1;
            shape = Immediate;
            cont = immediate_cont;
            args = []
          } ]
      in
      let_cont immediate_cont [] ~handler:(on_immediate immediates)
        ~body:
          (let_cont block_cont [] ~handler:(on_block blocks)
             ~body:
               (switch_on_prim t env "is_int"
                  (Unary (Is_int { variant_only = true }, scrutinee))
                  is_int_arms))

(* Allocation of constructors *)

let field_value t fields key ~(ty : L.ty) =
  match List.assoc_opt key fields with
  | Some value -> ty, value
  | None -> ty, zero_of_ty t ty

(** Allocates a block for [ctor]: the pointer fields, then the word-sized
    scalars given by [usets] (indexed by field), then the other scalars given by
    [ssets] (indexed by byte offset). *)
let make_block t env ({ layout = ctor; tag } : ctor) obj_args ~usets ~ssets
    ~body =
  let usize_fields =
    List.init ctor.usize (fun i ->
        field_value t usets (ctor.size + i) ~ty:Usize)
  in
  let scalar_fields =
    List.map
      (fun (offset, ty) -> field_value t ssets offset ~ty)
      (sorted_scalars ctor)
  in
  if List.compare_length_with obj_args ctor.size <> 0
  then unsupported t "constructor %s: wrong number of fields" ctor.ctor_name
  else
    let tag = Tag.Scannable.create_exn tag in
    let block_kind : P.Block_kind.t =
      match mixed_shape ctor with
      | Some shape -> Mixed (tag, shape)
      | None -> Values (tag, List.map (fun _ -> KS.any_value) obj_args)
    in
    let fields = obj_args @ List.map snd (usize_fields @ scalar_fields) in
    bind_prim t env "block"
      (Variadic (Make_block (block_kind, Immutable, heap env), fields))
      ~body

(** Binds [binder] to a new block for [ctor]. *)
let bind_block t env (binder : L.binder) (ctor : ctor) args ~usets ~ssets
    ~(body : env -> RE.t) =
  make_block t env ctor (simples_of_args t env args) ~usets ~ssets
    ~body:(fun block ->
      body (known_ctor (add_var env binder block) binder.var ctor))

(** The scalar fields of a constructor are set by instructions following the
    allocation, possibly with boxing operations in between. This splits the code
    after the allocation bound to [block] into those operations, the fields set,
    and the remaining code. *)
let split_scalar_initialisation ~block (k : L.code) =
  let rec split (k : L.code) hoisted usets ssets =
    let stop () = List.rev hoisted, usets, ssets, k in
    match k with
    | Uset (block', index, value, k') ->
      if Int.equal block block'
      then split k' hoisted ((index, value) :: usets) ssets
      else stop ()
    | Sset (block', _, offset, value, _, k') ->
      if Int.equal block block'
      then split k' hoisted usets ((offset, value) :: ssets)
      else stop ()
    | Let (binder, value, k') -> (
      match value with
      | Lit _ | Box _ | Unbox _ ->
        split k' ((binder, value) :: hoisted) usets ssets
      | Erased_value | Ap _ | Mk _ | Plain_object _ | Oproj _ | Uproj _
      | Sproj _ | Fap _ | Pap _ | Ctor_index _ | Unsupported_value _ ->
        stop ())
    | Jp _ | Jmp _ | Cases _ | Ret _ | Unreach | Unsupported _ -> stop ()
  in
  split k [] [] []

(* Code *)

let is_return_of (k : L.code) var =
  match k with
  | Ret var' -> Int.equal var var'
  | Let _ | Jp _ | Jmp _ | Cases _ | Unreach | Uset _ | Sset _ | Unsupported _
    ->
    false

let rec code t env (c : L.code) : RE.t =
  match c with
  | Let (binder, value, k) -> let_ t env binder value k
  | Jp (join_point, params, handler, k) ->
    let cont = Continuation.create ~name:"jp" () in
    let handler_env, params = bind_params t env params in
    let handler = code t handler_env handler in
    let env =
      { env with join_points = Int.Map.add join_point cont env.join_points }
    in
    let_cont cont params ~handler ~body:(code t env k)
  | Jmp (join_point, args) -> (
    match Int.Map.find_opt join_point env.join_points with
    | Some cont -> apply_cont cont (simples_of_args t env args)
    | None -> Misc.fatal_errorf "LCNF: unbound join point %d" join_point)
  | Cases (var, type_name, alts) -> cases t env var type_name alts
  | Ret var -> apply_cont env.return_continuation [simple_of_var env var]
  | Unreach -> RE.create_invalid (Message "LCNF unreach")
  | Uset _ | Sset _ ->
    unsupported t "scalar field update not following an allocation"
  | Unsupported reason -> unsupported t "%s" reason

and let_ t env (binder : L.binder) (value : L.value) (k : L.code) : RE.t =
  let default () =
    bind_value t env binder value ~body:(fun env -> code t env k)
  in
  match value with
  | Mk (name, args) -> (
    match find_ctor t name with
    | Some ctor when ctor.layout.usize > 0 || ctor.layout.ssize > 0 ->
      let_block_with_scalars t env binder ctor args k
    | Some _ | None -> default ())
  | Fap _ | Pap _ | Ap _ | Lit _ | Erased_value | Plain_object _ | Oproj _
  | Uproj _ | Sproj _ | Box _ | Unbox _ | Ctor_index _ | Unsupported_value _
    -> (
    match application t env value with
    | Some (Call call) when is_return_of k binder.var ->
      (* A tail call. *)
      create_apply t env call ~continuation:env.return_continuation
    | Some
        (Call _ | Closure_value _ | Load_constant _ | Unsupported_application _)
    | None ->
      default ())

and let_block_with_scalars t env (binder : L.binder) ctor args k =
  let hoisted, usets, ssets, k =
    split_scalar_initialisation ~block:binder.var k
  in
  let rec bind_hoisted env = function
    | (binder', value) :: hoisted ->
      bind_value t env binder' value ~body:(fun env -> bind_hoisted env hoisted)
    | [] ->
      let resolve = List.map (fun (key, var) -> key, simple_of_var env var) in
      bind_block t env binder ctor args ~usets:(resolve usets)
        ~ssets:(resolve ssets) ~body:(fun env -> code t env k)
  in
  bind_hoisted env hoisted

and bind_value t env (binder : L.binder) (value : L.value) ~(body : env -> RE.t)
    : RE.t =
  let define simple = body (add_var env binder simple) in
  let known_ctor block name : ctor option =
    match Option.bind name (find_ctor t) with
    | Some _ as ctor -> ctor
    | None -> Int.Map.find_opt block env.ctors
  in
  let load_unboxed ~field block ctor ~ty =
    match known_ctor block ctor with
    | None -> unsupported t "scalar projection from an unknown constructor"
    | Some (ctor : ctor) -> (
      match unboxed_load t ctor ~field ~ty (simple_of_var env block) with
      | None ->
        unsupported t "constructor %s has no unboxed fields"
          ctor.layout.ctor_name
      | Some prim -> bind_prim t env binder.hint prim ~body:define)
  in
  let bind_application (application : application) =
    match application with
    | Call call ->
      let cont = Continuation.create ~name:"k" () in
      let var, param = fresh_param binder.hint (kind_of_ty call.result) in
      let_cont cont [param]
        ~handler:(define (Simple.var var))
        ~body:(create_apply t env call ~continuation:cont)
    | Closure_value callee -> bind_callee t env callee ~body:define
    | Load_constant { symbol; ty } ->
      bind_prim t env binder.hint
        (block_load t ~field:0 (Simple.symbol symbol))
        ~body:(fun boxed -> bind_unboxed t env ty boxed ~body:define)
    | Unsupported_application reason -> unsupported t "%s" reason
  in
  match value with
  | Lit lit -> (
    match literal t lit, lit with
    | Some simple, _ -> define simple
    | None, Nat digits -> (
      match runtime_field "lean_cstr_to_nat" with
      | None -> unsupported t "natural number literal needing a bignum"
      | Some field ->
        bind_application
          (closure_call ~callee:(Runtime_field field)
             [Simple.symbol (string_symbol t digits)]))
    | None, (Str _ | U8 _ | U16 _ | U32 _ | U64 _ | Usize_lit _) ->
      unsupported t "literal")
  | Erased_value -> define (tagged_int t 0)
  | Mk (name, args) -> (
    match find_ctor t name with
    | None -> unsupported t "unknown constructor %s" name
    | Some ctor ->
      if ctor_is_block ctor.layout
      then bind_block t env binder ctor args ~usets:[] ~ssets:[] ~body
      else define (tagged_int t ctor.tag))
  | Plain_object (tag, args) ->
    let fields = simples_of_args t env args in
    let block_kind : P.Block_kind.t =
      Values
        (Tag.Scannable.create_exn tag, List.map (fun _ -> KS.any_value) fields)
    in
    bind_prim t env binder.hint
      (Variadic (Make_block (block_kind, Immutable, heap env), fields))
      ~body:define
  | Ctor_index (type_name, var, otherwise) -> (
    match ctors_of_type t type_name with
    | [] -> bind_value t env binder otherwise ~body
    | _ :: _ as ctors -> ctor_index t env binder var ctors ~body)
  | Oproj (field, block, ctor) ->
    bind_prim t env binder.hint
      (block_load t ?ctor:(known_ctor block ctor) ~field
         (simple_of_var env block))
      ~body:define
  | Uproj (field, block, ctor) -> load_unboxed ~field block ctor ~ty:Usize
  | Sproj (_, offset, block, ctor) -> (
    match known_ctor block ctor with
    | None -> unsupported t "scalar projection from an unknown constructor"
    | Some (ctor : ctor) -> (
      match scalar_field ctor.layout ~offset with
      | None ->
        unsupported t "constructor %s has no scalar at offset %d"
          ctor.layout.ctor_name offset
      | Some (field, ty) ->
        load_unboxed ~field block (Some ctor.layout.ctor_name) ~ty))
  | Box (ty, var) -> bind_boxed t env ty (simple_of_var env var) ~body:define
  | Unbox var ->
    bind_unboxed t env binder.ty (simple_of_var env var) ~body:define
  | Unsupported_value reason -> unsupported t "%s" reason
  | Fap (name, args) -> bind_application (full_application t env name args)
  | Pap (name, args) -> bind_application (partial_application t env name args)
  | Ap (closure, args) ->
    bind_application (closure_application t env closure args)

(** Binds [binder] to the index of the constructor of [var] among [ctors], all
    the constructors of its type, as a natural number. *)
and ctor_index t env (binder : L.binder) var ctors ~(body : env -> RE.t) : RE.t
    =
  let scrutinee, ty = find_var env var in
  let cont = Continuation.create ~name:"ctor_index" () in
  let index, param = fresh_param binder.hint KS.any_value in
  let arms =
    List.map
      (fun (ctor : ctor) ->
        arm_of_ctor ctor cont [tagged_int t ctor.layout.cidx])
      ctors
  in
  let_cont cont [param]
    ~handler:(body (add_var env binder (Simple.var index)))
    ~body:(dispatch t env ~scrutinee ~ty arms)

and cases t env var type_name (alts : L.alt list) : RE.t =
  let scrutinee, ty = find_var env var in
  let explicit =
    List.filter_map
      (function
        | L.Alt (name, k) ->
          Some
            (Option.map
               (fun ctor -> ctor, k, Continuation.create ~name:"alt" ())
               (find_ctor t name))
        | L.Default _ -> None)
      alts
    |> Misc.Stdlib.List.some_if_all_elements_are_some
  in
  let default =
    List.find_map
      (function
        | L.Default k -> Some (k, Continuation.create ~name:"default" ())
        | L.Alt _ -> None)
      alts
  in
  let all_ctors =
    match type_name with None -> [] | Some name -> ctors_of_type t name
  in
  let arms explicit =
    match_arms ~all_ctors
      ~explicit_arms:
        (List.map (fun (ctor, _, cont) -> arm_of_ctor ctor cont []) explicit)
      ~default_cont:(Option.map snd default)
  in
  match explicit, Option.bind explicit arms with
  | None, _ -> unsupported t "match on an unknown constructor"
  | Some _, None -> unsupported t "match with a default on an unknown type"
  | Some explicit, Some arms ->
    let body = dispatch t env ~scrutinee ~ty arms in
    let body =
      match default with
      | None -> body
      | Some (k, cont) -> let_cont cont [] ~handler:(code t env k) ~body
    in
    List.fold_left
      (fun body (ctor, k, cont) ->
        let_cont cont [] ~handler:(code t (known_ctor env var ctor) k) ~body)
      body explicit

(* Declarations *)

let initial_env ~return_continuation ~exn_handler ~alloc_region ~recursive_group
    ~dbg =
  { vars = Int.Map.empty;
    ctors = Int.Map.empty;
    join_points = Int.Map.empty;
    return_continuation;
    exn_continuation = Exn_continuation.create ~exn_handler ~extra_args:[];
    alloc_region;
    recursive_group;
    dbg
  }

let lean_location (loc : L.location) : Location.t =
  let position ~line ~column : Lexing.position =
    { pos_fname = loc.file; pos_lnum = line; pos_bol = 0; pos_cnum = column }
  in
  { loc_start = position ~line:loc.line ~column:loc.column;
    loc_end = position ~line:loc.end_line ~column:loc.end_column;
    loc_ghost = false
  }

(** The location of a declaration, in a scope named after it, so that backtraces
    and inlined frames name the Lean declaration. *)
let decl_debuginfo t (decl : L.decl) =
  match decl.loc with
  | None -> Debuginfo.none
  | Some loc ->
    let module S = Debuginfo.Scoped_location in
    let scopes =
      S.enter_value_definition
        ~scopes:
          (S.enter_compilation_unit ~scopes:S.empty_scopes t.compilation_unit)
        ~assume_zero_alloc:Zero_alloc_utils.Assume_info.none
        (Ident.create_local decl.name)
    in
    Debuginfo.from_location (S.of_location ~scopes (lean_location loc))

(** Lean's [@[inline]] is only followed for functions that are not recursive.
    Lean has already done what [@[macro_inline]] and [@[inline_if_reduce]] ask
    for. *)
let inline_attribute (decl : L.decl) ~(recursive : Recursive.t) :
    Inline_attribute.t =
  match decl.inline, recursive with
  | Noinline, _ -> Never_inline
  | (Inline | Always_inline), Non_recursive -> Always_inline
  | (Inline | Always_inline), Recursive
  | (Default_inline | Macro_inline | Inline_if_reduce), _ ->
    Default_inline

let create_code t (decl : L.decl) code_id ~(recursive : Recursive.t)
    params_and_body =
  let params_arity = param_arity decl.params in
  Code.create code_id
    ~params_and_body:
      (RE.Function_params_and_body.to_function_params_and_body params_and_body
         are_rebuilding)
    ~free_names_of_params_and_body:
      (RE.Function_params_and_body.free_names params_and_body)
    ~newer_version_of:None ~params_arity
    ~param_modes:
      (List.map
         (fun _ -> Alloc_mode.For_types.heap)
         (Flambda_arity.unarize params_arity))
    ~first_complex_local_param:
      (First_complex_local_param.Index (Flambda_arity.num_params params_arity))
    ~result_arity:(result_arity decl.result) ~result_types:Unknown
    ~result_mode:Lambda.not_alloc_stack ~stub:false
    ~inline:(inline_attribute decl ~recursive)
    ~zero_alloc_attribute:Default_zero_alloc ~is_a_functor:false
    ~is_opaque:false ~recursive
    ~cost_metrics:(RE.Function_params_and_body.cost_metrics params_and_body)
    ~inlining_arguments:(Inlining_arguments.create ~round:0)
    ~poll_attribute:Default ~regalloc_attribute:Default_regalloc
    ~regalloc_param_attribute:Default_regalloc_params ~cold:false
    ~dbg:(decl_debuginfo t decl)
    ~fdo_entry_annotation:Fdo_annotation.With_body_hash.empty ~is_tupled:false
    ~is_my_closure_used:
      (RE.Function_params_and_body.is_my_closure_used params_and_body)
    ~inlining_decision:Not_yet_decided
    ~absolute_history:(Inlining_history.Absolute.empty t.compilation_unit)
    ~relative_history:Inlining_history.Relative.empty
    ~loopify:Default_loopify_and_not_tailrec

(** The code of a function. If it is defined recursively, [recursive_group]
    names the functions being defined with it; references to those are coerced
    to the next recursion depth, which is how Flambda 2 identifies recursive
    uses. *)
let make_code t ~(recursive_group : string list option) (decl : L.decl) code_id
    (body : L.code) =
  let my_closure = Variable.create "my_closure" K.value in
  let alloc_region = Variable.create "my_region" K.region in
  let my_depth = Variable.create "my_depth" K.rec_info in
  let next_depth = Variable.create "next_depth" K.rec_info in
  let return_continuation = Continuation.create ~sort:Return () in
  let exn_handler = Continuation.create () in
  let to_next_depth =
    Coercion.change_depth
      ~from:(Rec_info_expr.var my_depth)
      ~to_:(Rec_info_expr.var next_depth)
  in
  let env =
    initial_env ~return_continuation ~exn_handler ~alloc_region
      ~recursive_group:
        (Option.map (fun names -> names, to_next_depth) recursive_group)
      ~dbg:(decl_debuginfo t decl)
  in
  let env, params = bind_params t env decl.params in
  let body = code t env body in
  let body, (recursive : Recursive.t) =
    match recursive_group with
    | None -> body, Non_recursive
    | Some _ ->
      let bound_next_depth =
        Bound_var.create next_depth Flambda_debug_uid.none Name_mode.normal
      in
      ( create_let t
          (Bound_pattern.singleton bound_next_depth)
          (Flambda.Named.create_rec_info
             (Rec_info_expr.succ (Rec_info_expr.var my_depth)))
          ~body,
        Recursive )
  in
  RE.Function_params_and_body.create ~return_continuation
    ~exn_continuation:exn_handler
    (Bound_parameters.create params)
    ~body ~my_closure
    ~my_alloc_mode:(Alloc_mode.For_applications.not_alloc_stack ~alloc_region)
    ~my_depth
  |> create_code t decl code_id ~recursive

let unit_of_name name =
  Compilation_unit.create Compilation_unit.Prefix.empty
    (Compilation_unit.Name.of_string name)

let make_global compilation_unit (decl : L.decl) =
  let symbol_in unit suffix =
    Symbol.create unit
      (Linkage_name.of_string ("lean_" ^ mangle decl.name ^ suffix))
  in
  let symbol = symbol_in compilation_unit in
  match decl.params, decl.body with
  | [], Import unit ->
    Constant { decl; symbol = symbol_in (unit_of_name unit) "_value" }
  | _ :: _, Import unit ->
    Imported { decl; closure_symbol = symbol_in (unit_of_name unit) "" }
  | [], (Code _ | Init _) -> Constant { decl; symbol = symbol "_value" }
  | _ :: _, Init _ -> Unsupported_global "initialised function"
  | _ :: _, Code _ ->
    let name = mangle decl.name in
    let code_id =
      Code_id.create ~name ~slot_stamp:None ~debug:Debuginfo.none
        compilation_unit
    in
    let function_slot =
      Function_slot.create compilation_unit ~name
        ~size:
          (Function_slot.size_from_arity
             ~num_complex_params:(List.length decl.params) ~is_tupled:false)
    in
    Function { decl; code_id; function_slot; closure_symbol = symbol "" }
  | _ :: _, Extern c_name -> (
    match runtime_field c_name with
    | Some field -> Runtime { decl; field }
    | None when !Oxcaml_flags.lean_stub_missing_externs ->
      Missing_extern { decl; c_name }
    | None ->
      External
        { decl;
          symbol =
            Symbol.create
              (Symbol.external_symbols_compilation_unit ())
              (Linkage_name.of_string c_name)
        })
  | [], Extern c_name -> Unsupported_global ("extern constant " ^ c_name)
  | _, Extern_unsupported reason -> Unsupported_global reason

let make_globals compilation_unit (decls : L.decl list) =
  List.fold_left
    (fun globals (decl : L.decl) ->
      String_map.add decl.name (make_global compilation_unit decl) globals)
    String_map.empty decls

(* Dependency order *)

let rec value_dependencies (value : L.value) acc =
  match value with
  | Fap (name, _) | Pap (name, _) -> name :: acc
  | Ctor_index (_, _, otherwise) -> value_dependencies otherwise acc
  | Lit _ | Erased_value | Ap _ | Mk _ | Plain_object _ | Oproj _ | Uproj _
  | Sproj _ | Box _ | Unbox _ | Unsupported_value _ ->
    acc

let rec code_dependencies (c : L.code) acc =
  match c with
  | Let (_, value, k) -> code_dependencies k (value_dependencies value acc)
  | Jp (_, _, handler, k) -> code_dependencies k (code_dependencies handler acc)
  | Cases (_, _, alts) ->
    List.fold_left
      (fun acc (alt : L.alt) ->
        match alt with Alt (_, k) | Default k -> code_dependencies k acc)
      acc alts
  | Uset (_, _, _, k) | Sset (_, _, _, _, _, k) -> code_dependencies k acc
  | Jmp _ | Ret _ | Unreach | Unsupported _ -> acc

let dependencies (decl : L.decl) =
  match decl.body with
  | Code c -> code_dependencies c []
  | Init action -> [action]
  | Import _ | Extern _ | Extern_unsupported _ -> []

type component =
  { recursive : bool;
    decls : L.decl list
  }

(** The declarations grouped into strongly connected components, with
    dependencies first. *)
let components (decls : L.decl list) ~init_order =
  let decls = Array.of_list decls in
  (* Initialisation with effects happens in the given order: each such
     declaration depends on the one before it. *)
  let rec predecessors names map =
    match names with
    | previous :: (name :: _ as names) ->
      predecessors names (String_map.add name previous map)
    | [] | [_] -> map
  in
  let predecessors = predecessors init_order String_map.empty in
  let dependencies (decl : L.decl) =
    Option.to_list (String_map.find_opt decl.name predecessors)
    @ dependencies decl
  in
  let indexed =
    List.mapi (fun index decl -> index, decl) (Array.to_list decls)
  in
  let index_of_name =
    List.fold_left
      (fun map (index, (decl : L.decl)) -> String_map.add decl.name index map)
      String_map.empty indexed
  in
  let graph =
    List.fold_left
      (fun graph (index, decl) ->
        let dependencies =
          List.filter_map
            (fun name -> String_map.find_opt name index_of_name)
            (dependencies decl)
        in
        Int.Map.add index (Int.Set.of_list dependencies) graph)
      Int.Map.empty indexed
  in
  SCC.connected_components_sorted_from_roots_to_leaf graph
  |> Array.to_list |> List.rev
  |> List.map (fun (component : SCC.component) ->
      match component with
      | No_loop index ->
        { recursive = Int.Set.mem index (Int.Map.find index graph);
          decls = [decls.(index)]
        }
      | Has_loop indexes ->
        { recursive = true;
          decls = List.map (fun index -> decls.(index)) indexes
        })

(* The compilation unit *)

type function_definition =
  { decl : L.decl;
    code_id : Code_id.t;
    function_slot : Function_slot.t;
    closure_symbol : Symbol.t;
    body : L.code
  }

type constant_body =
  | Compute of L.code
  | Initialise of string  (** The result of running an [IO] action. *)

(** What has to be defined for a component. *)
type definition =
  | Functions of
      { recursive_group : string list option;
        functions : function_definition list
      }
  | Constant_definition of
      { decl : L.decl;
        symbol : Symbol.t;
        body : constant_body
      }
  | No_definition

let function_definition t (decl : L.decl) =
  match String_map.find decl.name t.globals, decl.body with
  | Function { code_id; function_slot; closure_symbol; decl = _ }, Code body ->
    Some { decl; code_id; function_slot; closure_symbol; body }
  | ( ( Function _ | Imported _ | Constant _ | Runtime _ | External _
      | Missing_extern _ | Unsupported_global _ ),
      (Code _ | Init _ | Import _ | Extern _ | Extern_unsupported _) ) ->
    None

let constant_definition t (decl : L.decl) =
  match String_map.find decl.name t.globals, decl.body with
  | Constant { symbol; decl = _ }, Code body ->
    Constant_definition { decl; symbol; body = Compute body }
  | Constant { symbol; decl = _ }, Init action ->
    Constant_definition { decl; symbol; body = Initialise action }
  | ( ( Function _ | Imported _ | Constant _ | Runtime _ | External _
      | Missing_extern _ | Unsupported_global _ ),
      (Code _ | Init _ | Import _ | Extern _ | Extern_unsupported _) ) ->
    No_definition

let definition t ({ recursive; decls } : component) =
  match List.filter_map (function_definition t) decls, decls with
  | (_ :: _ as functions), _ ->
    let recursive_group =
      if recursive
      then
        Some (List.map (fun (f : function_definition) -> f.decl.name) functions)
      else None
    in
    Functions { recursive_group; functions }
  | [], [decl] -> constant_definition t decl
  | [], ([] | _ :: _ :: _) -> No_definition

let static_code t ~recursive_group (f : function_definition) =
  ( Bound_static.Pattern.code f.code_id,
    Flambda.Static_const_or_code.create_code
      (make_code t ~recursive_group f.decl f.code_id f.body) )

(** Each function gets a set of closures of its own, with no environment. *)
let static_closure t (f : function_definition) =
  let function_decls =
    Function_declarations.create
      (Function_slot.Lmap.singleton f.function_slot
         (Function_declarations.Code_id
            { code_id = f.code_id; only_full_applications = false }))
  in
  ( Bound_static.Pattern.set_of_closures
      (Function_slot.Lmap.singleton f.function_slot f.closure_symbol),
    Flambda.Static_const_or_code.create_static_const
      (Static_const.set_of_closures
         (Set_of_closures.create ~value_slots:Value_slot.Map.empty
            ~dbg:(decl_debuginfo t f.decl) function_decls)) )

let define_functions t ~recursive_group functions ~body =
  let patterns, consts =
    List.map (static_code t ~recursive_group) functions
    @ List.map (static_closure t) functions
    |> List.split
  in
  create_static_let t patterns consts ~body

(** Runs the [IO] action declared as [name], when the module is initialised.
    [body] receives its result; an error ends the program. *)
let run_io_action t env name ~(body : Simple.t -> RE.t) =
  match
    full_application t env name [Erased_arg], runtime_field "lean_run_init"
  with
  | Call call, Some unwrap ->
    let result_cont = Continuation.create ~name:"io_result" () in
    let result, result_param = fresh_param "io_result" KS.any_value in
    let value_cont = Continuation.create ~name:"io_value" () in
    let value, value_param = fresh_param "io_value" KS.any_value in
    let unwrap =
      create_apply t env
        (closure_call' ~callee:(Runtime_field unwrap) [Simple.var result])
        ~continuation:value_cont
    in
    let_cont value_cont [value_param]
      ~handler:(body (Simple.var value))
      ~body:
        (let_cont result_cont [result_param] ~handler:unwrap
           ~body:(create_apply t env call ~continuation:result_cont))
  | (Closure_value _ | Load_constant _ | Unsupported_application _), _
  | Call _, None ->
    unsupported t "initialiser %s" name

(** Every domain can reach a constant, so the runtime is told of each one that
    is an object when it has been computed, as Lean's initialisers call
    [lean_mark_persistent]: it marks the arrays, references and so on that the
    constant refers to as shared. (The result of an [initialize] action is
    handled by [lean_run_init].) [body] receives the constant. *)
let mark_persistent t env (ty : L.ty) value ~(body : Simple.t -> RE.t) =
  match ty, runtime_field "lean_mark_persistent" with
  | (Object | Tobject), Some mark ->
    let cont = Continuation.create ~name:"persistent" () in
    let marked, param = fresh_param "persistent" KS.any_value in
    let_cont cont [param]
      ~handler:(body (Simple.var marked))
      ~body:
        (create_apply t env
           (closure_call' ~callee:(Runtime_field mark) [value])
           ~continuation:cont)
  | (Object | Tobject), None
  | ( ( Tagged | Erased | Void | Uint8 | Uint16 | Uint32 | Uint64 | Usize
      | Float | Float32 ),
      _ ) ->
    body value

(** A constant is computed when the module is initialised and stored (boxed if
    necessary) in a one-field block. [body] receives the stored value. *)
let define_constant t env (decl : L.decl) symbol constant_body
    ~(body : Simple.t -> RE.t) =
  let env = { env with dbg = decl_debuginfo t decl } in
  let store value =
    create_static_let t
      [Bound_static.Pattern.block_like symbol]
      [static_block [value]]
      ~body:(body value)
  in
  match constant_body with
  | Initialise action -> run_io_action t env action ~body:store
  | Compute constant_code ->
    let cont = Continuation.create ~name:"constant" () in
    let var, param = fresh_param decl.name (kind_of_ty decl.result) in
    let share value = mark_persistent t env decl.result value ~body:store in
    let_cont cont [param]
      ~handler:(bind_boxed t env decl.result (Simple.var var) ~body:share)
      ~body:(code t { env with return_continuation = cont } constant_code)

(** The things defined by this unit, which stay available to units compiled from
    other Lean modules by being fields of the module block. *)
let defined_symbols t (decls : L.decl list) =
  List.filter_map
    (fun (decl : L.decl) ->
      match String_map.find decl.name t.globals, decl.body with
      | Function { closure_symbol; _ }, (Code _ | Init _) -> Some closure_symbol
      | Constant { symbol; _ }, (Code _ | Init _) -> Some symbol
      | ( ( Function _ | Imported _ | Constant _ | Runtime _ | External _
          | Missing_extern _ | Unsupported_global _ ),
          (Code _ | Init _ | Import _ | Extern _ | Extern_unsupported _) ) ->
        None)
    decls

(** The module block has one field for each root declaration, as the unit's
    interface says, followed by [hidden] fields. *)
let define_module_block t ~module_symbol (roots : L.decl list) ~hidden
    ~constant_values ~body =
  let closure name =
    match String_map.find_opt name t.globals with
    | Some (Function { closure_symbol; _ }) ->
      Some (Simple.symbol closure_symbol)
    | Some
        ( Imported _ | Constant _ | Runtime _ | External _ | Missing_extern _
        | Unsupported_global _ )
    | None ->
      None
  in
  let field (decl : L.decl) =
    match String_map.find decl.name t.globals with
    | Function { closure_symbol; _ } -> (
      (* OxCaml code calls functions with boxed arguments only. *)
      match
        if is_boxed_only decl then None else closure (decl.name ^ "._boxed")
      with
      | Some boxed -> boxed
      | None -> Simple.symbol closure_symbol)
    | Constant _ -> (
      match String_map.find_opt decl.name constant_values with
      | Some value -> value
      | None -> tagged_int t 0)
    | Imported _ | Runtime _ | External _ | Missing_extern _
    | Unsupported_global _ ->
      tagged_int t 0
  in
  create_static_let t
    [Bound_static.Pattern.block_like module_symbol]
    [static_block (List.map field roots @ List.map Simple.symbol hidden)]
    ~body

(** Defines everything in the given components, in order; [body] receives the
    values of the constants. *)
let rec define_components t env components ~constant_values
    ~(body : constant_values:Simple.t String_map.t -> RE.t) =
  match components with
  | [] -> body ~constant_values
  | component :: components -> (
    let rest ~constant_values =
      define_components t env components ~constant_values ~body
    in
    match definition t component with
    | Functions { recursive_group; functions } ->
      define_functions t ~recursive_group functions
        ~body:(rest ~constant_values)
    | Constant_definition { decl; symbol; body = constant_body } ->
      define_constant t env decl symbol constant_body ~body:(fun value ->
          let constant_values =
            String_map.add decl.name value constant_values
          in
          rest ~constant_values)
    | No_definition -> rest ~constant_values)

(** String literals are static data defined ahead of everything else. *)
let define_strings t ~body =
  match t.strings with
  | [] -> body
  | _ :: _ as strings ->
    let patterns, consts =
      List.map
        (fun (symbol, contents) ->
          ( Bound_static.Pattern.block_like symbol,
            Flambda.Static_const_or_code.create_static_const
              (Static_const.immutable_string contents) ))
        strings
      |> List.split
    in
    create_static_let t patterns consts ~body

let report_problems t (program : L.t) =
  List.iter
    (fun name -> Format.eprintf "LCNF: no code available for %s@." name)
    program.missing;
  List.iter
    (fun reason -> Format.eprintf "LCNF: unsupported: %s@." reason)
    (List.rev t.unsupported)

(** The other units that this one refers to. *)
let required_globals t =
  String_map.fold
    (fun _ global units ->
      match global with
      | Imported { closure_symbol = symbol; _ } | Constant { symbol; _ } ->
        Compilation_unit.Set.add (Symbol.compilation_unit symbol) units
      | Runtime _ | Missing_extern _ ->
        Compilation_unit.Set.add runtime_unit units
      | Function _ | External _ | Unsupported_global _ -> units)
    t.globals Compilation_unit.Set.empty
  |> Compilation_unit.Set.remove t.compilation_unit
  |> Compilation_unit.Set.elements

(** No code allocates closures, so no code has any slots of its own. *)
let code_slot_offsets t =
  String_map.fold
    (fun _ global offsets ->
      match global with
      | Function { code_id; _ } ->
        Code_id.Map.add code_id Slot_offsets.empty offsets
      | Imported _ | Constant _ | Runtime _ | External _ | Missing_extern _
      | Unsupported_global _ ->
        offsets)
    t.globals Code_id.Map.empty

let convert ~machine_width ~compilation_unit (program : L.t) : result =
  let inductives =
    List.fold_left
      (fun inductives (inductive : L.inductive) ->
        String_map.add inductive.type_name (number_ctors inductive) inductives)
      String_map.empty program.inductives
  in
  let constructors =
    String_map.fold
      (fun _ ctors acc ->
        List.fold_left
          (fun acc (ctor : ctor) ->
            String_map.add ctor.layout.ctor_name ctor acc)
          acc ctors)
      inductives String_map.empty
  in
  let t =
    { machine_width;
      compilation_unit;
      globals = make_globals compilation_unit program.decls;
      inductives;
      constructors;
      strings = [];
      unsupported = []
    }
  in
  let return_continuation =
    Continuation.create ~sort:Toplevel_return ~name:"ret" ()
  in
  let exn_handler = Continuation.create ~name:"exn" () in
  let toplevel_my_alloc_region =
    Variable.create "toplevel_alloc_region" K.region
  in
  let env =
    initial_env ~return_continuation ~exn_handler
      ~alloc_region:toplevel_my_alloc_region ~recursive_group:None
      ~dbg:Debuginfo.none
  in
  let module_symbol =
    Flambda2_import.Symbol.for_compilation_unit compilation_unit
    |> Symbol.create_wrapped
  in
  let roots = List.filter (fun (decl : L.decl) -> decl.is_root) program.decls in
  let hidden = defined_symbols t program.decls in
  let body =
    define_components t env
      (components program.decls ~init_order:program.init_order)
      ~constant_values:String_map.empty ~body:(fun ~constant_values ->
        define_module_block t ~module_symbol roots ~hidden ~constant_values
          ~body:(apply_cont return_continuation [Simple.symbol module_symbol]))
  in
  (* This must come after the translation of all code. *)
  let body = define_strings t ~body in
  report_problems t program;
  let unit =
    Flambda_unit.create ~return_continuation ~exn_continuation:exn_handler
      ~toplevel_my_alloc_region
      ~body:(RE.to_expr body are_rebuilding)
      ~module_symbol
  in
  { unit;
    code_slot_offsets = code_slot_offsets t;
    module_block_size = List.length roots + List.length hidden;
    required_globals = required_globals t
  }
