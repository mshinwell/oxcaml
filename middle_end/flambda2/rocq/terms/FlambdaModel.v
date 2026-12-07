(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* The following attribution account describes FlambdaModel.v before this
   split. The computations [is_one_param_of_kind_value],
   [partial_or_over_application] and [kinds_agree_on_prefix] are now in
   FlambdaSemanticsCallSpec.v, moved with their comments unchanged; that file
   retains their attribution account. The builders of terms
   [let_projections], [let_closures] and [bind_closures], which the
   account counts among the definitions "written for the model", are now
   in FlambdaClosureTermsSpec.v. Where the account says "as the comment
   below says", that comment is now README.md of this folder, section
   "FlambdaModel.v", which the head after the account names. *)

(* This file is a partial adaptation of files of the compiler: it writes
   again for the model, with the compiler's names, some of their types and
   a few of their functions, renamed, cut down and restructured as the
   comment below says. [expr], [named] and [static_binding] are after
   [expr_descr], [named] and [static_const_or_code] of
   middle_end/flambda2/terms/flambda.mli. [const] is after [Const_data.t]
   of middle_end/flambda2/identifiers/int_ids.ml, and [kind_of_const] after
   [kind] of middle_end/flambda2/identifiers/reg_width_const.ml.
   [arity_component] is after the components of an arity of
   middle_end/flambda2/kinds/flambda_arity.mli, and the functions on
   arities whose comments name a function of [Flambda_arity] are after
   those of middle_end/flambda2/kinds/flambda_arity.ml. [static_const] is
   after a part of [t] of middle_end/flambda2/terms/static_const.mli;
   [raise_kind] and [trap_action] are after [Raise_kind.t] and [t] of
   middle_end/flambda2/terms/trap_action.mli; [apply_expr] and [apply_cont]
   keep some of the fields of [t] of
   middle_end/flambda2/terms/apply_expr.ml and of
   middle_end/flambda2/terms/apply_cont_expr.ml; [call_kind] is after
   [Function_call.t] of middle_end/flambda2/terms/call_kind.mli.
   [kinds_agree_on_prefix] and [partial_or_over_application] are after
   [arity_mismatch] and the conditions of [simplify_direct_function_call]
   of middle_end/flambda2/simplify/simplify_apply_expr.ml. Of the rest,
   [simple] has the three cases of the view that the compiler gives of its
   type of simples, and [code_metadata] keeps six fields of the compiler's
   record among its own; the other definitions are written for the model.

   The header above is that of
   middle_end/flambda2/terms/flambda.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/identifiers/int_ids.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/identifiers/reg_width_const.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/kinds/flambda_arity.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/static_const.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2021 OCamlPro SAS                                    *)
(*   Copyright 2014--2021 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/trap_action.mli,
     whose header is the same;
   - middle_end/flambda2/terms/apply_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/apply_cont_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/call_kind.mli,
     whose header is the same;
   - middle_end/flambda2/kinds/flambda_arity.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)

(* The terms of Flambda 2 as the semantics sees them: a fragment, with
   the compiler's names. The file holds the syntax only, in this order;
   the paths are under middle_end/flambda2/.
   - Names: [Variable.t], [Continuation.t], [Symbol.t], [Code_id.t],
     [Value_slot.t] and [Function_slot.t], each a [positive].
   - Constants: [Reg_width_const.t] and its kind
     (identifiers/int_ids.ml, identifiers/reg_width_const.ml).
   - Arities: [Flambda_arity.t] and its functions
     (kinds/flambda_arity.mli and .ml).
   - Terms: [Simple.t]; [Flambda.named]; [Static_const.t]
     (terms/static_const.mli); [Trap_action.t] (terms/trap_action.mli);
     [Apply_cont_expr.t] (terms/apply_cont_expr.ml);
     [Call_kind.Function_call.t] (terms/call_kind.mli); [Apply_expr.t]
     (terms/apply_expr.ml); what a continuation handler and code are
     annotated with ([handler_metadata], [code_metadata]); then
     [Flambda.expr] with its handlers, static bindings and code
     (terms/flambda.mli), and the projections of a handler and of code.
   The kinds are FlambdaKindModel.v and the primitives
   FlambdaPrimitiveModel.v; this file exports both. What is not syntax
   is not here: the builders of terms for a set of closures of several
   functions, and the computations on arities that a call uses, are in
   FlambdaClosureTermsSpec.v and semantics/FlambdaSemanticsCallSpec.v.

   How the model cuts down and restructures the compiler's terms is in
   README.md of this folder, section "FlambdaModel.v": what the fragment
   leaves out, where a kind is given, how the two records of metadata
   are made and read, and each difference of presentation. The main
   ones: variables and continuations are plain names, and a binder
   shadows (there is no [Name_abstraction]); a [Let] binds one variable,
   and the [Let] of a set of closures and that of static constants are
   forms of their own ([Let_set_of_closures], [Let_static]); a set of
   closures has two presentations, of one function and of several; the
   numbers of a term are integers, and no type restricts one to its
   range.

   Next: semantics/FlambdaValueSpec.v, the values that a term computes,
   and semantics/FlambdaSemanticsSpec.v, how a term runs; what a
   well-formed unit is, wellformed/FlambdaWellFormedSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Export FlambdaKindModel FlambdaPrimitiveModel.
Import ListNotations.

(* [Variable.t], [Continuation.t], [Symbol.t], [Code_id.t], [Value_slot.t]
   and [Function_slot.t]. *)
Definition variable : Type := positive.
Definition continuation : Type := positive.
Definition symbol : Type := positive.
Definition code_id : Type := positive.
Definition value_slot : Type := positive.
Definition function_slot : Type := positive.

(* ======================================================================== *)
(* Constants                                                                *)
(* ======================================================================== *)

(* [Reg_width_const.t]. *)
Inductive const : Type :=
  | Naked_immediate (i : Z)
  | Tagged_immediate (i : Z)
  | Naked_float32 (bits : Z)
  | Naked_float (bits : Z)
  | Naked_int8 (i : Z)
  | Naked_int16 (i : Z)
  | Naked_int32 (i : Z)
  | Naked_int64 (i : Z)
  | Naked_nativeint (i : Z)
  | Naked_vec128 (bits : Z)
  | Naked_vec256 (bits : Z)
  | Naked_vec512 (bits : Z)
  | Naked_mask (bits : Z)
  | Null
  | Poison (kind : flambda_kind).

(* [Reg_width_const.kind]. *)
Definition kind_of_const (c : const) : flambda_kind :=
  match c with
  | Naked_immediate _ => Naked_number Kind_naked_immediate
  | Tagged_immediate _ => Value
  | Naked_float32 _ => Naked_number Kind_naked_float32
  | Naked_float _ => Naked_number Kind_naked_float
  | Naked_int8 _ => Naked_number Kind_naked_int8
  | Naked_int16 _ => Naked_number Kind_naked_int16
  | Naked_int32 _ => Naked_number Kind_naked_int32
  | Naked_int64 _ => Naked_number Kind_naked_int64
  | Naked_nativeint _ => Naked_number Kind_naked_nativeint
  | Naked_vec128 _ => Naked_number Kind_naked_vec128
  | Naked_vec256 _ => Naked_number Kind_naked_vec256
  | Naked_vec512 _ => Naked_number Kind_naked_vec512
  | Naked_mask _ => Naked_number Kind_naked_mask
  | Null => Value
  | Poison kind => kind
  end.

(* ======================================================================== *)
(* Arities                                                                  *)
(* ======================================================================== *)

(* [Flambda_arity.Component.t], without subkinds: what one parameter of a
   function, or its result, is made of. An unboxed product stands for as
   many variables as it has kinds in it, and the unboxed product of
   nothing ("void") for none. (The warning silenced is about induction
   schemes through the list, which nothing uses.) *)
#[local] Set Warnings "-register-all".
Inductive arity_component : Type :=
  | Singleton (k : flambda_kind)
  | Unboxed_product (components : list arity_component).

(* [Flambda_arity.t] (at [`Complex]): one component to a parameter. *)
Definition arity : Type := list arity_component.

(* [Flambda_arity.Component.unarize]: the kinds of the variables that a
   component stands for, left to right. *)
Fixpoint unarize_component (c : arity_component) : list flambda_kind :=
  match c with
  | Singleton k => [k]
  | Unboxed_product components => flat_map unarize_component components
  end.

(* [Flambda_arity.unarize]. *)
Definition unarize (a : arity) : list flambda_kind :=
  flat_map unarize_component a.

(* [Flambda_arity.unarize_per_parameter]. *)
Definition unarize_per_parameter (a : arity) : list (list flambda_kind) :=
  map unarize_component a.

(* [Flambda_arity.create_singletons]: the arity of parameters none of
   which is an unboxed product. *)
Definition arity_of_kinds (kinds : list flambda_kind) : arity :=
  map Singleton kinds.

Definition arity_component_eq_dec :
  ∀ c c' : arity_component, {c = c'} + {c <> c'}.
Proof.
  fix eq_dec 1. intros [k | components] [k' | components'];
    try (right; discriminate).
  - destruct (kind_eq_dec k k') as [-> | Hne];
      [ left; reflexivity | right; congruence ].
  - destruct (list_eq_dec eq_dec components components') as [-> | Hne];
      [ left; reflexivity | right; congruence ].
Defined.

(* [Flambda_arity.equal_ignoring_subkinds]: the same components, with the
   same unboxed products in them. *)
Definition arity_eqb (a a' : arity) : bool :=
  if list_eq_dec arity_component_eq_dec a a' then true else false.

(* Equality of lists of kinds, and of lists of those. *)
Definition kinds_eqb (kinds kinds' : list flambda_kind) : bool :=
  if list_eq_dec kind_eq_dec kinds kinds' then true else false.

Definition kinds_per_parameter_eqb
    (kinds kinds' : list (list flambda_kind)) : bool :=
  if list_eq_dec (list_eq_dec kind_eq_dec) kinds kinds' then true else false.

(* [Flambda_arity.cardinal_unarized]: how many variables the parameters
   of an arity are, unarized. *)
Definition cardinal_unarized (a : arity) : nat := length (unarize a).

(* [Flambda_arity.partially_apply]: the arity that is left once the
   first [provided] parameters are given. *)
Definition partially_apply (a : arity) (provided : nat) : arity :=
  skipn provided a.

(* ======================================================================== *)
(* Terms                                                                    *)
(* ======================================================================== *)

(* [Simple.t], without coercions. *)
Inductive simple : Type :=
  | Var (x : variable)
  | Symbol (s : symbol)
  | Const (c : const).

(* [Flambda.named]. [Set_of_closures] has the compiler's name and is
   narrower than the compiler's [Set_of_closures], which is a whole set:
   it is the closure of one code, with no set of closures around it and
   no function slot named. It has the values of its value slots, and
   [Project_value_slot] reads one of them from a closure whatever
   function slot it is at; it has the compiler's name and is narrower
   than the compiler's [Project_value_slot], which names the function
   slot that it projects from.

   [Closure_of_set] is the closure at [slot] of a new set of closures
   ([Set_of_closures.t]): [function_decls] are its functions, the code of
   each function slot in the order of [Function_declarations.funs_in_order],
   and [value_slots] the values of its value slots, which its functions
   share. [Project_value_slot_from] is the value of a value slot of the
   set of which [closure] is the closure at [project_from], and
   [Project_function_slot] the closure at [move_to] of the set of which
   [closure] is the closure at [move_from]. *)
Inductive named : Type :=
  | Simple (s : simple)
  | Prim (p : prim) (args : list simple)
  | Set_of_closures (code : code_id)
      (value_slots : list (value_slot * simple))
  | Closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple))
  | Project_value_slot (slot : value_slot) (closure : simple)
  | Project_value_slot_from (project_from : function_slot)
      (slot : value_slot) (closure : simple)
  | Project_function_slot (move_from move_to : function_slot)
      (closure : simple).

(* CR mshinwell: the model also has the forms with a whole set
   ([Closure_of_set], [Static_const_closure_of_set],
   [Project_value_slot_from]), whose names are not the compiler's
   either; should the compiler's names go to those, and the one-code
   forms ([Set_of_closures], [Static_const_set_of_closures],
   [Project_value_slot]) be retired? *)

(* [Static_const.t]: what a symbol may be bound to. Its fields are
   [Simple]s, where the compiler has, for a boxed number, a constant or a
   variable. A block is immutable. [Static_const_immutable_value_array]
   is the compiler's [Immutable_value_array], of its elements: the
   constant has no array kind.

   [Static_const_set_of_closures] has the compiler's name and is narrower
   than the compiler's [Static_const.Set_of_closures], which is a whole
   set: it is the closure of one code with no set around it and no
   function slot named, as [Set_of_closures] is.

   [Static_const_closure_of_set] is the closure at [slot] of a static set
   of closures; [closure_symbols] are the symbols that the closures of the
   set are bound to ([Bound_static.Pattern.Set_of_closures]), this one
   included. *)
Inductive static_const : Type :=
  | Static_const_set_of_closures (code : code_id)
      (value_slots : list (value_slot * simple))
  | Static_const_closure_of_set (slot : function_slot)
      (closure_symbols : list (function_slot * symbol))
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple))
  | Static_const_block (tag : Z) (fields : list simple)
  | Static_const_boxed_number (contents : simple)
  | Static_const_immutable_string (bytes : list Z)
  | Static_const_immutable_value_array (elements : list simple).

(* Whether two simples, or two static constants, are the same. *)
Definition simple_eq_dec : forall s s' : simple, {s = s'} + {s <> s'}.
Proof.
  decide equality; try apply Pos.eq_dec.
  decide equality; try apply Z.eq_dec. repeat decide equality.
Defined.

Definition static_const_eq_dec :
  forall const const' : static_const, {const = const'} + {const <> const'}.
Proof.
  decide equality;
    try apply Pos.eq_dec; try apply Z.eq_dec; try apply simple_eq_dec;
    apply list_eq_dec; try apply Z.eq_dec; try apply simple_eq_dec;
    decide equality; try apply Pos.eq_dec; apply simple_eq_dec.
Defined.

(* [Trap_action.Raise_kind.t]: whether a raise records a backtrace. *)
Inductive raise_kind : Type :=
  | Regular
  | Reraise
  | No_trace.

(* [Trap_action.t]: what an [Apply_cont] does to the stack of exception
   handlers installed, before it applies its continuation. [Push] installs
   a handler. [Pop] removes the one installed last, which the compiler
   expects to be the one named. *)
Inductive trap_action : Type :=
  | Push (exn_handler : continuation)
  | Pop (exn_handler : continuation) (raise_kind : option raise_kind).

(* [Apply_cont_expr.t]. An [Apply_cont] whose trap action pops the
   continuation that it applies is a raise ([Apply_cont_expr.is_raise]):
   the exception is its first argument. *)
Record apply_cont : Type := Apply_cont_expr {
  ac_continuation : continuation;
  ac_args : list simple;
  ac_trap_action : option trap_action
}.

(* The continuation that a trap action names. *)
Definition trap_action_handler (action : trap_action) : continuation :=
  match action with
  | Push exn_handler | Pop exn_handler _ => exn_handler
  end.

(* The continuations that an [Apply_cont] names: the one it applies, and
   the one of its trap action if it has one. *)
Definition apply_cont_continuations (ac : apply_cont) : list continuation :=
  ac_continuation ac
  :: match ac_trap_action ac with
     | Some action => [trap_action_handler action]
     | None => []
     end.

Definition no_trap_action (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | None => true
  | Some _ => false
  end.

(* [Apply_cont_expr.is_raise]. *)
Definition is_raise (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | Some (Pop exn_handler _) => Pos.eqb (ac_continuation ac) exn_handler
  | Some (Push _) | None => false
  end.

(* [Call_kind.Function_call.t]. The code called is known ([Direct]), or
   it is that of whatever closure the callee turns out to be. Such a
   call is the generic application ([Indirect_unknown_arity]), or it
   promises that the callee is a closure of code that has the arity of
   the call ([Indirect_known_arity]). A call of known arity may list
   code ids ([Code_id.Set.t Or_unknown.t]: no list is [Unknown]). In
   the compiler the callee is then one of the functions listed or a
   simplified version of one; here, by a choice of the model, the code
   id of the callee is one of those listed (decision D59), and the
   semantics asks of a list only what its members are. What each kind
   means is at FlambdaSemanticsCallSpec.shape_of_closure_call. Where a
   comment of these files says "an indirect call" and no more, it is a
   call of unknown arity. *)
Inductive call_kind : Type :=
  | Direct (code : code_id)
  | Indirect_unknown_arity
  | Indirect_known_arity (code_ids : option (list code_id)).

(* [Apply_expr.t]. An exception raised by the call goes to the exception
   continuation, which is applied to the exception followed by the extra
   arguments, each given with its kind ([Exn_continuation.t]). The
   arities are those the call is made at ([Apply_expr.args_arity],
   [return_arity]): the kinds of its arguments, which are unarized,
   grouped by parameter, and those of the results it expects. The callee
   may be omitted ([Apply_expr.callee] is a [Simple.t option]): the
   compiler allows it for a direct call and for an effect operation,
   which the model has not got ([Apply_expr.invariant]). The machine
   runs a call with no callee as the full call of the code that it
   names, where that code says that [my_closure] is not used
   (FlambdaSemanticsCallSpec.shape_of_no_callee_call). *)
Record apply_expr : Type := Apply_expr {
  ap_callee : option simple;
  ap_call_kind : call_kind;
  ap_args : list simple;
  ap_continuation : continuation;
  ap_exn_continuation : continuation;
  ap_exn_extra_args : list (simple * flambda_kind);
  ap_args_arity : arity;
  ap_return_arity : arity
}.

(* The simple that a call names for its callee, as a list: one, or none
   where the call has no callee. *)
Definition callee_simples (ap : apply_expr) : list simple :=
  match ap_callee ap with
  | Some callee => [callee]
  | None => []
  end.

(* The extra arguments of the exception continuation of a call, without
   their kinds. *)
Definition exn_extra_simples (ap : apply_expr) : list simple :=
  map fst (ap_exn_extra_args ap).

Definition no_exn_extra_args (ap : apply_expr) : bool :=
  match ap_exn_extra_args ap with
  | [] => true
  | _ :: _ => false
  end.

(* What a continuation handler is annotated with: the kinds of its
   parameters (those of its [Bound_parameters.t]), one to a parameter,
   and whether it is an exception handler
   ([Continuation_handler.is_exn_handler]).

   [hm_params_subkinds] is what the parameters state beyond their
   kinds, in the order of the parameters. The empty list states
   nothing, and a list shorter than the parameters states nothing of
   those that are left. Decision D25, at parameters. *)
Record handler_metadata : Type := Handler_metadata {
  hm_params_kinds : list flambda_kind;
  hm_params_subkinds : list param_subkind;
  hm_is_exn_handler : bool
}.

(* The metadata of a handler that is not an exception handler, and
   states nothing of its parameters beyond their kinds. *)
Definition make_handler_metadata (params_kinds : list flambda_kind)
    : handler_metadata :=
  {| hm_params_kinds := params_kinds;
     hm_params_subkinds := [];
     hm_is_exn_handler := false |}.

(* The metadata of an exception handler, which states nothing of its
   parameters beyond their kinds. *)
Definition make_exn_handler_metadata (params_kinds : list flambda_kind)
    : handler_metadata :=
  {| hm_params_kinds := params_kinds;
     hm_params_subkinds := [];
     hm_is_exn_handler := true |}.

Definition handler_metadata_eqb (m m' : handler_metadata) : bool :=
  kinds_eqb (hm_params_kinds m) (hm_params_kinds m')
  && param_subkinds_eqb (hm_params_subkinds m) (hm_params_subkinds m')
  && Bool.eqb (hm_is_exn_handler m) (hm_is_exn_handler m').

(* What is stated of parameters once [n] more, of which nothing is
   stated, are put in front of them. Where nothing is stated of any
   it is still the empty list. *)
Definition subkinds_behind (n : nat) (sks : list param_subkind)
    : list param_subkind :=
  match sks with
  | [] => []
  | _ :: _ => repeat any_value n ++ sks
  end.

(* What code is annotated with, of [Code_metadata.t]: the arity of its
   parameters ([params_arity]; unarized, it gives the kinds of the
   parameters themselves) and that of its results ([result_arity];
   unarized, it gives the kinds of the parameters of its return
   continuation), whether it is tupled ([is_tupled]), whether it is a
   stub ([stub]), the code of which it is a newer version
   ([newer_version_of]) and whether its body may use [my_closure]
   ([is_my_closure_used]).

   Tupled code is what the compiler makes of a function whose one
   parameter is a tuple pattern, as in [let f (x, y) = ...]
   (lambda/translcore.ml, [transl_tupled_function]): the code has one
   parameter for each component of the tuple. A call that goes by the
   code gives it the components. A call that does not know the code
   gives the function one argument, the tuple
   (FlambdaSemanticsCallSpec.shape_of_closure_call).

   A stub is code that the compiler makes and the program does not
   write, such as the function that a partial application of a known
   function becomes, which keeps the function and the arguments given
   and calls the one with the others and its own
   (from_lambda/closure_conversion.ml, [wrap_partial_application]).
   [cm_is_stub] is the compiler's [Code.stub], as it is in the term.
   The machine (FlambdaSemanticsSpec.v) does not read it, and neither
   does FlambdaWellFormedSpec.well_formed_unit. Nothing is believed of
   it: it may be set on any code, and what a term means is the same
   whatever it says. The comparison of two terms reads it
   ([code_metadata_eqb]): two terms that differ in it are not the
   same. Two rewrites of the validation read it, to leave the code of
   a stub as Simplify leaves it: FlambdaKnownSlotsSpec.read_slots reads
   no value slot there, and
   FlambdaStubCallsSpec.demote_full_stub_calls makes calls of known
   arity of those of its direct calls that it knows to be full. Each
   refines whatever the flag says.

   [cm_params_subkinds] and [cm_result_subkinds] are what the
   parameters, unarized, and the results, unarized, state beyond their
   kinds; the empty list states nothing, and a list shorter than the
   kinds states nothing of those that are left. Decision D25, at
   parameters.

   [cm_newer_version_of] is the compiler's
   [Code_metadata.newer_version_of]: the code id of the code of which
   this code is a newer version, where it states one. The front end
   states none (from_lambda/closure_conversion.ml). Simplify gives
   the code that it makes of code that it simplifies a new code id,
   and states the old one there (simplify/simplify_set_of_closures.ml,
   simplify_set_of_closures_context.ml). The code id is no use of
   that code: being named there does not by itself keep the code.
   Where Simplify has the set of the code ids that can be reached
   ([reachable_code_ids] is [Known]), it makes deleted code of the
   code that it binds and that is not in the set, "pieces of code
   that are only referenced in [newer_version_of] fields" in the
   words of its comment ([create_let_symbol0], in
   simplify/expr_builder.ml); where it has not ([Unknown]), it
   deletes none there. The compiler counts the occurrence apart from
   the others ([Name_occurrences.add_newer_version_of_code_id], in
   terms/code_metadata.ml). So the check of scope does not ask that
   it is bound (FlambdaStaticsInScopeSpec.v), and code is not kept
   for being named there (FlambdaUnusedStaticsSpec.v). The machine
   (FlambdaSemanticsSpec.v) does not read the field, and neither does
   FlambdaWellFormedSpec.well_formed_unit. The comparison of two
   terms reads it ([code_metadata_eqb]). The links that the code of a
   static environment states make a code age relation
   (FlambdaCodeVersionsSpec.code_age_of), and that file has a machine
   that reads a direct call by it.

   [cm_is_my_closure_used] is the compiler's
   [Code_metadata.is_my_closure_used]: whether the body of the code
   may use [my_closure]. The machine reads it: a call adds a binding
   of [my_closure] to the closure called only where it is true
   (FlambdaSemanticsCallSpec.call_code). The free variables of the body
   of closed code are among its parameters and, where the field is
   true, [my_closure] (FlambdaBindersSpec.code_is_closed, row 6 of
   well-formedness); with the distinct binders of row 5, [my_closure]
   is then not free in the body where the field is false.

   The compiler has two flags. The body of code keeps one
   ([Function_params_and_body.is_my_closure_used]): it is true where
   [my_closure] is among the free names of the body that
   [Function_params_and_body.create] is given, or where those are not
   known. The metadata keeps the other, which is this field. Closure
   conversion and Simplify copy it from the flag of the body or
   compute it from the free names of the body, and closure conversion
   writes true for some code that it makes; the reaper writes false
   where it finds no use of [my_closure]. True may be said of a body
   in which [my_closure] is not free. At a direct call the backend
   passes the callee only where the flag of the metadata is true
   (to_cmm/to_cmm_expr.ml). Where it makes the function of the code,
   it adds the parameter for [my_closure] where the flag of the body
   is true (to_cmm/to_cmm_set_of_closures.ml). The model has this one
   field for both: that the two flags agree is supposed here, and no
   check of it was found in the compiler.

   The comparison of two terms reads the field
   ([code_metadata_eqb]). Decision D83. *)
Record code_metadata : Type := Code_metadata {
  cm_params_arity : arity;
  cm_params_subkinds : list param_subkind;
  cm_result_arity : arity;
  cm_result_subkinds : list param_subkind;
  cm_is_tupled : bool;
  cm_is_stub : bool;
  cm_newer_version_of : option code_id;
  cm_is_my_closure_used : bool
}.

(* The metadata of code that is not tupled, is not a stub and is a
   newer version of no code, and whose body may use [my_closure]; it
   states nothing of the parameters and of the results beyond their
   kinds. *)
Definition make_code_metadata (params_arity result_arity : arity)
    : code_metadata :=
  {| cm_params_arity := params_arity;
     cm_params_subkinds := [];
     cm_result_arity := result_arity;
     cm_result_subkinds := [];
     cm_is_tupled := false;
     cm_is_stub := false;
     cm_newer_version_of := None;
     cm_is_my_closure_used := true |}.

(* The metadata of tupled code, which is not a stub and is a newer
   version of no code, and whose body may use [my_closure]; it states
   nothing of the parameters and of the results beyond their kinds. *)
Definition make_tupled_code_metadata (params_arity result_arity : arity)
    : code_metadata :=
  {| cm_params_arity := params_arity;
     cm_params_subkinds := [];
     cm_result_arity := result_arity;
     cm_result_subkinds := [];
     cm_is_tupled := true;
     cm_is_stub := false;
     cm_newer_version_of := None;
     cm_is_my_closure_used := true |}.

(* The same metadata, of code that is a stub. *)
Definition stub_code_metadata (m : code_metadata) : code_metadata :=
  {| cm_params_arity := cm_params_arity m;
     cm_params_subkinds := cm_params_subkinds m;
     cm_result_arity := cm_result_arity m;
     cm_result_subkinds := cm_result_subkinds m;
     cm_is_tupled := cm_is_tupled m;
     cm_is_stub := true;
     cm_newer_version_of := cm_newer_version_of m;
     cm_is_my_closure_used := cm_is_my_closure_used m |}.

(* Whether two codes state the same older version, or neither states
   one. *)
Definition newer_version_of_eqb (older older' : option code_id) : bool :=
  match older, older' with
  | Some id, Some id' => Pos.eqb id id'
  | None, None => true
  | Some _, None | None, Some _ => false
  end.

Definition code_metadata_eqb (m m' : code_metadata) : bool :=
  arity_eqb (cm_params_arity m) (cm_params_arity m')
  && param_subkinds_eqb (cm_params_subkinds m) (cm_params_subkinds m')
  && arity_eqb (cm_result_arity m) (cm_result_arity m')
  && param_subkinds_eqb (cm_result_subkinds m) (cm_result_subkinds m')
  && Bool.eqb (cm_is_tupled m) (cm_is_tupled m')
  && Bool.eqb (cm_is_stub m) (cm_is_stub m')
  && newer_version_of_eqb (cm_newer_version_of m) (cm_newer_version_of m')
  && Bool.eqb (cm_is_my_closure_used m) (cm_is_my_closure_used m').

(* [Flambda.expr], [Flambda.continuation_handler],
   [Flambda.static_const_or_code] with the name it is bound to, and
   [Function_params_and_body], the code of a function.

   The arms of a [Switch] are a [Target_ocaml_int.Map.t] in the compiler;
   here they are an association list, of which the first arm with a given
   discriminant counts.

   The body of code runs with the parameters and the closure called
   ([my_closure]) as its only variables, and the return and exception
   continuations as its only continuations.

   A [Let] gives the kind of its variable. A handler and code give the
   kinds of their parameters, and code those of its results, in their
   metadata. [my_closure] has kind [Value], and an exception continuation
   takes one argument of kind [Value].

   A [Let_set_of_closures] makes a new set of closures and binds
   [bound_vars] to its closures, in the order of [function_decls]: the
   first variable to the closure at the first function slot, and so on.
   [function_decls] and [value_slots] are those of [Closure_of_set]. The
   variables are bound in [body] and not in [value_slots], and each has
   kind [Value]. *)
Inductive expr : Type :=
  | Let (x : variable) (kind : flambda_kind) (defining_expr : named)
      (body : expr)
  | Let_set_of_closures (bound_vars : list variable)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple)) (body : expr)
  | Let_static (bindings : list static_binding) (body : expr)
  | Let_cont_non_recursive (k : continuation)
      (handler : continuation_handler) (body : expr)
  | Let_cont_recursive (handlers : list (continuation * continuation_handler))
      (body : expr)
  | Apply (ap : apply_expr)
  | Apply_cont (ac : apply_cont)
  | Switch (scrutinee : simple) (arms : list (Z * apply_cont))
  | Invalid
with continuation_handler : Type :=
  | Handler (params : list variable) (metadata : handler_metadata)
      (handler : expr)
with static_binding : Type :=
  | Bind_code (id : code_id) (c : code)
  | Bind_deleted_code (id : code_id)
  | Bind_symbol (s : symbol) (const : static_const)
with code : Type :=
  | Code (params : list variable) (my_closure : variable)
      (return_continuation exn_continuation : continuation)
      (metadata : code_metadata) (body : expr).

(* The kinds of the parameters of a handler. *)
Definition handler_kinds (h : continuation_handler) : list flambda_kind :=
  match h with Handler _ metadata _ => hm_params_kinds metadata end.

(* Whether a handler is an exception handler. *)
Definition handler_is_exn_handler (h : continuation_handler) : bool :=
  match h with Handler _ metadata _ => hm_is_exn_handler metadata end.

Definition code_params (c : code) : list variable :=
  match c with Code params _ _ _ _ _ => params end.

Definition code_my_closure (c : code) : variable :=
  match c with Code _ my_closure _ _ _ _ => my_closure end.

Definition code_return_continuation (c : code) : continuation :=
  match c with Code _ _ return_continuation _ _ _ => return_continuation end.

Definition code_exn_continuation (c : code) : continuation :=
  match c with Code _ _ _ exn_continuation _ _ => exn_continuation end.

(* The arities of the parameters of code, and of its results. *)
Definition code_params_arity (c : code) : arity :=
  match c with Code _ _ _ _ metadata _ => cm_params_arity metadata end.

Definition code_result_arity (c : code) : arity :=
  match c with Code _ _ _ _ metadata _ => cm_result_arity metadata end.

(* Whether code is tupled. *)
Definition code_is_tupled (c : code) : bool :=
  match c with Code _ _ _ _ metadata _ => cm_is_tupled metadata end.

(* Whether code is a stub. *)
Definition code_is_stub (c : code) : bool :=
  match c with Code _ _ _ _ metadata _ => cm_is_stub metadata end.

(* The code of which code states that it is a newer version, if it
   states one. *)
Definition code_newer_version_of (c : code) : option code_id :=
  match c with Code _ _ _ _ metadata _ => cm_newer_version_of metadata end.

(* Whether the code says that its body may use [my_closure]. *)
Definition code_is_my_closure_used (c : code) : bool :=
  match c with
  | Code _ _ _ _ metadata _ => cm_is_my_closure_used metadata
  end.

(* What [my_closure] is bound to where the body of code starts, as a
   list of bindings: to [a] where the code says that [my_closure] is
   used ([used]), and to nothing otherwise. With the closure called
   for [a] it is the environment in which the machine binds the
   parameters (FlambdaSemanticsCallSpec.call_code); a check of the body of
   code starts from it with what it knows of [my_closure] for [a]. *)
Definition my_closure_bound {A : Type} (used : bool) (my_closure : variable)
    (a : A) : list (variable * A) :=
  if used then [(my_closure, a)] else [].

(* The variables that a call of code binds: [my_closure], where the
   code says that it is used, and the parameters. *)
Definition code_bound_variables (c : code) : list variable :=
  map fst
    (my_closure_bound (code_is_my_closure_used c) (code_my_closure c) tt)
  ++ code_params c.

(* The kinds of the parameters of code, and of the parameters of its
   return continuation. *)
Definition code_params_kinds (c : code) : list flambda_kind :=
  unarize (code_params_arity c).

Definition code_result_kinds (c : code) : list flambda_kind :=
  unarize (code_result_arity c).

(* What the parameters of a handler state beyond their kinds; and what
   the parameters of code, and its results, state. *)
Definition handler_params_subkinds (h : continuation_handler)
    : list param_subkind :=
  match h with Handler _ metadata _ => hm_params_subkinds metadata end.

Definition code_params_subkinds (c : code) : list param_subkind :=
  match c with Code _ _ _ _ metadata _ => cm_params_subkinds metadata end.

Definition code_result_subkinds (c : code) : list param_subkind :=
  match c with Code _ _ _ _ metadata _ => cm_result_subkinds metadata end.

Definition code_body (c : code) : expr :=
  match c with Code _ _ _ _ _ body => body end.
