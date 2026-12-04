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

(* The following attribution account is retained from the pre-split
   FlambdaSemanticsSpec.v. In that account, 'this file' and 'the rest of the
   file' mean that pre-split file. Its three named definitions,
   [tuple_access], [tuple_fields_from] and [detuple], are now in this file,
   moved here with their comments unchanged. The header above is retained
   from the pre-split file. *)

(* Parts of this file are written after parts of two files of the compiler;
   the file as a whole transcribes none. [tuple_access] is the kind of block
   access that [project_tuple] builds in
   middle_end/flambda2/simplify/simplify_common.ml: values, the tag 0, the
   size of the tuple, any value as the kind of a field; and the load that
   [tuple_fields_from] evaluates is the immutable load at it that the same
   function builds. In [detuple], the arity that results is the one that
   [simplify_direct_tuple_application] builds in
   middle_end/flambda2/simplify/simplify_apply_expr.ml: as many values as
   the tuple has components, then the arity of the call less its first
   parameter. The rest of the file, the abstract machine and what it means
   for two terms to behave alike, is not a transcription: where one of its
   comments names a file of the compiler, it says what the compiler does
   there, or quotes it.

   The header above is that of
   middle_end/flambda2/simplify/simplify_common.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)

(* The following attribution account is retained, byte for byte, from
   FlambdaModel.v as it was before the split that moved the computations
   on arities here. In that account, 'this file' means that FlambdaModel.v,
   and 'the header above' the header of middle_end/flambda2/terms/
   flambda.mli, which is the same bytes as the header of this file. Of
   the definitions that it names, three are now in this file:
   [kinds_agree_on_prefix] and [partial_or_over_application], which it
   says are after [arity_mismatch] and the conditions of
   [simplify_direct_function_call] of simplify_apply_expr.ml, and
   [is_one_param_of_kind_value], one of the functions on arities whose
   comments name a function of [Flambda_arity]. Every other definition
   that it names is still in FlambdaModel.v. *)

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

(* Function calls: the shape of a call (full, partial, over-application),
   the calls of tupled code, and the running of a call.

   In this order: the computations on arities that a call uses
   ([kinds_agree_on_prefix], [is_one_param_of_kind_value],
   [partial_or_over_application]); [with_extra_args]; [call_code], a full
   call; [call_shape] and the calls of tupled code ([tuple_access],
   [tuple_fields_from], [tuple_fields], [detuple], [arguments_for_code],
   which follow Simplify as the first attribution account above says);
   the shape of a call of a closure ([shape_of_code_call],
   [code_ids_allow], [known_arity_full], [shape_of_closure_call],
   [shape_of_call]) and of a call with no callee ([no_closure],
   [shape_of_no_callee_call]); and [run_call], which runs a call of a
   given shape.

   Every definition of this file but the three computations on arities
   was moved here, with its comments and unchanged, from
   FlambdaSemanticsSpec.v as it was before the split; those three were
   moved here, with their comments and unchanged, from FlambdaModel.v.
   The account of the whole machine is README.md of this folder, section
   "The machine".

   Read before this file: FlambdaEvalSpec.v. Read after it:
   FlambdaControlFlowSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Import FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require Export FlambdaStateSpec FlambdaEvalSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [arity_mismatch] of simplify/simplify_apply_expr.ml, negated: the
   kinds of the parameters and of the arguments, each unarized, agree as
   far as the shorter of the two goes. *)
Fixpoint kinds_agree_on_prefix (params args : list (list flambda_kind))
    : bool :=
  match params, args with
  | [], _ | _, [] => true
  | param :: params, arg :: args =>
    kinds_eqb param arg && kinds_agree_on_prefix params args
  end.

(* [Flambda_arity.is_one_param_of_kind_value]. *)
Definition is_one_param_of_kind_value (a : arity) : bool :=
  match a with
  | [Singleton Value] => true
  | _ => false
  end.

(* The test of arities by which the compiler takes a call made at the
   arities [args_arity] and [return_arity], of code whose arities are
   [params_arity] and [result_arity], for a partial application or an
   over-application ([simplify_direct_function_call]): the arguments
   agree with the parameters as far as they go, and there are more
   arguments than parameters and the code returns one [Value], or fewer,
   but not none, and the call expects one [Value]. The machine makes
   this test of a call that has not as many arguments as the code has
   parameters (FlambdaCallSpec.shape_of_closure_call).

   It is a test of the arities and of nothing else. The compiler comes
   to it with a call whose arguments have the kinds of [args_arity]: one
   whose arguments have not is [Invalid] already
   ([simplify_apply_shared]), whatever this test says of its arities;
   the machine asks that too. And it comes to it with the arguments as
   the code takes them: for tupled code, after the tuple that a call of
   unknown arity gives has been taken apart
   ([simplify_direct_tuple_application]), as the machine does.

   Of the calls with more or fewer arguments than parameters that fail
   the test, Simplify replaces by [Invalid] those whose arguments do not
   agree with the parameters as far as they go, and those whose results
   are not one [Value] as above. The one that is left is a call with no
   argument of code that has parameters: there the compiler stops with a
   fatal error, so no term it accepts has one. *)
Definition partial_or_over_application
    (args_arity return_arity params_arity result_arity : arity) : bool :=
  let provided := length args_arity in
  let params := length params_arity in
  kinds_agree_on_prefix (unarize_per_parameter params_arity)
    (unarize_per_parameter args_arity)
  && (if Nat.ltb params provided
      then is_one_param_of_kind_value result_arity
      else
        Nat.ltb 0 provided && Nat.ltb provided params
        && is_one_param_of_kind_value return_arity).

(* The exception continuation that a call gives its callee: the caller's,
   to be applied to the exception followed by the extra arguments of the
   call. With no extra argument it is the caller's as it is. *)
(* CR mshinwell: Extra arguments given to a way out of the term are not
   undefined: the exit has the exception followed by them, as a way out
   takes any number of values, whatever applies it. The exception
   continuation of a unit, or of code, takes the exception alone, and
   Simplify stops on a call that gives it more. Well-formedness refuses
   such a call ([FlambdaWellFormedSpec.ways_out_well_formed]); the
   machine has no test, as a way out has no arity to test against.
   Discrepancy C5-5. *)
Definition with_extra_args (c : cont_value) (extra : list value)
    : cont_value :=
  match extra with
  | [] => c
  | _ :: _ => Extra_args c extra
  end.

(* A full call of a closure of the code [c] runs the body of the code.
   The only variables are the parameters, bound to the arguments, and
   [my_closure], bound to the closure where the code says that its body
   may use it ([cm_is_my_closure_used]); the only continuations are the
   return and exception continuations of the code, which stand for what
   the caller's stand for. So there is no stack: to return is to apply
   the continuation the caller gave, which is done only to values of
   the kinds that the call expects (below). The body must bind nothing
   static: it would do so at each call.

   Where the code says that [my_closure] is not used, the call adds no
   binding of [my_closure] to the closure called; it still binds the
   parameters. A step that reads a variable with no binding is
   undefined. In a well-formed unit the binders of code are distinct,
   so [my_closure] is not a parameter (row 5 of well-formedness), and
   the free variables of the body of such code are among its
   parameters (FlambdaBindersSpec.code_is_closed, row 6): so
   [my_closure] is not free in the body. A binder in the body may
   bind the same name, and a read of what it binds is no read of the
   closure. No state of the run of a unit whose names are in scope
   and whose code is closed reads a variable that has no value
   (FlambdaScopeSpec.unit_run_statement, by
   [in_scope_reads_bound_statement]). What the machine does with code
   that the row refuses is chosen for the cost of the proofs: the call
   itself is not made undefined, so that no fact about the free
   variables of a body is needed where a call is made. Decision D83.

   The call must agree with the code, in three ways. Simplify assumes
   each: it replaces by [Invalid] a call that fails one
   (simplify/simplify_apply_expr.ml).
   - The values of the arguments are of the kinds that the call's own
     arity gives, unarized ([simplify_apply_shared], which compares the
     kinds of the arguments with [Flambda_arity.unarize] of
     [Apply.args_arity]; the reason is
     [Application_argument_kind_mismatch]). The machine looks at the
     kind of a value here, at a [Let] and where a handler is applied
     ([step], [apply_cont_value]). A poison constant has the kind it
     carries, and an allocated value or a symbol, bound or not, has kind
     [Value]: so poison of the right kind passes, and that is
     intended.
   - The arity of the arguments is that of the parameters of the code,
     each parameter unarized ([arity_mismatch], on
     [Flambda_arity.unarize_per_parameter];
     [Direct_application_parameter_kind_mismatch]). One parameter that
     is an unboxed pair is not two parameters; how products are nested
     inside one parameter does not count.
   - The arity of the results that the call expects is that of the
     results of the code, unboxed products and all
     ([simplify_direct_function_call], by
     [Flambda_arity.equal_ignoring_subkinds];
     [Application_result_kind_mismatch]).

   And each argument must be of what the parameter of the code states
   of it beyond its kind ([values_of_subkinds], against
   [cm_params_subkinds]): the body is not entered with a value of
   another shape. Simplify reads what a parameter states into its
   type; no test of the compiler is transcribed here. Decision D25, at
   parameters.

   And what the code returns must be of the kinds of the return arity
   of the call, unarized, which the third test above makes those of
   the results of the code. The return continuation of the code stands
   for the continuation that the call returns to, to be applied to
   values of those kinds and to no others ([Return_at]): a return of
   another number of values, or of a value of another kind, has no
   step ([apply_cont_value]). So the test is made where the code
   returns, by an [Apply_cont], by an arm of a [Switch], or by a call
   in it that returns there, and not where it is called: code that has
   such a return in an arm that is not run may be called. A call that
   the code makes in tail position is given what the return
   continuation of the code stands for, so it keeps the [Return_at] of
   the code under its own. The values that return through this chain
   of tail calls are tested against each stored unarized list of
   kinds. If two of those lists differ, the return has no step. That
   is meant: nothing else
   compares the return arity of a call in tail position with the
   result arity of the code that makes it. Simplify assumes that what
   a call returns is of these kinds. Where it knows no more of the
   results, it gives them the unknown types of the result arity of the
   code, if it knows the code
   ([simplify_direct_full_application]), and of the return arity of
   the call, if it does not
   ([simplify_function_call_where_callee's_type_unavailable]): both by
   [Flambda2_types.unknown_types_from_arity]. No test of the compiler
   is transcribed here: on a return of other kinds in a body that it
   visits, Simplify stops (simplify/env/continuation_uses.ml,
   [add_use]). Decision D81. *)
(* CR mshinwell: what the code states of its results beyond their kinds
   ([cm_result_subkinds]) is not tested where the code returns. The
   types that Simplify gives the results of a call
   ([Flambda2_types.unknown_types_from_arity]) have what the arity
   states beyond kinds, as those that it gives parameters have
   (decision D25, at parameters); the return arity of a call of the
   model states nothing beyond kinds. Decision D81. *)
Definition call_code (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  if binds_statics (code_body c) then Undefined
  else if
    negb
      (kinds_eqb (map kind_of_value vs) (unarize args_arity)
       && kinds_per_parameter_eqb (unarize_per_parameter args_arity)
            (unarize_per_parameter (code_params_arity c))
       && arity_eqb return_arity (code_result_arity c))
  then Undefined
  else if negb (values_of_subkinds statics vs (code_params_subkinds c))
  then Undefined
  else
    match
      bind_params (code_params c) vs
        (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
           closure)
    with
    | Some callee_vars =>
      Step (State (code_body c) callee_vars
        [(code_return_continuation c,
          Return_at (unarize return_arity) return_to);
         (code_exn_continuation c, exn_to)]
        statics hp rd)
    | None => Undefined
    end.

(* What a call is, before anything runs: a full call of code; a full
   call with the first arguments, whose result is then called with the
   arguments that remain; or a partial application, the value that
   stands for a closure given some of its arguments. *)
Inductive call_shape : Type :=
  | Full_call (closure : value) (c : code) (vs : list value)
      (args_arity : arity)
  | Over_call (closure : value) (c : code) (vs remaining : list value)
      (args_arity remaining_arity : arity)
  | Partial_call (partial : value).

(* The access kind at which Simplify reads the fields of the tuple that
   a call gives tupled code ([Simplify_common.project_tuple]): a block
   of values of tag 0 with as many fields as the code has parameters. *)
Definition tuple_access (size : nat) : block_access_kind :=
  Block_access_values (Some 0%Z) (Some (Z.of_nat size)) Any_value.

(* The fields [field], [field + 1], ... of a tuple of [size]
   components, [count] of them: what the projections that
   [simplify_direct_tuple_application] makes read, each an immutable
   [Block_load] at [tuple_access]. Nothing if one of them has no
   value. *)
Fixpoint tuple_fields_from (statics : static_env) (size : nat)
    (tuple : value) (field count : nat) : option (list value) :=
  match count with
  | O => Some []
  | S count =>
    let* v :=
      eval_prim statics
        (Unary (Block_load (tuple_access size) Immutable (Z.of_nat field)))
        [tuple]
    in
    let* vs := tuple_fields_from statics size tuple (S field) count in
    Some (v :: vs)
  end.

(* The fields of a tuple of [size] components. So the tuple is an
   immutable block of tag 0 that has exactly [size] fields, all of kind
   [Value], or a symbol bound to one
   (FlambdaTupledSpec.tuple_is_block_statement). A tuple of no component
   is not looked at. *)
(* CR mshinwell: a tuple given to tupled code must have the tag 0 and
   exactly as many fields as the code has parameters, each of kind
   [Value]: otherwise the call is undefined. That is what the access
   kind of Simplify's projections says, as this fragment reads an
   access kind (the review comment at
   FlambdaPrimitiveSpec.eval_block_load). At run time [caml_tuplifyN]
   (backend/cmm_helpers.ml, [tuplify_function]) reads the first fields
   of whatever it is given and tests nothing. It would be wrong if the
   compiler gives a tupled function a block of another tag or with more
   fields. Decisions D15 and D22. *)
Definition tuple_fields (statics : static_env) (size : nat) (tuple : value)
    : option (list value) :=
  tuple_fields_from statics size tuple 0 size.

(* The arguments of a call of tupled code as the code takes them, with
   their arity: the fields of the first argument, the tuple, then the
   arguments that remain. [size] is the number of parameters of the
   code, unarized. The arguments must be of the kinds of the arity of
   the call, as for every call, and the first parameter of that arity
   must be one [Value]. The arity that results is that of
   [simplify_direct_tuple_application]: [size] values, then the arity of
   the call less its first parameter. With no argument the call is
   undefined: the compiler stops on one. *)
Definition detuple (statics : static_env) (size : nat) (vs : list value)
    (args_arity : arity) : option (list value * arity) :=
  match vs, args_arity with
  | tuple :: rest, first :: rest_arity =>
    if
      negb
        (kinds_eqb (map kind_of_value vs) (unarize args_arity)
         && kinds_eqb (unarize_component first) [Value])
    then None
    else
      let* fields := tuple_fields statics size tuple in
      Some (fields ++ rest, arity_of_kinds (repeat Value size) ++ rest_arity)
  | _, _ => None
  end.

(* The arguments of a call of a closure of the code [c] as the code
   takes them, with their arity: as the call gives them, unless the code
   is tupled. *)
Definition arguments_for_code (statics : static_env) (c : code)
    (vs : list value) (args_arity : arity) : option (list value * arity) :=
  if code_is_tupled c
  then detuple statics (cardinal_unarized (code_params_arity c)) vs args_arity
  else Some (vs, args_arity).

(* What the call of a closure of the code [c] is, given the arguments
   as the code takes them; [None] where it is undefined.

   A call is the generic application of the compiler, which tells the
   three shapes apart by the number of arguments, counted by parameter
   and not unarized ([simplify_direct_function_call]; at run time, for a
   call of unknown arity, [caml_applyN]). With as many arguments as the
   code has parameters it is a full call, and [call_code] makes the
   three tests. Otherwise the arguments must be of the kinds of the
   arity that the call is made at, and the arities must pass the test by
   which the compiler takes the call for a partial application or an
   over-application ([partial_or_over_application]).
   - With more arguments than parameters it is a full call with the
     first of them, at the result arity of the code, which is one
     [Value]; the result is then called with the rest.
   - With fewer, but not none, it is a partial application of the
     closure to the arguments, and nothing is called.
   What is not tested: at a partial application, nothing is compared
   with the result arity of the code; at an over-application, nothing
   with the return arity of the call, until the result is called. A call
   with no argument of code that has parameters is undefined: the
   compiler stops on one. *)
(* CR mshinwell: fewer arguments than parameters, of tupled code, is
   undefined. A partial application keeps the closure and the
   arguments, and is called later as its closure is with all the
   arguments ([shape_of_call]); for a closure of tupled code that call
   would take the first of them for a tuple. It cannot come about in
   this fragment for code whose parameters are single values, as the
   compiler's tupled code is: a tuple has a field for each. Simplify
   would make a wrapper of a direct call of tupled code with too few
   arguments ([simplify_direct_partial_application]); the compiler is
   not known to make such a call. *)
Definition shape_of_code_call (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) : option call_shape :=
  let provided := length args_arity in
  let params := length (code_params_arity c) in
  if Nat.eqb provided params
  then Some (Full_call closure c vs args_arity)
  else if
    negb
      (kinds_eqb (map kind_of_value vs) (unarize args_arity)
       && partial_or_over_application args_arity return_arity
            (code_params_arity c) (code_result_arity c))
  then None
  else if Nat.ltb params provided
  then
    let size := cardinal_unarized (code_params_arity c) in
    Some
      (Over_call closure c (firstn size vs) (skipn size vs)
         (firstn params args_arity) (partially_apply args_arity params))
  else if code_is_tupled c
  then None
  else Some (Partial_call (Value_partial_application closure vs args_arity)).

(* Whether the code ids that a call of known arity lists allow the code
   id [called]: a list allows its members, and no list allows every
   code ([Or_unknown.Unknown]). The empty list allows none. *)
(* CR mshinwell: the code ids of a call of known arity. The compiler
   says that "only the provided functions (or a simplified version
   thereof) can be called" (terms/call_kind.mli). Here the call is
   undefined unless the code id of the callee is one of those listed:
   this machine does not read what code is a newer version of (code
   states it, FlambdaModel.cm_newer_version_of, and
   FlambdaCodeVersionsSpec.code_age_of is the relation; discrepancy
   C0-1), so it reads a list as it stands. Simplify does leave a list
   that names older versions of the
   code of the closures that reach the call, where it has inlined a
   function that makes several closures and calls one of them; such a
   list, read as it stands, makes the compiler's own term undefined.
   So the list of a term of the model is meant to have those newer
   versions too: the test tool's conversion adds the ones that the
   metadata of code show and that are in scope at the call, which is
   trusted and not proved and may miss some (rocq/TRUST-LEDGER.md),
   and no statement here says of a list that it has them. The
   compiler relies on the list.
   Simplify meets it, in the code age relation, with the code id that
   the type of the callee gives, keeps what is related or of unknown
   relation, and makes the call [Invalid] if nothing is left
   (simplify/simplify_apply_expr.ml, [simplify_direct_function_call];
   types/env/code_age_relation.ml, [meet_set]); the zero_alloc
   checker takes the list for the callees (backend/cmm.mli,
   [Capply]). Nothing tests at run time that the callee is one of
   them. Asked of the developers: is the list a promise that every
   pass must keep true, as it is read here, and is "a simplified
   version" any newer version in the code age relation? And is the
   machine to read the relation that the code states, so that it
   reads the compiler's list as the compiler does?
   Decision D59. *)
Definition code_ids_allow (code_ids : option (list code_id))
    (called : code_id) : bool :=
  match code_ids with
  | Some ids => among called ids
  | None => true
  end.

(* The tests of a call of known arity on its arity and on the code of
   its callee: the call has one group of arguments at least; the code
   is bound, is not tupled, and has as many parameters as the call has
   groups of arguments. Arguments and parameters are counted by group,
   as the generic application counts them ([shape_of_code_call]), and
   not by the values that they unarize to: one group may stand for no
   value. *)
Definition known_arity_full (statics : static_env) (called : code_id)
    (args_arity : arity) : bool :=
  match args_arity, lookup called (static_code statics) with
  | _ :: _, Some c =>
    negb (code_is_tupled c)
    && Nat.eqb (length args_arity) (length (code_params_arity c))
  | _, _ => false
  end.

(* What the call of a closure is; [None] where it is undefined. A direct
   call must be to a closure of the code named. A call of known arity
   must be to a closure of code that its list allows ([code_ids_allow])
   and must pass the tests of [known_arity_full]; it is then what the
   call of unknown arity of the same closure is, which is a full call
   (FlambdaKnownAritySpec.known_arity_shape_statement). The code takes
   the arguments as they are, unless it is tupled: then the first
   argument is a tuple, and the code takes its fields followed by the
   other arguments ([arguments_for_code]). That is the rewrite of
   [simplify_direct_tuple_application], made by the machine: the
   compiler gives a tupled function a tuple wherever the call does not
   go by the code (a call of unknown arity), and at run time the
   closure's own entry point takes the tuple apart ([caml_tuplifyN]). *)

(* CR mshinwell: two calls are undefined in [shape_of_closure_call] on
   trust.
   - A call of a closure whose code is not bound, or is deleted (no code
     is found), while the closure itself is made, by every form of
     closure. It cannot be undefined where the closure is made, as a
     group may bind a symbol to a closure before it binds the code. It
     is right if code is deleted only when it is never called, which
     nothing checks; for the term after Simplify it is the safe side. It
     is not decided whether well-formedness is to ask that the code of
     every closure is bound by the time it is called, as it is to ask of
     the symbols a term mentions (decision D8). Decision D20.
   - A direct call of a closure of other code than the one named. The
     backend would run the code named, with that closure. Not certain
     where the two code ids are versions of one function: the compiler
     relates them by its code age relation, which this machine does not
     read (FlambdaCodeAgeCallsSpec.step_aged is a machine that is given
     a relation, and FlambdaCodeVersionsSpec.step_versions gives it the
     one that the code states). Discrepancy C0-1; no decision yet. *)

(* CR mshinwell: a direct call is a generic application here: with
   fewer or more arguments than the code has parameters it is a partial
   application or an over-application. That is how Simplify treats a
   call of any kind once it knows the callee ([simplify_function_call]
   sends all three to [simplify_direct_function_call], which goes by
   the number of arguments, subject to its tests of kinds and to the
   case where it makes no stub for a partial application: the comment
   on calls of known arity below), and it is what makes a call of unknown
   arity of a known closure the same as a direct call of its code
   whatever the number of arguments
   (FlambdaApplySpec.apply_indirect_known_statement). The backend reads
   a direct call as a full call: it stops on one that has not as many
   arguments as the code has parameters (to_cmm/to_cmm_expr.ml, "Wrong
   arity for direct call"). So the machine gives a meaning to direct
   calls that the backend refuses. No term that the compiler makes is
   known to have one: closure conversion makes a call direct only where
   it is full (from_lambda/closure_conversion.ml, [close_apply]). A
   call of known arity, which the backend also reads as a full call, is
   one here too (the next comment; decision D58). Whether a direct call
   that is not full should be undefined as well, or ruled out by
   well-formedness where the code is named, is not decided.
   Discrepancy C3-9, which is now of direct calls alone. *)
(* CR mshinwell: a call of known arity
   ([Call_kind.Function_call.Indirect_known_arity]) has a meaning here
   only where it is a full call: it has one group of arguments at
   least, and its callee is a closure of code that is bound, is not
   tupled, and has as many parameters as the call has groups of
   arguments ([code_ids_allow] and [known_arity_full] above). It is
   then the call of unknown arity of the same callee, which is that
   full call (FlambdaKnownAritySpec.known_arity_shape_statement).
   Every other call of known arity is undefined: with no group of
   arguments; of a partial application made at run time by a call of
   unknown arity; with fewer or more groups of arguments than the
   code has parameters, also where the call has one group; of tupled
   code.
   What the compiler does. Simplify makes a call of known arity in
   two places: from a call of unknown arity, where the type of the
   callee gives candidate code that is not tupled and has the arity
   of the call ([simplify_function_call]); and from a direct call
   whose code id it gives up
   ([simplify_function_call_where_callee's_type_unavailable]), which
   is a full call only if the direct call was. There is no general
   check that a call of known arity keeps the promise of its kind:
   Simplify tests what it learns of the callee, and may treat a
   mismatch of the number of groups as a partial application or an
   over-application (below); the backend emits no test at run time
   of the callee. The backend loads a code pointer from the closure,
   the first field for one group of arguments and the third for
   more, and calls it with the arguments given; it stops on a call
   with no group
   (to_cmm/to_cmm_expr.ml, the case [Indirect_known_arity];
   backend/cmm_helpers.ml, [indirect_full_call]). With two groups or
   more: a closure of code that is not tupled and has one parameter
   or none has no third field with a code pointer; of a closure of
   other code that does not have the number of parameters of the call,
   the third field is the code of the full application, which is
   then given another number of arguments than it takes. With one
   group the backend's call is that of the generic application; it
   is undefined here where the code has not one parameter, as the
   kind promises the arity and the reaper goes by that promise
   (identifiers/field.mli,
   [Known_arity_code_pointer]; to_cmm/to_cmm_set_of_closures.ml puts
   a function that fails in the first field where a set is marked
   [only_full_applications]). Simplify, once it knows the callee,
   treats a call of any kind by the number of its arguments
   ([simplify_direct_function_call]): with fewer it may make a
   closure, and with more it may split the call. Each has a test of
   its own, without which the call is made [Invalid] or the compiler
   stops: with more arguments, that the code of the callee returns
   one value, which the arguments that remain are then given to;
   with fewer, that the arity which the application itself gives for
   its result is one value. Where no stub is to be made for a
   partial application it treats the call as one whose callee is not
   known; and it stops on a call with no argument of code that has
   parameters.
   Where the model is stricter than the compiler, by choice. Three
   sorts of call of known arity are undefined here although the
   backend's call has the result of the generic application: of a
   partial application made at run time, given exactly the parameters
   that are left (it is a closure of what is left to apply; the
   compiler is not known to make such a call, and the value has no
   code id here); with one group of arguments, of code that is not
   tupled and has more parameters, which goes by the first field of
   the closure and returns a partial application; and with one group,
   of tupled code given its tuple, which goes by the same field to
   the function that takes the tuple apart. The last two are so only
   where that field has not been given the function that fails (a
   set marked [only_full_applications], above). Nothing of the kind
   is said of another mismatch: with two groups or more the call
   goes by a field that may hold no code, or gives code another
   number of arguments than it takes (above). Tupled code otherwise:
   Simplify takes a call of known arity, like a direct call, to give
   tupled code its components ([simplify_function_call],
   [call_must_be_detupled]), and the backend's call with two groups
   or more loads the code that takes them. Every call of known arity
   of tupled code is undefined here, so that every call of known
   arity that has a step is the call of unknown arity of the same
   callee, and the test tool refuses a unit that has a call of known
   arity and binds tupled code (the next comment).
   Asked of the developers: is a call of known arity whose callee
   does not have the arity of the call a broken promise, which a check
   could catch under [-flambda2-invariants] or in [to_cmm]; or has
   it the meaning of the generic application, which the backend
   would then have to keep? A direct call is still a generic
   application here (discrepancy C3-9, which is now of direct calls
   alone).
   Decision D58. *)
(* CR mshinwell: a direct call of tupled code gives it a tuple here, as
   a call of unknown arity does. In the compiler a direct call and a
   call of known arity are in the convention of the code: Simplify
   takes them to give tupled code the components
   ([simplify_function_call], the comment at [call_must_be_detupled]).
   So the compiler's direct calls and calls of known arity of tupled
   code are not in this fragment: a call of known arity of tupled code
   is undefined (the comment above), the test tool refuses both, and
   the [Direct] of this fragment says of tupled code what the compiler
   has no call kind for: the code is known and the argument is still
   the tuple. It is so in order that a call of unknown arity of a known
   closure is a direct call of its code whatever the code
   (FlambdaApplySpec.apply_indirect_known_statement), which the
   canonicalisation of a term by aliases relies on under every static
   environment. The other choice is a [Direct] in the convention of the
   code, as in the compiler, and a premise that the code is not tupled
   on that statement and on what is built on it. *)
Definition shape_of_closure_call (statics : static_env) (closure : value)
    (kind : call_kind) (vs : list value) (args_arity return_arity : arity)
    : option call_shape :=
  match closure_of statics closure with
  | Some (called, _) =>
    let expected :=
      match kind with
      | Direct named => Pos.eqb called named
      | Indirect_unknown_arity => true
      | Indirect_known_arity code_ids =>
        (code_ids_allow code_ids called
         && known_arity_full statics called args_arity)%bool
      end
    in
    match expected, lookup called (static_code statics) with
    | true, Some c =>
      let* '(vs', args_arity') := arguments_for_code statics c vs args_arity in
      shape_of_code_call closure c vs' args_arity' return_arity
    | _, _ => None
    end
  | None => None
  end.

(* What a call is. A call of unknown arity of a partial application is
   the call of its closure with the arguments that it has been given
   already, followed by those of the call, of which there must be one at
   least: the compiler makes a partial application a closure of code
   with the parameters that are left, and stops on a call of it with no
   argument. The arguments of the call must be of the kinds of the arity
   that the call is made at, and that is tested here, of the call's own
   arguments, as Simplify tests it of every call before it goes by the
   code of the callee ([simplify_apply_shared]; where the kinds
   disagree, [Application_argument_kind_mismatch]). The call of the
   closure tests the arguments kept and the new ones together, and in
   that test a partial application that no call made, one that keeps
   arguments that are not of the kinds of the arity it keeps, could
   hide a mismatch. A direct call of a partial application is
   undefined: it is a closure of no code of the term. So is a call of
   known arity (decision D58). *)
Definition shape_of_call (statics : static_env) (callee : value)
    (kind : call_kind) (vs : list value) (args_arity return_arity : arity)
    : option call_shape :=
  match kind, partial_application_of callee with
  | Indirect_unknown_arity, Some (closure, applied, applied_arity) =>
    match args_arity with
    | [] => None
    | _ :: _ =>
      if kinds_eqb (map kind_of_value vs) (unarize args_arity)
      then
        shape_of_closure_call statics closure Indirect_unknown_arity
          (applied ++ vs) (applied_arity ++ args_arity) return_arity
      else None
    end
  | _, _ => shape_of_closure_call statics callee kind vs args_arity return_arity
  end.

(* The value that the full call made by a call with no callee carries
   for its closure. Such a call has no closure. [Full_call] carries
   one, which [call_code] binds to [my_closure] only where the code
   says that [my_closure] is used; and a call with no callee is a full
   call only of code that says that it is not
   ([shape_of_no_callee_call]). So this value is bound to nothing, and
   nothing reads it. It is a constant of kind [Value]. *)
Definition no_closure : value := Value_const (Tagged_immediate 0).

(* What a call with no callee is ([Apply_expr.callee] is [None]): the
   full call of the code that it names, which runs with no closure.

   What the compiler does. Among function calls,
   [Apply_expr.invariant] allows no callee for a direct call only (it
   stops on another, "Missing callee"); an effect operation, which
   the model has not, has no callee either. Closure conversion makes
   a direct function call with no callee in classic mode, where the
   code called does not use its closure
   (from_lambda/closure_conversion.ml, [can_erase_callee]), and the
   reaper makes one where the callee is not used after it or the
   closure of the code called is unboxed (reaper/rebuild.ml,
   [rewrite_simple_opt]). At a direct call the backend passes the
   callee, as the last argument, only where the metadata of the code
   says [is_my_closure_used]; where the metadata says so and the call
   has no callee, the backend stops (to_cmm/to_cmm_expr.ml, "Need
   callee to compile call"). Where the backend makes the function of
   the code, it adds the parameter for [my_closure] by another flag,
   that of the body of the code
   ([Function_params_and_body.is_my_closure_used], which is true
   where the free names of the body are not known;
   to_cmm/to_cmm_set_of_closures.ml). The model has one field for
   the two flags (FlambdaModel.v, at [code_metadata]). Where Simplify
   finds the metadata of the code that a direct function call with
   no callee names, it takes the call for a full application
   ([simplify_function_call], by [simplify_direct_full_application]);
   where it does not find the metadata, it treats the call as one
   whose callee has no known type. The backend stops on a direct call
   whose arguments are not as many as the kinds of the parameter
   arity of the code, unarized ("Wrong arity for direct call"); that
   test compares no kind and no grouping.

   Here. The call is direct, and the code that it names is bound, is
   not tupled and says that [my_closure] is not used
   ([cm_is_my_closure_used]): otherwise the call is undefined. It is
   then a full call ([Full_call]), which [call_code] runs: the body of
   the code, with its parameters bound to the arguments and no
   binding added for the closure. The tests of [call_code] make it
   undefined unless the arity of the arguments is that of the
   parameters, so there is no partial application and no
   over-application of code with no closure. Decision D83. *)
(* CR mshinwell: a call with no callee of tupled code is undefined, and
   so is one that does not have the arity of the code. Closure conversion
   makes a call of tupled code indirect, with its callee, and omits the
   callee of a full call only. Not known: whether the reaper makes a
   call with no callee of tupled code, or one that is not a full call.
   Discrepancy C3-12. A call with no callee of code that is not bound,
   or is deleted, is undefined on the same trust as the call of a
   closure of such code (the first point of the CR at
   [shape_of_closure_call]; decision D20). *)
Definition shape_of_no_callee_call (statics : static_env) (kind : call_kind)
    (vs : list value) (args_arity : arity) : option call_shape :=
  match kind with
  | Direct named =>
    match lookup named (static_code statics) with
    | Some c =>
      if (code_is_tupled c || code_is_my_closure_used c)%bool then None
      else Some (Full_call no_closure c vs args_arity)
    | None => None
    end
  | Indirect_unknown_arity | Indirect_known_arity _ => None
  end.

(* A call of a given shape runs. A full call is made at the return arity
   of the call and returns to its return continuation. The full call
   inside an over-application is made at the result arity of the code,
   and returns to what is left of the application
   ([Over_application]); its exception continuation is that of the
   call. [return_partial] is what is done with a partial application: it
   is given to the return continuation of the call ([call_function]
   below). *)
Definition run_call (return_partial : value -> step_result)
    (shape : option call_shape) (return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env)
      (hp : heap) (rd : read_record) : step_result :=
  match shape with
  | Some (Full_call closure c vs args_arity) =>
    call_code closure c vs args_arity return_arity return_to exn_to statics hp
      rd
  | Some (Over_call closure c vs remaining args_arity remaining_arity) =>
    call_code closure c vs args_arity (code_result_arity c)
      (Over_application remaining remaining_arity return_arity return_to
         exn_to)
      exn_to statics hp rd
  | Some (Partial_call partial) => return_partial partial
  | None => Undefined
  end.
