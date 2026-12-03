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

(* The following attribution account is retained from this file before it was
   split. In that account, 'this file' and 'the rest of the file' mean the
   pre-split FlambdaSemanticsSpec.v. The three definitions it names,
   [tuple_access], [tuple_fields_from] and [detuple], are now in
   FlambdaCallSpec.v, moved there with their comments unchanged. The five
   files of the split retain this file's former header. *)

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

(* The account that follows is of the machine as a whole. It was written when
   this one file held the machine. Since the split, what it describes is in
   five files: FlambdaStateSpec.v, FlambdaEvalSpec.v, FlambdaCallSpec.v,
   FlambdaControlFlowSpec.v and this file, which exports the others. Where
   the account says 'this file', read those five files; its list of what is
   to be reviewed is not a list of where each declaration now stands. *)

(* Execution of the terms of FlambdaModel.v, and what it means for two
   terms to behave alike.

   This file is to be reviewed: [closure_of], [closure_in_set],
   [project_value_slot], [project_function_slot], [eval_named],
   [eval_static_bindings], [call_code], [tuple_fields], [detuple],
   [arguments_for_code], [shape_of_code_call], [shape_of_closure_call],
   [shape_of_call], [no_closure], [shape_of_no_callee_call],
   [run_call], [apply_cont_value], [with_extra_args], [eval_callee],
   [call_function], [call_no_callee] and the rules of [step], then
   [behaves], [equivalent] and [refines]. The values, the
   static environment and the reading of allocated values are in
   FlambdaValueSpec.v, and what the primitives compute is in
   FlambdaPrimitiveSpec.v; this file exports both.

   The semantics is an abstract machine. A state is an expression with an
   environment giving values to variables, one giving closures to
   continuations, and the static environment; [step] is a function, so
   execution is deterministic by construction. A continuation closure keeps
   the environments of its definition, so no substitution is involved and
   binders may shadow.

   The static environment is what [Let_static] has bound so far: the code
   of code ids, and the values that symbols point to. It is global: it is
   not kept in closures, and only grows. A symbol is a value by itself, a
   pointer ([Value_symbol]), whether or not it is bound; what it points to
   is looked up where it is used, as a closure to call or to project
   from. So a group of bindings may be recursive, and static data cyclic.
   A [Let_static] is executed where it stands; nothing lifts it.

   Simplify takes a [Let_static] at the toplevel of a compilation unit
   only; a well-formed unit has its [Let_static]s outside loops and
   code. FlambdaWellFormedSpec.v has both conditions. The machine keeps
   static bindings out of the two places where one could be executed more
   than once: calling code whose body binds something static is
   undefined, and so is a [Let_cont_recursive] one of whose handlers does
   ([binds_statics]). It also makes undefined binding a code id or a
   symbol that is bound already. So what a name is bound to never changes
   in a run, and what is known of the static environment where a handler
   is defined still holds where it runs. The rest of the condition, that
   the handler of a non-recursive continuation with static bindings
   postdominates its body, is not the machine's to check.

   A continuation with no binding stands for a way out of the term: the
   return or exception continuation of the enclosing unit. Applying one
   ends execution: the result [Exit] carries the continuation, its
   arguments, and the heap and the read record of the state. What is
   observed of an exit ([Exits]) is the continuation, the values and
   the heap, and not the read record.

   A state has a heap (FlambdaHeapSpec.v: locations bound to cells, a
   cell being a block with an identity or a mutable array) and a read
   record (FlambdaValueSpec.read_record). A [Let] of a primitive is
   run on the heap ([exec_named], by FlambdaHeapSpec.exec_prim): a
   primitive of the heap makes a cell or writes to one, and a load,
   [Get_tag], [Is_int], [Is_null], [Opaque_identity], the length of an
   array and [Phys_equal] read a cell, or answer of it, where they are
   given a location. A step changes the heap only at a [Let]
   ([step_heap_statement]). The read record is carried: nothing adds
   to it ([step_keeps_reads_statement]) and nothing reads it
   ([step_ignores_reads_statement]; decisions D49 and D52). Two exits
   are compared with their heaps, which must
   be equal ([refines]). That is the strict relation. Decision D40
   (27 November 2026) is that a refinement observes neither a cell
   that the values of the exit do not reach nor which location a cell
   is at: the relation that observes neither is
   FlambdaUpToLocationsSpec.refines_up_to_locations, which stands
   beside [refines] and which [refines] implies. A statement says
   which of the two it concludes; the comment at [refines] says more.

   A function call ([call_function]) runs the body of the code of the
   closure called, with the code's return and exception continuations
   standing for the caller's. There is no stack. Where the code
   returns, the values must be of the kinds of the return arity of the
   call ([Return_at]).

   A call need not give a function as many arguments as its code has
   parameters: it is the generic application of the compiler
   ([shape_of_call] says what a call is). With fewer arguments it makes
   a partial application, a value of its own that keeps the closure and
   the arguments so far ([Value_partial_application]), and gives it to
   the return continuation of the call; an indirect call of that value
   with more arguments is the call of the closure with all of them. With
   more arguments it is a full call with the first of them, whose result
   is then called with the rest: the full call returns to what is left
   of the application ([Over_application]), which is a continuation that
   no term names. A partial application is not a closure: nothing can be
   projected from it, and a direct call of it is undefined. The compiler
   has no such value: Simplify turns the partial application of a
   function it knows into a closure of new code, and at run time one of
   a function it does not know is a closure of [caml_curryN]. The
   machine cannot make code, and its one value stands for both.

   Tupled code (FlambdaModel.code_is_tupled) has a parameter for each
   component of a tuple, and a call gives its closure one argument, the
   tuple, in place of them ([detuple]): the machine reads the fields of
   the tuple as Simplify's projections do ([tuple_fields]) and goes on
   with them as the arguments, followed by any others that the call
   gives. Every call of this fragment does so, a direct one too; the
   compiler's direct call of tupled code, which gives the code the
   components themselves, is not in the fragment.

   Exceptions. An exception handler is a continuation; a raise is an
   [Apply_cont] of it, the exception being the first argument; and a call
   names the continuation that its exceptions go to, with extra
   arguments, which the call evaluates: the callee raises to the caller's
   handler applied to the exception followed by them ([with_extra_args]).
   The two calls that an over-application makes, the full call and the
   call of its result, raise to that one continuation with those extra
   arguments.
   So where an exception goes is said by the term, as for any
   continuation, and the machine has no stack of handlers: a trap action
   ([Push], [Pop]) is not executed. The code that the backend makes does
   have such a stack and goes by it, not by the names. The front end
   builds terms in which the two cannot differ: a raise, and a call
   that raises, names the handler installed last.
   FlambdaWellFormedSpec.v has that discipline as a check of a term
   ([traps_well_formed]). FlambdaTrapSpec.v has a second machine, which
   goes by a stack of handlers as the backend's code does, and the
   statement that the two machines of the model behave alike on a unit
   that passes the check and whose binders are distinct. That the
   backend's code behaves as that second machine is not stated, and
   nothing proves it. There are no backtraces, so the kind of a raise
   changes nothing. The exception is any value: nothing here says what
   an exception is made of.

   A set of closures has functions, each the code of a function slot, and
   value slots, which the functions share. Each closure of the set is a
   value of its own: the set and the function slot the closure is at
   ([Value_closure_of_set]). The closures of one set differ in that slot
   only; a closure does not hold the others. Calling a closure runs the
   code of its slot with [my_closure] bound to that closure, where the
   code says that its body may use [my_closure] ([call_code]), so the
   functions of a set have each their own [my_closure], and reach one
   another by projecting a function slot from it
   ([project_function_slot]): that is how a set is recursive, and no value
   is cyclic. The closures of a static set are symbols, each bound to its
   closure with the symbols of the others ([Static_closure_of_set]);
   projecting a function slot from a symbol gives the symbol of that
   slot. A closure has no identity: two sets made alike are equal.

   A [Let_set_of_closures] makes the closures of a new set and binds its
   variables to them in one step, the first variable to the closure at
   the first function slot of the set and so on ([set_closure_values]).
   It changes no heap. The CRs before [step] say where it has no step.

   The closures of a set of one function whose function slot is not named
   ([Value_closure], [Static_closure]) are those of the fragment before
   function slots. They are read as the closure at
   [unnamed_function_slot] of a set with that one function.

   These definitions can express sets of closures that the compiler does
   not make. In a set the compiler makes, every closure is at a function
   slot of the set, no function slot and no value slot is given twice,
   the functions have each their own code, and the symbols of a static
   set are bound together, each to the closure at its slot. What the
   machine does with the other sets is a choice, not a model of the
   compiler:
   - a closure at a function slot that is not among those of its set is
     not made: making one is undefined
     ([closure_of_set_made_statement],
     [static_closure_of_set_made_statement]). A value of that shape may
     still be in an environment given to a statement; it is not a closure
     ([closure_in_set]), so calling it or projecting from it is undefined;
   - where a function slot or a value slot is given twice, the first of
     the two is the one found, as everywhere in FlambdaMapSpec.v. The
     second is not removed: every value slot is evaluated where the set
     is made, so a second one that has no value makes that undefined,
     and the closure holds both lists as they were given;
   - a set in which two function slots have the same code is made, and
     each of its closures runs that code; so are two static sets of one
     group that have the same code;
   - a closure of code that is not bound is made, and calling it is
     undefined, as for the closures of the fragment before;
   - nothing checks that the symbols a static closure names as those of
     the closures of its set are bound to them. A projection from it
     gives the symbol named, bound or not, as a symbol is a value whether
     or not it is bound. FlambdaClosuresSpec.v says what holds of a set
     whose symbols are bound as [bind_closures] binds them
     ([static_set_bound]).
   A unit that makes only sets such as the compiler's is well-formed
   (FlambdaWellFormedSpec.sets_well_formed, a check, which does not look
   at value slots). The statements of this file are about every term and
   every environment, those that no well-formed unit reaches included;
   FlambdaClosuresSpec.v says what more holds of the run of a
   well-formed unit.

   Execution is undefined ([Undefined]) at [Invalid], at an unbound variable,
   at a continuation applied to the wrong number of arguments, at a
   function called with as many arguments as it has parameters at
   arities that are not those of its code, or with fewer or more
   arguments at arities that the compiler does not take for a partial
   application or an over-application, or with arguments that are not
   of the kinds of the call's arity, at a call of a partial application
   that is direct or gives it no argument, at a call of tupled code
   whose first argument is not a tuple with one field of kind [Value]
   for each parameter of the code,
   at a [Let] whose defining expression has a value of another kind than
   the [Let] gives its variable, at a handler applied to values of other
   kinds than it gives its parameters,
   at a [Switch] whose scrutinee is not a naked immediate with
   an arm, where a primitive has no value, at a call of what is not a
   closure, of a closure whose code is not bound, or directly of a closure
   of other code than the one named, at the projection of a value slot
   from what is not a closure with that slot, at the projection of a
   value slot or of a function slot that names the function slot it
   projects from, from what is not a closure at that function slot of a
   set with the slot asked for, and where a closure is made, by a [Let] or
   statically, at a function slot that is not among those of its set.
   A transformation may do anything to a term whose
   execution is undefined: that is [refines], the statement of correctness
   to use for a transformation; [equivalent] is the stronger, symmetric one.
   [refines_defined_statement] and [refines_antisymmetric_statement] say how
   the two are related.

   Kinds. The kinds and arities that terms carry (FlambdaModel.v) are
   tested where a variable is bound and where code returns, and
   nowhere else. A call
   ([call_function]) is undefined unless it agrees with the code called,
   in the three ways given at [call_code] for a full call and in those
   given at [shape_of_closure_call] for the others. Simplify assumes
   each of them, and a well-typed program whose types are refined by a
   GADT can break the second and the third in a branch that is never
   run. A [Let] is
   undefined unless the value of its defining expression is of its kind
   ([step]), and the application of a handler unless the values are of
   the kinds of its parameters ([apply_cont_value]). So, in every run, a
   variable is bound only to a value of the kind that its binder gives
   (FlambdaWellKindedSpec.v has the statements). The CR at [step] says
   why the last two are less certain than the first. And code that a
   call runs is undefined where it returns values of other kinds than
   those of the return arity of the call ([call_code],
   [apply_cont_value]; decision D81).

   The primitives are those of FlambdaPrimitiveModel.v, and
   [FlambdaPrimitiveSpec.eval_prim] says what each computes. A law of a
   primitive (say, that an addition commutes) is a lemma about it.

   The lemmas and the proofs are in FlambdaSemanticsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
From OxCamlFlambda2 Require Export FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSubkindSpec.
(* The definitions of the state, of the evaluation, of the calls and of the
   control flow that the account above names are in FlambdaStateSpec.v,
   FlambdaEvalSpec.v, FlambdaCallSpec.v and FlambdaControlFlowSpec.v, which
   this file exports. *)
From OxCamlFlambda2 Require Export FlambdaStateSpec FlambdaEvalSpec
  FlambdaCallSpec FlambdaControlFlowSpec.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [closure_of] and [closure_in_set] see the same closures: the code of a
   closure is the code of the function slot it is at. *)
Definition closure_in_set_of_statement : Prop :=
  ∀ (statics : static_env) (v : value) (code : code_id)
    (value_slots : list (value_slot * value)),
    closure_of statics v = Some (code, value_slots)
    <-> ∃ (slot : function_slot)
          (function_decls : list (function_slot * code_id)),
          closure_in_set statics v = Some (slot, function_decls, value_slots)
          ∧ lookup slot function_decls = Some code.

(* A closure is at one of the function slots of its set. *)
Definition closure_in_set_slot_statement : Prop :=
  ∀ (statics : static_env) (v : value) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value)),
    closure_in_set statics v = Some (slot, function_decls, value_slots) ->
    is_bound slot function_decls = true.

(* A value slot is projected only from a closure at [project_from], and is
   then the value of the slot. *)
Definition project_value_slot_defined_statement : Prop :=
  ∀ (statics : static_env) (project_from : function_slot)
    (slot : value_slot) (v w : value),
    project_value_slot statics project_from slot v = Some w
    <-> ∃ (function_decls : list (function_slot * code_id))
          (value_slots : list (value_slot * value)),
          closure_in_set statics v
          = Some (project_from, function_decls, value_slots)
          ∧ lookup slot value_slots = Some w.

(* A function slot is projected only from a closure at [move_from] of a
   set that has [move_to]. These are necessary conditions: from a symbol
   the projection also needs the set to name a symbol for [move_to]. *)
Definition project_function_slot_defined_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (v w : value),
    project_function_slot statics move_from move_to v = Some w ->
    ∃ (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * value)) (code code' : code_id),
      closure_in_set statics v = Some (move_from, function_decls, value_slots)
      ∧ lookup move_from function_decls = Some code
      ∧ lookup move_to function_decls = Some code'.

(* From a closure made by a [Let] it gives the closure of the same set at
   the other slot. *)
Definition project_function_slot_of_set_statement : Prop :=
  ∀ (statics : static_env) (move_from move_to : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * value)) (code code' : code_id),
    lookup move_from function_decls = Some code ->
    lookup move_to function_decls = Some code' ->
    project_function_slot statics move_from move_to
      (Value_closure_of_set move_from function_decls value_slots)
    = Some (Value_closure_of_set move_to function_decls value_slots).

(* What is made at a function slot of a set, by a [Let] or statically, is
   a closure at that slot of that set: a closure at a slot that its set
   has not got is not made. *)
Definition closure_of_set_made_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (slot : function_slot)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (v : value),
    eval_named statics vars (Closure_of_set slot function_decls value_slots)
    = Some v ->
    ∃ slot_values : list (value_slot * value),
      eval_value_slots vars value_slots = Some slot_values
      ∧ closure_in_set statics v = Some (slot, function_decls, slot_values).

Definition static_closure_of_set_made_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (slot : function_slot)
    (closure_symbols : list (function_slot * symbol))
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (s : symbol)
    (allocated : statically_allocated_value),
    eval_static_const vars
      (Static_const_closure_of_set slot closure_symbols function_decls
         value_slots)
    = Some allocated ->
    lookup s (static_values statics) = Some allocated ->
    ∃ slot_values : list (value_slot * value),
      eval_value_slots vars value_slots = Some slot_values
      ∧ closure_in_set statics (Value_symbol s)
        = Some (slot, function_decls, slot_values).

(* The value of the callee of a call, where the call names one. *)
Definition eval_callee (vars : env) (ap : apply_expr) : option value :=
  match ap_callee ap with
  | Some callee => eval_simple vars callee
  | None => None
  end.

(* A call: what [shape_of_call] says it is runs, and a partial
   application is given to the return continuation of the call. *)
Definition call_function (callee : value) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env)
      (hp : heap) (rd : read_record) : step_result :=
  run_call (fun partial => apply_cont_value return_to [partial] statics hp rd)
    (shape_of_call statics callee kind vs args_arity return_arity)
    return_arity return_to exn_to statics hp rd.

(* A call with no callee. [step] evaluates its arguments and the extra
   arguments of its exception continuation, as it does of every call,
   and resolves its continuations; then what [shape_of_no_callee_call]
   says the call is runs. That is never a partial application. *)
Definition call_no_callee (kind : call_kind) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  run_call (fun _ => Undefined)
    (shape_of_no_callee_call statics kind vs args_arity) return_arity
    return_to exn_to statics hp rd.

(* CR mshinwell: a [Let] of a value of another kind than the one it
   gives its variable is undefined, and so is a handler applied to
   values of other kinds than those of its parameters
   ([apply_cont_value]). It is not certain that this is right. The
   compiler stops on a term in which it sees such a mismatch, so
   Simplify never turns one into [Invalid], and no well-typed program is
   known to produce one: nothing in the compiler says what such a term
   means. The other reading is that the kind a binder gives has no
   effect on execution; then nothing says that a variable holds a value
   of its kind, and the rewrites that remove a binding need not test
   kinds (FlambdaNormaliseSpec.v).
   Not tested under either reading: the kind of a field of a static
   block or of a value slot, where it is stored (the fields of a block
   that a primitive makes are tested, as arguments of the primitive:
   FlambdaPrimitiveSpec.eval_variadic_primitive); the kinds of the
   values that the term itself gives to a way out of it; and the extra
   arguments of the exception continuation of a call, against the
   kinds that the call gives them. The handler that an exception
   reaches with the extra arguments tests them against its own kinds.
   The values that code returns are tested against the return arity of
   the call that runs it ([call_code]; decision D81), which is
   compared with the result arity of the code as two annotations, and
   then by the handler that they return to, against its own kinds.
   Decision D10. *)

(* CR mshinwell: a [Let_set_of_closures] that has not as many variables
   as its set has functions, or whose set has no function, is undefined
   (in [step], the test that [function_decls] is not empty, and
   [bind_params], which gives nothing where the two lists differ in
   length). The compiler has no check of the number where the [Let] is
   built ([Let_expr.create], terms/flambda.ml, checks the constructors
   only), and pairs the variables with the function slots in order where
   it reads the [Let] ([List.fold_left2] in
   simplify/simplify_set_of_closures.ml and in
   to_cmm/to_cmm_set_of_closures.ml), which fails where the lengths
   differ; a pattern with no variable cannot be built
   ([Bound_pattern.set_of_closures]). The other choice is to bind as many
   variables as there are closures for and to go on.
   FlambdaWellFormedSpec.well_formed_unit refuses a unit that has such a
   binding (row 15 of the table of requests/C0-well-formed.md). Decision
   D82. *)

(* CR mshinwell: a [Let_set_of_closures] that binds one variable twice
   binds it to the later of its closures ([bind_params] binds the
   variables in order, so a later one hides an earlier one), as a handler
   that has one parameter twice binds it to the later argument. The other
   choice is that such a binding is undefined. No term of the compiler is
   known to have one, and nothing in the compiler was found that checks
   it; FlambdaWellFormedSpec.well_formed_unit refuses a unit that has one
   (FlambdaBindersSpec.binders_distinct). Decision D82. *)

Definition step (s : state) : step_result :=
  match s with
  | State (Let x kind defining_expr body) vars conts statics hp rd =>
    match exec_named statics hp rd vars defining_expr with
    | Some (v, hp', rd') =>
      if kind_eqb (kind_of_value v) kind
      then Step (State body ((x, v) :: vars) conts statics hp' rd')
      else Undefined
    | None => Undefined
    end
  | State (Let_set_of_closures bound_vars function_decls value_slots body)
      vars conts statics hp rd =>
    match function_decls, eval_value_slots vars value_slots with
    | _ :: _, Some vs =>
      match
        bind_params bound_vars (set_closure_values function_decls vs) vars
      with
      | Some vars' => Step (State body vars' conts statics hp rd)
      | None => Undefined
      end
    | [], _ | _, None => Undefined
    end
  | State (Let_static bindings body) vars conts statics hp rd =>
    match eval_static_bindings vars bindings statics with
    | Some statics' => Step (State body vars conts statics' hp rd)
    | None => Undefined
    end
  | State (Let_cont_non_recursive k h body) vars conts statics hp rd =>
    Step (State body vars ((k, Closure h vars conts []) :: conts) statics hp rd)
  | State (Let_cont_recursive handlers body) vars conts statics hp rd =>
    if handlers_bind_statics handlers then Undefined
    else
      Step
        (State body vars (rec_closures handlers vars conts ++ conts) statics hp
           rd)
  | State (Apply ap) vars conts statics hp rd =>
    match ap_callee ap with
    | Some callee_simple =>
      match
        eval_simple vars callee_simple, eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some callee, Some vs, Some extra =>
        call_function callee (ap_call_kind ap) vs (ap_args_arity ap)
          (ap_return_arity ap) (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics hp rd
      | _, _, _ => Undefined
      end
    | None =>
      match
        eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some vs, Some extra =>
        call_no_callee (ap_call_kind ap) vs (ap_args_arity ap)
          (ap_return_arity ap) (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics hp rd
      | _, _ => Undefined
      end
    end
  | State (Apply_cont ac) vars conts statics hp rd =>
    match eval_simples vars (ac_args ac) with
    | Some vs => apply_continuation (ac_continuation ac) vs conts statics hp rd
    | None => Undefined
    end
  | State (Switch scrutinee arms) vars conts statics hp rd =>
    match eval_simple vars scrutinee with
    | Some v =>
      match naked_immediate_of_value v with
      | Some i =>
        match find_arm i arms with
        | Some ac => Step (State (Apply_cont ac) vars conts statics hp rd)
        | None => Undefined
        end
      | None => Undefined
      end
    | None => Undefined
    end
  | State Invalid _ _ _ _ _ => Undefined
  end.

(* At most [fuel] steps: the state reached, or how execution ended. *)
Fixpoint run (fuel : nat) (s : state) : step_result :=
  match fuel with
  | O => Step s
  | S fuel =>
    match step s with
    | Step s' => run fuel s'
    | result => result
    end
  end.

(* ======================================================================== *)
(* A [Let] and the heap                                                     *)
(* ======================================================================== *)

(* What [exec_named] does, said without saying what the primitives of
   the heap do. A primitive is run by FlambdaHeapSpec.exec_prim, and
   these statements are proved of [exec_named] so defined, from
   statements of FlambdaHeapSpec.v about [exec_prim]:
   [exec_prim_heap_statement], [exec_prim_eval_prim_statement],
   [eval_prim_exec_prim_statement], [exec_prim_no_location_statement],
   [exec_prim_evolves_statement] and [no_coeffects_statement]. They
   are how a proof reasons about the step of a [Let].

   A named expression that is not a primitive does not look at the heap:
   it has the value that [eval_named] gives it, and the heap is as it
   came. *)
Definition exec_named_not_prim_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (d : named),
    (∀ (p : prim) (args : list simple), d <> Prim p args) ->
    exec_named statics hp rd vars d
    = let* v := eval_named statics vars d in
      Some (v, hp, rd).

(* A primitive is run on the values of its arguments: two lists of
   arguments that have the same values, each under its environment, do
   the same. *)
Definition exec_named_args_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars vars' : env)
    (p : prim)
    (args args' : list simple),
    eval_simples vars' args' = eval_simples vars args ->
    exec_named statics hp rd vars' (Prim p args')
    = exec_named statics hp rd vars (Prim p args).

(* And a primitive has no value when one of its arguments has none. *)
Definition exec_named_no_args_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple),
    eval_simples vars args = None ->
    exec_named statics hp rd vars (Prim p args) = None.

(* A primitive depends on the static environment only through what the
   symbols among the values of its arguments are bound to; and one that
   has a value keeps it, and returns the same heap, when the static
   environment grows: when each of those symbols that is bound stays
   bound to the same thing (FlambdaHeapSpec.exec_prim_static_values_statement
   and exec_prim_statics_extend_statement, which are the two statements
   of FlambdaPrimitiveSpec.v on a heap). *)
Definition exec_named_static_values_statement : Prop :=
  ∀ (statics statics' : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple),
    (∀ (vs : list value) (s : symbol),
      eval_simples vars args = Some vs ->
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = lookup s (static_values statics')) ->
    exec_named statics hp rd vars (Prim p args)
    = exec_named statics' hp rd vars (Prim p args).

Definition exec_named_statics_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (p : prim)
    (args : list simple) (v : value),
    (∀ (vs : list value) (s : symbol)
       (allocated : statically_allocated_value),
      eval_simples vars args = Some vs ->
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = Some allocated ->
      lookup s (static_values statics') = Some allocated) ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    exec_named statics' hp rd vars (Prim p args) = Some (v, hp', rd').

(* Only a primitive of the heap changes the heap. *)
Definition exec_named_heap_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (d : named)
    (v : value),
    (∀ (q : heap_primitive) (args : list simple), d <> Prim (Heap q) args) ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    hp' = hp.

(* A primitive that does not read the heap
   (FlambdaHeapSpec.prim_reads_heap) and that has a value has it by
   [eval_named], and leaves the heap and the read record as they came.
   The last is not the record doing nothing: such a primitive reads no
   cell, so there is nothing for it to record. *)
Definition exec_named_eval_named_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (p : prim)
    (args : list simple) (v : value),
    prim_reads_heap p = false ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    eval_named statics vars (Prim p args) = Some v ∧ hp' = hp ∧ rd' = rd.

(* And it has the value that [eval_named] gives it, when the locations
   among the values of its arguments are bound in the heap. *)
Definition eval_named_exec_named_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple) (vs : list value) (v : value),
    prim_reads_heap p = false ->
    eval_simples vars args = Some vs ->
    (∀ l : location, Value_location l ∈ vs -> is_bound l hp = true) ->
    eval_named statics vars (Prim p args) = Some v ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp, rd).

(* A primitive that is not of the heap, applied to arguments none of
   whose values is a location, is as [eval_named] has it: a read of a
   block that is a value or that a symbol is bound to, for one. *)
Definition exec_named_no_location_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (p : prim)
    (args : list simple) (vs : list value),
    (∀ q : heap_primitive, p <> Heap q) ->
    eval_simples vars args = Some vs ->
    (∀ l : location, Value_location l ∉ vs) ->
    exec_named statics hp rd vars (Prim p args)
    = let* v := eval_named statics vars (Prim p args) in
      Some (v, hp, rd).

(* The heap after is one that the heap before evolves to
   (FlambdaHeapSpec.heap_evolves): what is bound stays bound, and what
   is not mutable stays as it is. So does the heap of a state at each
   step. *)
Definition exec_named_evolves_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record) (vars : env)
    (d : named)
    (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') -> heap_evolves hp hp'.

Definition step_evolves_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' -> heap_evolves (state_heap s) (state_heap s').

(* A step changes the heap only at a [Let]: there the heap after is the
   one that the defining expression leaves, and at every other
   construct it is the heap before. *)
Definition step_heap_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' ->
    state_heap s' = state_heap s
    ∨ ∃ (x : variable) (kind : flambda_kind) (d : named) (body : expr)
        (v : value),
        state_expr s = Let x kind d body
        ∧ exec_named (state_statics s) (state_heap s) (state_reads s)
          (state_vars s) d
          = Some (v, state_heap s', state_reads s').

(* An exit leaves the heap of the state that exits: the steps that can
   exit are a call and the application of a continuation, and neither
   changes the heap. *)
Definition step_exit_heap_statement : Prop :=
  ∀ (s : state) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    step s = Exit k vs hp rd -> hp = state_heap s.

(* A named expression that is stable (FlambdaHeapSpec.named_stable: not a
   primitive, or a primitive with no effects and no coeffects) and that
   has a value has the same value, and changes nothing, in every heap
   that the heap evolves to. This is what keeps a fact about the value
   of a variable across the steps that follow, stores among them. *)
Definition exec_named_stable_statement : Prop :=
  ∀ (statics : static_env) (hp hp' later : heap) (rd rd' rd_later : read_record)
    (vars : env) (d : named)
    (v : value),
    named_stable d = true ->
    heap_evolves hp later ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    exec_named statics later rd_later vars d = Some (v, later, rd_later).

(* A primitive makes its value, and what it puts in the heap, out of
   the values of its arguments and of what the heap holds
   (FlambdaHeapSpec.exec_prim_preserves_statement, which is
   FlambdaPrimitiveSpec.eval_prim_preserves_statement on a heap). *)
Definition exec_named_preserves_statement : Prop :=
  ∀ (P : value -> Prop) (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (vars : env)
    (p : prim) (args : list simple) (v : value),
    holds_of_numbers P ->
    holds_of_blocks P ->
    holds_of_arrays P ->
    holds_in_static_blocks statics P ->
    holds_in_static_arrays statics P ->
    (∀ l : location, P (Value_location l)) ->
    (∀ vs : list value,
      eval_simples vars args = Some vs -> ∀ arg : value, arg ∈ vs -> P arg) ->
    heap_values_all P hp ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    P v ∧ heap_values_all P hp'.

(* ======================================================================== *)
(* The read record does nothing yet                                         *)
(* ======================================================================== *)

(* The record is carried by the machine and is not yet used: nothing
   looks at it and nothing adds to it. That is said here, once. Decisions
   D49 and D52 change [exec_named], and these statements with it. *)

(* A state with another record, and what a step or a run comes to with
   another record. *)
Definition with_reads (rd : read_record) (s : state) : state :=
  State (state_expr s) (state_vars s) (state_conts s) (state_statics s)
    (state_heap s) rd.

Definition result_with_reads (rd : read_record) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (with_reads rd s)
  | Exit k vs hp _ => Exit k vs hp rd
  | Undefined => Undefined
  end.

(* Nothing looks at the record: with another record the executor of a
   named expression and a step do what they do with this one, where
   they fail and where a step is undefined as well. *)
Definition exec_named_ignores_reads_statement : Prop :=
  ∀ (statics : static_env) (hp : heap) (rd1 rd2 : read_record) (vars : env)
    (d : named),
    exec_named statics hp rd2 vars d
    = match exec_named statics hp rd1 vars d with
      | Some (v, hp', _) => Some (v, hp', rd2)
      | None => None
      end.

Definition step_ignores_reads_statement : Prop :=
  ∀ (rd : read_record) (s : state),
    step (with_reads rd s) = result_with_reads rd (step s).

(* Nothing adds to the record: the executor gives back the record it was
   given, and a step leaves the record of the state. *)
Definition exec_named_keeps_reads_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (d : named) (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') -> rd' = rd.

Definition step_keeps_reads_statement : Prop :=
  ∀ s : state, result_with_reads (state_reads s) (step s) = step s.

(* What the heap and the record of a state may become. While the record
   does nothing: the heap evolves (FlambdaHeapSpec.heap_evolves) and the
   record stays. Decisions D49 and D52 change this definition, not the
   two statements under it. *)
Definition memory_evolves (hp : heap) (rd : read_record) (hp' : heap)
    (rd' : read_record) : Prop :=
  heap_evolves hp hp' ∧ rd' = rd.

Definition memory_evolves_refl_statement : Prop :=
  ∀ (hp : heap) (rd : read_record), memory_evolves hp rd hp rd.

Definition memory_evolves_trans_statement : Prop :=
  ∀ (hp1 hp2 hp3 : heap) (rd1 rd2 rd3 : read_record),
    memory_evolves hp1 rd1 hp2 rd2 ->
    memory_evolves hp2 rd2 hp3 rd3 ->
    memory_evolves hp1 rd1 hp3 rd3.

(* The executor of a named expression and a step only do that. *)
Definition exec_named_memory_evolves_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (d : named) (v : value),
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    memory_evolves hp rd hp' rd'.

Definition step_memory_evolves_statement : Prop :=
  ∀ s s' : state,
    step s = Step s' ->
    memory_evolves (state_heap s) (state_reads s) (state_heap s')
      (state_reads s').

(* A stable primitive (FlambdaHeapSpec.stable_prim) that has run runs
   again where it left the heap and the record, with the same value, and
   changes neither. *)
Definition stable_prim_again_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (p : prim) (args : list simple) (v : value),
    stable_prim p = true ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp', rd') ->
    exec_named statics hp' rd' vars (Prim p args) = Some (v, hp', rd').

(* It stays: a stable primitive that runs and changes nothing does the
   same wherever the heap and the record evolve to. *)
Definition stable_prim_stays_statement : Prop :=
  ∀ (statics : static_env) (hp hp2 : heap) (rd rd2 : read_record)
    (vars : env) (p : prim) (args : list simple) (v : value),
    stable_prim p = true ->
    exec_named statics hp rd vars (Prim p args) = Some (v, hp, rd) ->
    memory_evolves hp rd hp2 rd2 ->
    exec_named statics hp2 rd2 vars (Prim p args) = Some (v, hp2, rd2).

(* ======================================================================== *)
(* Where a state holds values                                               *)
(* ======================================================================== *)

(* An invariant of a run that is about values (they are well formed, the
   symbols in them are bound) has to hold of every value that a state
   holds. This is where they are, said once: a new place for values, such
   as a heap, is added here.

   [P] is asked of every value that an environment binds, shadowed
   bindings included. *)
Definition env_values_all (P : value -> Prop) (vars : env) : Prop :=
  Forall (fun binding => P (snd binding)) vars.

(* A continuation holds the values of the environment that its closure
   keeps, and those that the continuations it keeps hold. A way out holds
   none. A continuation with extra arguments holds those, and what the
   continuation inside holds. What the return continuation of code
   stands for holds what the continuation that the call returns to
   holds. *)
Fixpoint cont_values_all (P : value -> Prop) (c : cont_value) : Prop :=
  match c with
  | Outer _ => True
  | Closure _ vars conts _ =>
    env_values_all P vars
    ∧ fold_right
        (fun binding rest => cont_values_all P (snd binding) ∧ rest) True
        conts
  | Extra_args c extra => Forall P extra ∧ cont_values_all P c
  | Over_application remaining _ _ return_to exn_to =>
    Forall P remaining
    ∧ cont_values_all P return_to
    ∧ cont_values_all P exn_to
  | Return_at _ return_to => cont_values_all P return_to
  end.

Definition conts_values_all (P : value -> Prop) (conts : cont_env) : Prop :=
  fold_right (fun binding rest => cont_values_all P (snd binding) ∧ rest)
    True conts.

(* A state holds values in its variables, in the environments that its
   continuations keep, in its static environment and in the cells of its
   heap. [P] is asked of the values of the first two and of the values
   of every entry of the heap (FlambdaHeapSpec.heap_values_all), and [Q]
   of what each symbol is bound to; what is to hold of the values inside
   a statically allocated value is for [Q] to say. Both may depend on
   the static environment of the state. The arguments of an exit are
   not in a state: the statement covers them. *)
Definition state_values_all (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state)
    : Prop :=
  env_values_all (P (state_statics s)) (state_vars s)
  ∧ conts_values_all (P (state_statics s)) (state_conts s)
  ∧ Forall (fun binding => Q (state_statics s) (snd binding))
      (static_values (state_statics s))
  ∧ heap_values_all (P (state_statics s)) (state_heap s).

(* The same without the cells of the heap: the variables, the
   environments that the continuations keep and the static environment.
   It is what [state_values_all] asked before the cells were a place
   where a state holds values. *)
Definition state_values_all_but_cells (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state)
    : Prop :=
  env_values_all (P (state_statics s)) (state_vars s)
  ∧ conts_values_all (P (state_statics s)) (state_conts s)
  ∧ Forall (fun binding => Q (state_statics s) (snd binding))
      (static_values (state_statics s)).

(* Of a state whose heap is empty the two say the same: the empty heap
   holds no value. The state that a unit starts in, run on its own or
   from its imports, is such a state. *)
Definition state_values_all_empty_heap_statement : Prop :=
  ∀ (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state),
    state_heap s = empty_heap ->
    (state_values_all P Q s <-> state_values_all_but_cells P Q s).

(* A step keeps it, and the arguments of an exit satisfy [P], given of
   the state at hand:
   - at a [Let], [P] of the value of the defining expression and of the
     values of the heap after ([exec_named_preserves_statement] gives
     both for a primitive);
   - at a [Let_set_of_closures] whose value slots evaluate, [P] of the
     closures that it binds;
   - at a [Let_static] whose bindings evaluate, that [P] is kept by the
     static environment that results, and [Q] of everything bound in it;
   - at an [Apply] and at an [Apply_cont], [P] of the values of the
     simples that the step reads and passes on: the callee, where the
     call names one, the arguments, and the extra arguments of the
     exception continuation of a call, which the continuation given to
     the callee keeps. The value of a variable satisfies [P] already;
     this is for the constants and the symbols among them, of which [P]
     need not hold in general (a symbol that is not bound).
   What a call or the application of a continuation binds are those
   values, so nothing more is asked for them. A call may also make a
   partial application out of its callee and its arguments, or call one
   that an argument or a continuation holds: so [P] of a partial
   application is to be [P] of the value it calls and of its
   arguments. And a call of tupled code binds the fields of the tuple
   that it is given, by an argument or by a continuation: so [P] is to
   hold of the fields of a tuple of which it holds, under the static
   environment of the state. *)
Definition step_values_all_statement : Prop :=
  ∀ (P : static_env -> value -> Prop)
    (Q : static_env -> statically_allocated_value -> Prop) (s : state),
    (∀ (statics : static_env) (callee : value) (args : list value)
       (args_arity : arity),
      P statics (Value_partial_application callee args args_arity)
      <-> P statics callee ∧ Forall (P statics) args) ->
    state_values_all P Q s ->
    (∀ (size : nat) (tuple : value) (fields : list value),
      P (state_statics s) tuple ->
      tuple_fields (state_statics s) size tuple = Some fields ->
      Forall (P (state_statics s)) fields) ->
    (∀ (x : variable) (kind : flambda_kind) (defining_expr : named)
       (body : expr) (v : value) (hp' : heap) (rd' : read_record),
      state_expr s = Let x kind defining_expr body ->
      exec_named (state_statics s) (state_heap s) (state_reads s) (state_vars s)
        defining_expr
      = Some (v, hp', rd') ->
      P (state_statics s) v ∧ heap_values_all (P (state_statics s)) hp') ->
    (∀ (bound_vars : list variable)
       (function_decls : list (function_slot * code_id))
       (value_slots : list (value_slot * simple)) (body : expr)
       (vs : list (value_slot * value)),
      state_expr s
      = Let_set_of_closures bound_vars function_decls value_slots body ->
      eval_value_slots (state_vars s) value_slots = Some vs ->
      Forall (P (state_statics s)) (set_closure_values function_decls vs)) ->
    (∀ (bindings : list static_binding) (body : expr)
       (statics' : static_env),
      state_expr s = Let_static bindings body ->
      eval_static_bindings (state_vars s) bindings (state_statics s)
      = Some statics' ->
      (∀ v : value, P (state_statics s) v -> P statics' v)
      ∧ Forall (fun binding => Q statics' (snd binding))
          (static_values statics')) ->
    (∀ (ap : apply_expr) (vs extra : list value),
      state_expr s = Apply ap ->
      eval_simples (state_vars s) (ap_args ap) = Some vs ->
      eval_simples (state_vars s) (exn_extra_simples ap) = Some extra ->
      (∀ callee : value,
        eval_callee (state_vars s) ap = Some callee ->
        P (state_statics s) callee)
      ∧ Forall (P (state_statics s)) vs
      ∧ Forall (P (state_statics s)) extra) ->
    (∀ (ac : apply_cont) (vs : list value),
      state_expr s = Apply_cont ac ->
      eval_simples (state_vars s) (ac_args ac) = Some vs ->
      Forall (P (state_statics s)) vs) ->
    match step s with
    | Step s' => state_values_all P Q s'
    | Exit _ vs _ _ => Forall (P (state_statics s)) vs
    | Undefined => True
    end.

(* ======================================================================== *)
(* Behaviours                                                               *)
(* ======================================================================== *)

Inductive behaviour : Type :=
  | Exits (k : continuation) (vs : list value) (hp : heap)
  | Goes_wrong
  | Diverges.

Definition behaves (s : state) (b : behaviour) : Prop :=
  match b with
  | Exits k vs hp =>
    ∃ (fuel : nat) (rd : read_record), run fuel s = Exit k vs hp rd
  | Goes_wrong => ∃ fuel : nat, run fuel s = Undefined
  | Diverges => ∀ fuel : nat, ∃ s' : state, run fuel s = Step s'
  end.

(* A state has at most one behaviour. (That it has one is not provable
   without the excluded middle.) *)
Definition behaviour_unique_statement : Prop :=
  ∀ (s : state) (b b' : behaviour), behaves s b -> behaves s b' -> b = b'.

Definition equivalent (s s' : state) : Prop :=
  ∀ b : behaviour, behaves s b <-> behaves s' b.

(* The target behaves as the source does, unless the source goes wrong: an
   exit of the source is one of the target, and the way the target ends, if
   it does, is the way the source ends, unless the source goes wrong. With
   the excluded middle this is to say that every behaviour of the target is
   one of the source unless the source goes wrong; it is stated of the
   behaviours that end so that it can be proved without. *)
(* [refines] IS THE STRICT RELATION. An exit is compared with its heap,
   and the two heaps are to be equal: the same locations, bound to the
   same cells, entry for entry. Different heaps are refused even when
   the difference is only garbage that is unreachable from the exit,
   or a consistent correspondence of locations: so a term after that
   does not allocate a block which the term before allocates and
   which is unreachable from the exit, and one that allocates two
   blocks in the other order, each then having the location of the
   other. (A change of order that leaves the same heap is not
   refused: a block allocated after a load in place of before it.)
   SO UNREACHABLE GARBAGE IS OBSERVED HERE, AND SO IS THE LOCATION
   THAT A CELL IS AT.

   Decision D40 (the human, 27 November 2026) is that a refinement
   does not observe unreachable garbage and is up to a renaming of
   locations. The relation that observes neither is
   FlambdaUpToLocationsSpec.refines_up_to_locations. It stands beside
   this one, which stays as it is, and this one implies it
   (FlambdaUpToLocationsSpec.refines_up_to_locations_of_refines_statement):
   what is proved of [refines] is proved of that relation, and each
   statement says which of the two it concludes. That relation follows
   no symbol, so it is not for a whole unit run on its own (the head
   of FlambdaUpToLocationsSpec.v says why): the statements of a whole
   unit (FlambdaUnusedStaticsSpec.program_refines,
   FlambdaImportsSpec.unit_refines and the verdicts of the validation)
   conclude [refines], and what they are to conclude where a pass
   deletes garbage is not decided.

   The prototype has a relation for its own machine
   (FlambdaHeapMachineSpec.outcome_related), which relates outcomes
   that carry their static environments, as an exit here does not. *)
(* CR mshinwell: An exit does not carry the static environment of the
   state that exits, and a symbol is a value whether it is bound or
   not. So a target may exit with a symbol that it never binds, and
   refine a source that binds it:
   FlambdaExitBoundSpec.refined_exit_unbound_statement has such a
   pair. Of a unit run from its imports and the empty heap, what says
   that the symbols at its exit are bound is three tests of the unit
   (FlambdaExitBoundSpec.unit_refines_exits_bound_statement joins them
   to a refinement of two such units), and they do not say what a
   symbol is bound to. The comparison that is intended is of exits
   that carry their static environments, with a symbol followed to
   what it is bound to. The relation of decision D40
   (FlambdaUpToLocationsSpec.refines_up_to_locations) is not that
   comparison: it follows no symbol and reads no static environment.
   Decision D57. *)
Definition refines (source target : state) : Prop :=
  (∀ (k : continuation) (vs : list value) (hp : heap),
    behaves source (Exits k vs hp) -> behaves target (Exits k vs hp))
  ∧ (∀ b : behaviour,
      b <> Diverges ->
      behaves target b -> behaves source b ∨ behaves source Goes_wrong).

(* What [refines] comes to: a source that does not go wrong and its target
   are equivalent, divergence included; and two states that refine each
   other are equivalent. *)
Definition refines_defined_statement : Prop :=
  ∀ source target : state,
    refines source target ->
    ~ behaves source Goes_wrong ->
    equivalent source target.

Definition refines_antisymmetric_statement : Prop :=
  ∀ s s' : state, refines s s' -> refines s' s -> equivalent s s'.

(* The same for expressions: under all environments. *)
Definition expr_equivalent (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    equivalent (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

Definition expr_refines (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* A step does not change the behaviour. *)
Definition step_equivalent_statement : Prop :=
  ∀ s s' : state, step s = Step s' -> equivalent s s'.
