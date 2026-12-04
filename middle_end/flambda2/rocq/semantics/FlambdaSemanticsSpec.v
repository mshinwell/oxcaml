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

(* How a term of Flambda 2 runs, and what it means for two terms to
   behave alike: the semantics. The machine is built of the files that
   this one requires and exports, read in this order: FlambdaValueSpec.v
   (values, the static environment), FlambdaPrimitiveSpec.v (what a
   primitive computes), FlambdaHeapSpec.v (the heap and what its
   primitives do), FlambdaSubkindSpec.v, FlambdaStateSpec.v (the state
   of the machine and the result of a step), FlambdaEvalSpec.v ([Let],
   [Let_set_of_closures], [Let_static]), FlambdaCallSpec.v ([Apply]) and
   FlambdaControlFlowSpec.v ([Let_cont], [Apply_cont], [Switch]). This
   file holds, in this order:
   - [eval_callee], [call_function], [call_no_callee]: the call that an
     [Apply] makes, of the shape that FlambdaCallSpec.v gives it;
   - [step]: one step, with one arm for each form of [expr]. A state
     steps to a state ([Step]), to a way out of the unit ([Exit]), or
     has no step ([Undefined]);
   - [run]: at most a given number of steps;
   - [behaviour] and [behaves]: a run exits with a continuation, its
     values and the heap ([Exits]), goes wrong or diverges;
   - [equivalent] and [refines], and the same of two expressions under
     every environment ([expr_equivalent], [expr_refines]). [refines] is
     the statement of correctness of a transformation, which may do
     anything to a term whose execution is undefined; [equivalent] is
     the stronger, symmetric one.
   The laws of the machine, with the definitions that they are stated
   with, are in FlambdaSemanticsLawsSpec.v.

   The machine in short. A state is an expression with an environment
   giving values to variables, one giving closures to continuations,
   the static environment, a heap and a read record. [step] is a
   function, so a run is deterministic. A continuation closure keeps the
   environments of its definition: no substitution, and a binder
   shadows. There is no stack: a call runs the body of the code with its
   return and exception continuations standing for the caller's. An
   exception handler is a continuation and a raise is an [Apply_cont] of
   it; a trap action is not executed.

   README.md of this folder, section "The machine", has the whole
   account: static bindings, ways out, the heap, calls, exceptions, sets
   of closures, where execution is undefined, and kinds. Next: what a
   well-formed unit is, wellformed/FlambdaWellFormedSpec.v. *)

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

   Decision D40 (ruled 27 November 2026) is that a refinement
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
