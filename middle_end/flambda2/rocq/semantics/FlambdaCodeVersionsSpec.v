(******************************************************************************
 *                                  OxCaml                                    *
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

(* Links between versions of code, and the machine that uses them in calls.

   Code may state the code id of which it is a newer version, in the field
   FlambdaCodeMetadata.cm_newer_version_of (the compiler's
   [Code_metadata.newer_version_of]). [code_age_of] collects these links
   for the code that a static environment binds, and [unit_age] for the
   code that a term binds. [code_age_of] is to be checked against how the
   compiler builds the relation of its typing environment
   (middle_end/flambda2/simplify/env/downwards_env.ml, [define_code];
   middle_end/flambda2/types/env/typing_env.ml, [add_to_code_age_relation]).
   The relation and its order are in FlambdaCodeAgeRelation.v and
   FlambdaCodeAgeRelationSpec.v (types/env/).

   [step_versions] is another machine beside [step]: [step_aged]
   (FlambdaCodeAgeCallsSpec.v) given [code_age_of]. Where no code of the
   static environment states an older version, it is [step]
   ([step_versions_no_links_statement]). [step] does not consult these
   links.

   The statements say, among other things, that the order grows with the
   static environment, that when a term runs on its own every link in a
   state that it reaches is a link of the term, and that more links never
   make a defined step undefined. README.md of this folder says what the
   compiler does, and README.md of middle_end/flambda2/rocq/ explains the
   term machine. *)

From Stdlib Require Import PArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaCodeAgeCallsSpec.
From OxCamlFlambda2Types Require Import FlambdaCodeAgeRelation
  FlambdaCodeAgeRelationSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relation that code states                                            *)
(* ======================================================================== *)

(* The older version that the code bound to [id] states: none where
   [id] is not bound, and none where its code states none. *)
Definition older_version_stated (bound : list (code_id * code))
    (id : code_id) : option code_id :=
  match lookup id bound with
  | Some c => code_newer_version_of c
  | None => None
  end.

(* The code age relation of a static environment: for each code id that
   it binds, the link that its code states, if any. Where [id] is bound
   twice, the binding that [lookup] finds gives the link. *)
(* CR mshinwell: deleted code has no link here: [Bind_deleted_code]
   keeps no metadata. So where code that stands between two versions
   in the compiler's relation is deleted, the two are not related
   here, and a direct call that names the older, of a closure of the
   newer, is undefined on [step_versions], where the compiler would
   have kept the chain. Can deleted code stand in the middle of a
   chain of which both ends are used? If it can, deleted code must
   keep its older version, or a unit must carry its relation beside
   its term. *)
Definition code_age_of (statics : static_env) : Code_age_relation.t :=
  tabulate (older_version_stated (static_code statics))
    (domain (static_code statics)).

(* The links that the code bound in a term states, in the order of the
   term and at any depth, including in handlers and in the bodies of
   code. *)
Fixpoint links_of_expr (e : expr) : list (code_id * code_id) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => links_of_expr body
  | Let_static bindings body =>
    flat_map links_of_binding bindings ++ links_of_expr body
  | Let_cont_non_recursive _ h body =>
    links_of_handler h ++ links_of_expr body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => links_of_handler h) handlers
    ++ links_of_expr body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with links_of_handler (h : continuation_handler)
    : list (code_id * code_id) :=
  match h with
  | Handler _ _ handler => links_of_expr handler
  end
with links_of_binding (binding : static_binding)
    : list (code_id * code_id) :=
  match binding with
  | Bind_code id c =>
    match code_newer_version_of c with
    | Some older => (id, older) :: links_of_code c
    | None => links_of_code c
    end
  | Bind_deleted_code _ | Bind_symbol _ _ => []
  end
with links_of_code (c : code) : list (code_id * code_id) :=
  match c with
  | Code _ _ _ _ _ body => links_of_expr body
  end.

(* A unit's code age relation lists the links its code states. If two links
   start at the same id, lookup gives the first. A well-formed unit binds
   no code id twice (FlambdaWellFormedSpec.well_formed_unit). *)
Definition unit_age (e : expr) : Code_age_relation.t := links_of_expr e.

(* ======================================================================== *)
(* Versions that agree                                                      *)
(* ======================================================================== *)

(* Whether, at each link that code of [bound] states to code that [bound]
   binds, the two take their arguments alike: the same arities of
   parameters and of results, and both tupled or neither, as
   FlambdaCodeAgeCallsSpec.code_refines_for asks. *)
(* CR mshinwell: this is a definition and no condition: nothing asks
   it of a unit. Is it true of every unit that the compiler builds
   that a newer version has the arity of the parameters, the arity of
   the results and [is_tupled] of the code of which it is a version?
   If it is, it can be a condition of
   FlambdaWellFormedSpec.well_formed_unit; if a pass may change them,
   it stays a hypothesis of the statements that need it. The modes of
   the parameters and [first_complex_local_param], which a newer
   version must share too for a direct call to be the same call, are
   not compared: the metadata of the model has not got them. *)
Definition versions_agree_b (bound : list (code_id * code)) : bool :=
  forallb
    (fun '(_, c) =>
       match code_newer_version_of c with
       | Some older =>
         match lookup older bound with
         | Some c' =>
           arity_eqb (code_params_arity c) (code_params_arity c')
           && arity_eqb (code_result_arity c) (code_result_arity c')
           && Bool.eqb (code_is_tupled c) (code_is_tupled c')
         | None => true
         end
       | None => true
       end)
    bound.

(* ======================================================================== *)
(* The machine given the versions that code states                          *)
(* ======================================================================== *)

(* [step_aged] given [code_age_of]: at a direct call with a callee, the
   code id of the closure must be the one named or a newer version of it.
   Statements of FlambdaCodeAgeCallsSpec.v about every [age_of] hold of
   [code_age_of]. *)
Definition step_versions : state -> step_result := step_aged code_age_of.

Definition refines_versions : state -> state -> Prop :=
  refines_aged code_age_of.

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* What the relation of a static environment gives for a code id: the
   older version that the code bound to it states. *)
Definition code_age_of_lookup_statement : Prop :=
  ∀ (statics : static_env) (id : code_id),
    Code_age_relation.get_older_version_of (code_age_of statics) id
    = older_version_stated (static_code statics) id.

(* Where no code of the static environment states an older version, the
   relation is empty and [step_versions] is [step]. The conversion of the
   test tool gives no code an older version (tests/tools/flsemantics.ml). *)
Definition code_age_of_no_links_statement : Prop :=
  ∀ statics : static_env,
    (∀ (id : code_id) (c : code),
      lookup id (static_code statics) = Some c ->
      code_newer_version_of c = None) ->
    code_age_of statics = Code_age_relation.empty.

Definition step_versions_no_links_statement : Prop :=
  ∀ s : state,
    (∀ (id : code_id) (c : code),
      lookup id (static_code (state_statics s)) = Some c ->
      code_newer_version_of c = None) ->
    step_versions s = step s.

(* If the second static environment extends the first
   (FlambdaWellFormedSpec.statics_extend), every pair of code ids that
   [same_or_newer] relates in the first is related in the second. *)
Definition code_age_of_statics_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (id id' : code_id),
    statics_extend statics statics' ->
    same_or_newer (code_age_of statics) id id' ->
    same_or_newer (code_age_of statics') id id'.

(* When [step] runs a term on its own, every link in the relation of the
   static environment of a state that it reaches is a link of the term. *)
Definition code_age_of_run_statement : Prop :=
  ∀ (e : expr) (n : nat) (s : state) (id older : code_id),
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    Code_age_relation.get_older_version_of (code_age_of (state_statics s)) id
    = Some older ->
    (id, older) ∈ unit_age e.

(* More links never make a defined step undefined: if the second relation
   relates every pair that the first does, at the static environment of
   the state, a defined step is the same with both.
   [run_aged_more_links_statement] says so of a run of at most [n] steps
   whose result is not [Undefined], the inclusion holding at every static
   environment. *)
Definition step_aged_more_links_statement : Prop :=
  ∀ (age_of age_of' : static_env -> Code_age_relation.t) (s : state),
    (∀ id id' : code_id,
      same_or_newer (age_of (state_statics s)) id id' ->
      same_or_newer (age_of' (state_statics s)) id id') ->
    step_aged age_of s <> Undefined ->
    step_aged age_of' s = step_aged age_of s.

Definition run_aged_more_links_statement : Prop :=
  ∀ (age_of age_of' : static_env -> Code_age_relation.t) (n : nat)
    (s : state),
    (∀ (statics : static_env) (id id' : code_id),
      same_or_newer (age_of statics) id id' ->
      same_or_newer (age_of' statics) id id') ->
    run_aged age_of n s <> Undefined ->
    run_aged age_of' n s = run_aged age_of n s.

(* What [versions_agree_b] decides. *)
Definition versions_agree_b_decides_statement : Prop :=
  ∀ bound : list (code_id * code),
    versions_agree_b bound = true
    <-> ∀ (id older : code_id) (c c' : code),
          (id, c) ∈ bound ->
          code_newer_version_of c = Some older ->
          lookup older bound = Some c' ->
          code_params_arity c = code_params_arity c'
          ∧ code_result_arity c = code_result_arity c'
          ∧ code_is_tupled c = code_is_tupled c'.
