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

(* The versions of code that the terms state, as a code age relation.

   This file is to be reviewed: [code_age_of] and [unit_age], which
   read a code age relation off a static environment and off a term,
   against how the compiler makes the relation of its typing
   environment (below); [versions_agree_b]; and the statements. The
   field that these read is FlambdaModel.cm_newer_version_of. The
   relation, its order and the compiler's functions on it are
   FlambdaCodeAgeRelation.v and FlambdaCodeAgeRelationSpec.v. The
   machine that is given a relation is
   FlambdaCodeAgeCallsSpec.step_aged, and its head says what that
   machine is and is not.

   NOTHING OF THE TREE CHANGES ITS MEANING HERE. The machine of the
   tree is FlambdaSemanticsSpec.step, which does not read the field:
   on it a direct call that has a callee is undefined unless that
   callee is a closure of the very code that the call names
   (discrepancy C0-1), a direct call with no callee is undefined or
   runs the very code that it names
   (FlambdaSemanticsSpec.shape_of_no_callee_call), and a call of
   known arity reads its list of code ids as it stands (decision D59).
   [step_versions] is the second machine of FlambdaCodeAgeCallsSpec.v
   with the relation that the code states, and no statement outside
   this file and that one is of it.

   What the compiler does. Code states the code of which it is a newer
   version ([Code_metadata.newer_version_of]). Where Simplify defines
   code, it adds the link that the code states to the code age
   relation of its typing environment
   (simplify/env/downwards_env.ml, [define_code];
   types/env/typing_env.ml, [add_to_code_age_relation], which calls
   [Code_age_relation.add] where the code states an older version and
   leaves the relation as it is where it states none). So the
   relation of the environment has, for each code that has been
   defined, the link that it states. [code_age_of] is that relation
   for the code that a static environment binds.

   What is not here:
   - Deleted code. The model's [Bind_deleted_code] keeps no metadata,
     and the machine binds nothing for it, so [code_age_of] has no
     link from deleted code. A link TO deleted code is there: it is
     stated by the newer code, which is bound.
   - The code of other units. The static environment of the model is
     that of one unit; the compiler asks a resolver for the relation
     of another unit (FlambdaCodeAgeRelation.v).
   - That the relation is well-formed
     (FlambdaCodeAgeRelationSpec.well_formed). Nothing asks it of a
     term: code may state itself as its older version. *)

From Stdlib Require Import PArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* The code age relation of a static environment: for each code id
   that it binds, the link that its code states, if it states one. A
   code id that is bound twice has the link of the binding that counts
   ([code_age_of_lookup_statement]). *)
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

(* The links that the code that a term binds states, at any depth and
   in the order of the term: in handlers, and in the body of code. *)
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

(* The code age relation of a unit, as data: the links that its code
   states. Where a code id is bound twice in the term, by two pieces of
   code that state different older versions, both links are in the
   list, and the first is the one that the relation gives. A
   well-formed unit binds a code id once
   (FlambdaWellFormedSpec.well_formed_unit). *)
Definition unit_age (e : expr) : Code_age_relation.t := links_of_expr e.

(* ======================================================================== *)
(* Versions that agree                                                      *)
(* ======================================================================== *)

(* Whether, at each link that code of the list [bound] states and of
   which the older end is bound in the list, the two pieces of code
   take their
   arguments in the same way: the same arity of the parameters, the
   same arity of the results, and both tupled or neither. These are
   the three equalities of FlambdaCodeAgeCallsSpec.code_refines_for,
   which make a direct call have one shape whichever of the two it
   names. *)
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
(* The machine that reads the versions that code states                     *)
(* ======================================================================== *)

(* FlambdaCodeAgeCallsSpec.step_aged with the relation that the code of
   the static environment states: a direct call that names a code id,
   of a closure of that code or of code that states it as an older
   version, in one link or more, runs the code named with that
   closure. A statement of FlambdaCodeAgeCallsSpec.v that is of every
   relation [age_of] gives one of this relation, with the same
   premises: put [code_age_of] for [age_of]. The others give none by
   themselves: they are of one relation (the examples, and the
   statement of the empty relation), of no relation, or deny a claim
   of every relation ([~ (∀ age_of, ...)]). *)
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
   relation is the empty one, and the machine is that of the tree. The
   conversion of the test tool gives such code: it states no older
   version (tests/tools/flsemantics.ml). *)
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

(* The order only grows where the static environment does: what is
   bound stays bound (FlambdaWellFormedSpec.statics_extend), with the
   link that it states. So along a run a code id that is a newer
   version of another stays one
   (FlambdaWellFormedSpec.run_extends_statics_statement). *)
Definition code_age_of_statics_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (id id' : code_id),
    statics_extend statics statics' ->
    same_or_newer (code_age_of statics) id id' ->
    same_or_newer (code_age_of statics') id id'.

(* The links of the static environment of every state that the run of
   a term comes to are links that the term states. The run is that of
   a unit: it starts with nothing bound, as the runs of
   FlambdaWellFormedSpec.v do. The machine is [step]; it binds code as
   every machine of the tree does. *)
Definition code_age_of_run_statement : Prop :=
  ∀ (e : expr) (n : nat) (s : state) (id older : code_id),
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    Code_age_relation.get_older_version_of (code_age_of (state_statics s)) id
    = Some older ->
    (id, older) ∈ unit_age e.

(* More links never make a defined step undefined. Where the order of
   one relation is within that of another, at the static environment
   of a state, a step that the machine has with the first is the step
   that it has with the second; so is a run that does not go wrong,
   where it is so at every static environment. *)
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
