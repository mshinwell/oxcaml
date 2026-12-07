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


(* The environment of a handler that knows the closures passed to a parameter.
   This file is to be reviewed: every definition and every statement.

   Where a continuation is applied at several places, Simplify rewrites
   its handler under the join of the environments of the applications
   (simplify/join_points.ml, under -flambda2-join-points).
   [closures_union_env] makes such an environment from that of the
   [Let_cont]: a parameter of kind value has the union of the closures of
   the applications ([closures_union_all]) when there is at least one
   application, each passes a value that its own environment knows to be
   a closure that is not null ([closures_known]), any two cases at one
   function slot are the same ([closures_agree]), and every variable of
   the type may occur in terms under the environment of the [Let_cont].
   Any other parameter is defined at its kind only, as [handler_env]
   defines it. This is the model's own: the definitions are to be checked
   against what the statements say of them, and nothing is claimed of the
   compiler's join. No pass and no part of the validation uses
   [closures_union_env].

   The statements say that [closures_known] is right, that the union is
   exact, and that the environment holds where an application enters the
   handler. The handler may then be replaced by one that refines it under
   the environment, for the applications that [leaf_uses] or [gather_uses]
   answers, and the environment commutes with renaming. Six examples give
   the answers of the prover of code ids for the parameter. The README.md
   of middle_end/flambda2/rocq/ explains refinement and renaming. Nothing
   is assumed beyond the premises of each statement. The proofs are in
   FlambdaSimplifyClosuresUnionProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaSemanticsSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeEqualSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaTypeRenameSpec FlambdaEnvRenameSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaProvers
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyApplySpec
  FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec
  FlambdaSimplifyPassRenamingSpec FlambdaSimplifyPruningSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* A type that is known to be of closures                                   *)
(* ======================================================================== *)

(* The closures of a head of kind value that is a head of closures and is
   not null; [None] of any other head. *)
Definition closures_of_head (head : head_of_kind_value)
    : option row_like_for_closures :=
  match head with
  | Head_of_kind_value (Ok (Closures closures _)) Not_null => Some closures
  | Head_of_kind_value
      (Ok
         (Variant _ _ _ _ _ _ | Mutable_block _ | Boxed_number _ _ _
         | String _)
      | Unknown | Bottom)
      Not_null
  | Head_of_kind_value _ (Maybe_null _) =>
    None
  end.

(* The closures that a type stands for under an environment: the type
   expanded (FlambdaExpandHead.expand_head) has a head of closures that are
   not null. [None] otherwise. *)
Definition closures_known (tenv : Typing_env.t) (ty : flambda_type)
    : option row_like_for_closures :=
  match expand_head tenv ty with
  | Some expanded =>
    match Expanded_type.descr expanded with
    | Ok (Expanded_type.Head_value head) => closures_of_head head
    | Ok
        (Expanded_type.Head_naked_immediate _
        | Expanded_type.Head_naked_number _ _ | Expanded_type.Head_rec_info _
        | Expanded_type.Head_region _)
    | Unknown | Bottom =>
      None
    end
  | None => None
  end.

(* The type of the closures given, which are not null. Its allocation
   mode, [Heap_or_local], leaves the mode open. *)
Definition closures_type (closures : row_like_for_closures) : flambda_type :=
  create_closures Alloc_mode.Heap_or_local closures.

(* Where [closures_known] answers closures for a type, a value of the type,
   under a valuation that strictly satisfies the environment, has the type
   of those closures. *)
Definition closures_known_sound_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (ty : flambda_type) (closures : row_like_for_closures) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    type_satisfied statics valuation v ty ->
    closures_known tenv ty = Some closures ->
    type_satisfied statics valuation v (closures_type closures).

(* ======================================================================== *)
(* The union                                                                *)
(* ======================================================================== *)

(* The cases, by function slot. *)
Definition cases_of (closures : row_like_for_closures)
    : finite_map row_like_closures_case :=
  match closures with
  | Row_like_for_closures known_closures => known_closures
  end.

(* The type of the closures of one case. *)
Definition one_case_type (slot : function_slot)
    (case : row_like_closures_case) : flambda_type :=
  closures_type (Row_like_for_closures [(slot, case)]).

(* Where both have a case for a function slot, the types of the closures of
   each case alone are equal by FlambdaTypeEqualSpec.type_eqb, which
   compares the index, the entry and the extension of the case. *)
Definition closures_agree (closures closures' : row_like_for_closures)
    : bool :=
  forallb
    (fun slot =>
       match lookup slot (cases_of closures), lookup slot (cases_of closures')
       with
       | Some case, Some case' =>
         type_eqb (one_case_type slot case) (one_case_type slot case')
       | Some _, None | None, _ => true
       end)
    (domain (cases_of closures)).

(* The cases of both, where they agree. A slot that both have keeps the
   case of the first. *)
Definition closures_union (closures closures' : row_like_for_closures)
    : option row_like_for_closures :=
  if closures_agree closures closures'
  then
    Some
      (Row_like_for_closures
         (union_with (fun case _ => case) (cases_of closures)
            (cases_of closures')))
  else None.

(* [closures_union] of [first] and each element of [rest] in turn; [None]
   where two do not agree. *)
Fixpoint closures_union_all (first : row_like_for_closures)
    (rest : list row_like_for_closures) : option row_like_for_closures :=
  match rest with
  | [] => Some first
  | closures :: rest =>
    match closures_union first closures with
    | Some union => closures_union_all union rest
    | None => None
    end
  end.

(* A value has the type of the union exactly when it has the type of
   one of the two. *)
Definition closures_union_satisfied_statement : Prop :=
  ∀ (statics : static_env) (vars : env)
    (closures closures' union : row_like_for_closures) (v : value),
    closures_union closures closures' = Some union ->
    (type_satisfied statics vars v (closures_type union)
     <-> type_satisfied statics vars v (closures_type closures)
         ∨ type_satisfied statics vars v (closures_type closures')).

(* ======================================================================== *)
(* The types of the parameters                                              *)
(* ======================================================================== *)

(* The closures that an application passes at a position: the type that
   the environment of the application gives the argument there
   ([simplify_simple]) is known to be of closures ([closures_known]). *)
Definition argument_closures (index : nat) (use : Typing_env.t * list simple)
    : option row_like_for_closures :=
  match nth_error (snd use) index with
  | Some arg =>
    match simplify_simple (fst use) arg with
    | Some (ty, _) => closures_known (fst use) ty
    | None => None
    end
  | None => None
  end.

(* The type of the closures that the applications pass at a position.
   [None] where there is no application, where one of them passes
   something that is not known to be a closure, or where two of them
   do not agree. *)
Definition union_of_arguments (uses : list (Typing_env.t * list simple))
    (index : nat) : option flambda_type :=
  match map_opt (argument_closures index) uses with
  | Some (first :: rest) =>
    match closures_union_all first rest with
    | Some union => Some (closures_type union)
    | None => None
    end
  | Some [] | None => None
  end.

(* The type that the parameter at a position is given, if it is given
   one: the parameter is of kind value, and every variable of the type
   may occur in terms under [scope], the environment of the
   [Let_cont]. *)
Definition parameter_union (scope : Typing_env.t)
    (uses : list (Typing_env.t * list simple)) (index : nat)
    (kind : flambda_kind) : option flambda_type :=
  match kind with
  | Value =>
    match union_of_arguments uses index with
    | Some ty => if type_in_scope_b scope ty then Some ty else None
    | None => None
    end
  | Naked_number _ | Rec_info | Region => None
  end.

(* The same for the parameters from position [index] on, of the kinds
   [kinds]. *)
Fixpoint parameter_unions (scope : Typing_env.t)
    (uses : list (Typing_env.t * list simple)) (index : nat)
    (kinds : list flambda_kind) : list (option flambda_type) :=
  match kinds with
  | [] => []
  | kind :: kinds =>
    parameter_union scope uses index kind
    :: parameter_unions scope uses (S index) kinds
  end.

(* ======================================================================== *)
(* The environment                                                          *)
(* ======================================================================== *)

(* Variables are defined in order at their kinds, with the normal name
   mode, after the tests of FlambdaSimplifyCodeEnvSpec.define_variables_checked;
   a variable that comes with a type is given it. *)
Fixpoint define_typed_checked (tenv : Typing_env.t)
    (definitions : list (variable * flambda_kind * option flambda_type))
    : option Typing_env.t :=
  match definitions with
  | [] => Some tenv
  | (x, kind, ty) :: definitions =>
    if
      typing_env_well_formed tenv
      && negb (Typing_env.mem None tenv (Name_var x))
    then
      let defined :=
        Typing_env.add_variable_definition tenv x kind Name_mode.normal
      in
      define_typed_checked
        (match ty with
         | Some ty => Typing_env.replace_equation defined (Name_var x) ty
         | None => defined
         end)
        definitions
    else None
  end.

(* The environment of the handler: under [tenv], each parameter is defined
   at its kind, with the type that [parameter_unions] gives it, if any.
   [uses] are the applications of the continuation, each with its
   environment. *)
(* CR-someday mshinwell: [closures_union_env] has no statement that it keeps
   [known_to_fit], as [handler_env_known_to_fit_statement]
   (FlambdaSimplifyPruningSpec.v) has for [handler_env]. *)
Definition closures_union_env (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (uses : list (Typing_env.t * list simple))
    : option Typing_env.t :=
  let kinds := hm_params_kinds metadata in
  if Nat.eqb (length kinds) (length params)
  then
    define_typed_checked tenv
      (combine (combine params kinds) (parameter_unions tenv uses 0 kinds))
  else None.

(* With no application it is the environment of [handler_env]. *)
Definition closures_union_env_no_use_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata),
    closures_union_env tenv params metadata []
    = handler_env tenv params metadata.

(* ======================================================================== *)
(* The environment holds where an application enters the handler            *)
(* ======================================================================== *)

(* At an application in [uses], suppose that a valuation strictly
   satisfies its environment and [tenv], and that the arguments evaluate
   to values of the kinds of the handler. Binding the parameters to those
   values gives a valuation that strictly satisfies the environment made.
   The theorem assumes that every variable that may occur in terms under
   [tenv] may occur in terms at the application. *)
Definition closures_union_env_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (uses : list (Typing_env.t * list simple))
    (target : Typing_env.t) (use : Typing_env.t * list simple)
    (statics : static_env) (vars : env) (vs : list value)
    (handler_vars : env),
    closures_union_env tenv params metadata uses = Some target ->
    use ∈ uses ->
    (∀ y : variable,
      in_scope_in_terms tenv y -> in_scope_in_terms (fst use) y) ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (fst use) statics vars ->
    eval_simples vars (snd use) = Some vs ->
    map kind_of_value vs = hm_params_kinds metadata ->
    bind_params params vs vars = Some handler_vars ->
    env_satisfies_strictly target statics handler_vars.

(* ======================================================================== *)
(* The handler rewritten                                                    *)
(* ======================================================================== *)

(* Where the body of the [Let_cont] is an [Apply_cont] or a [Switch], the
   handler may be replaced by one that refines it under the environment
   made of the applications that [leaf_uses] answers. *)
Definition let_cont_handler_closures_union_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (uses : list (Typing_env.t * list simple)) (target : Typing_env.t),
    leaf_uses tenv k body = Some uses ->
    closures_union_env tenv params metadata uses = Some target ->
    expr_refines_under target handler handler' ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* Each application that [gather_uses] gathers under binders admits the
   environment made ([application_admits]): entered from a state that
   strictly satisfies the environment of the application, the handler
   starts in a state that strictly satisfies it. [known_to_fit] asks that
   the invariant of the environment of the [Let_cont] holds and that its
   aliases are kinded. *)
Definition gathered_closures_union_admitted_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr)
    (uses : list (Typing_env.t * list simple)) (xs : list variable)
    (ks : list continuation) (target : Typing_env.t)
    (use : Typing_env.t * list simple),
    (* CR-someday mshinwell: [known_to_fit] and [gather_uses_keeps_fit]: these
       two premises, which [gathered_closures_union_refines_statement] has
       too, leave out environments of the [Let_cont] that are not known to
       fit, and bodies that fail the test at a [Let] or at an arm of a
       [Switch]. With them,
       FlambdaSimplifyPruningSpec.gather_uses_weaken_statement carries
       strict satisfaction from the environment of an application to that
       of the [Let_cont]. *)
    known_to_fit tenv true ->
    gather_uses tenv k (Handler params metadata handler) body
    = Some (uses, xs, ks) ->
    gather_uses_keeps_fit tenv k (Handler params metadata handler) body
    = true ->
    closures_union_env tenv params metadata uses = Some target ->
    use ∈ uses ->
    application_admits params metadata (fst use) (snd use) target.

(* So the handler may be replaced by one that refines it under the
   environment made, if none of the binders passed occurs free in what it
   becomes ([binders_not_free]). *)
Definition gathered_closures_union_refines_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (uses : list (Typing_env.t * list simple)) (xs : list variable)
    (ks : list continuation) (target : Typing_env.t),
    known_to_fit tenv true ->
    gather_uses tenv k (Handler params metadata handler) body
    = Some (uses, xs, ks) ->
    gather_uses_keeps_fit tenv k (Handler params metadata handler) body
    = true ->
    binders_not_free xs ks (Handler params metadata handler') = true ->
    closures_union_env tenv params metadata uses = Some target ->
    expr_refines_under target handler handler' ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* The environment made from the renamed environment, parameters and
   applications is the environment made, renamed. The metadata holds no
   variable. *)
Definition closures_union_env_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (uses : list (Typing_env.t * list simple)),
    closures_union_env (rename_typing_env r tenv)
      (map (rename_variable r) params) metadata
      (map (rename_application r) uses)
    = option_map (rename_typing_env r)
        (closures_union_env tenv params metadata uses).

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* Computed answers of the prover of code ids
   (FlambdaProvers.Provers.prove_code_ids) for the parameter of a handler
   under the environment made. The variables are those of
   FlambdaTypingEnvExamplesSpec.v; a variable of which nothing is to be
   known is bound to [Opaque_identity] of a constant
   (FlambdaSimplifyPassSpec.example_opaque). *)

(* The environment after some [Let]s. *)
Fixpoint example_union_lets (tenv : Typing_env.t)
    (lets : list (variable * flambda_kind * named)) : option Typing_env.t :=
  match lets with
  | [] => Some tenv
  | (x, kind, defining_expr) :: lets =>
    match let_env tenv x kind defining_expr with
    | Some tenv' => example_union_lets tenv' lets
    | None => None
    end
  end.

(* [lets] are bound from the environment that knows nothing; then
   comes the [Let_cont] of the continuation 1, whose handler has the
   one parameter [example_p], of kind value, and whose body is [body].
   The answer is that of the prover for [example_p], under the
   environment made of the applications gathered in [body]. *)
Definition example_union_code_ids
    (lets : list (variable * flambda_kind * named)) (body : expr)
    : option (Proof_of_property.t (list code_id)) :=
  let k : continuation := 1%positive in
  let metadata := make_handler_metadata [Value] in
  match example_union_lets Typing_env.create lets with
  | Some tenv =>
    match gather_uses tenv k (Handler [example_p] metadata Invalid) body with
    | Some (uses, _, _) =>
      match closures_union_env tenv [example_p] metadata uses with
      | Some target =>
        Provers.prove_code_ids target (alias_type_of Value (Var example_p))
      | None => None
      end
    | None => None
    end
  | None => None
  end.

(* The closure at a slot of a set of one function. *)
Definition example_union_closure (slot : function_slot) (code : code_id)
    (value_slots : list (value_slot * simple)) : named :=
  Closure_of_set slot [(slot, code)] value_slots.

(* [apply_cont 1 s]. *)
Definition example_union_apply (s : simple) : expr :=
  Apply_cont (Apply_cont_expr 1%positive [s] None).

(* [let x = first in let y = second in let c = opaque 0 in let_cont 1
   (p) = .. in switch c | 0 -> apply_cont 1 x | 1 -> apply_cont 1 y]:
   nothing is known of the naked immediate [c], and the continuation is
   applied to [x] and to [y]. *)
Definition example_union_of_two (first second : named)
    : option (Proof_of_property.t (list code_id)) :=
  example_union_code_ids
    [(example_x, Value, first); (example_y, Value, second);
     (example_c, naked_immediate_kind,
      example_opaque naked_immediate_kind (Naked_immediate 0))]
    (Switch (Var example_c)
       [(0, Apply_cont_expr 1%positive [Var example_x] None);
        (1, Apply_cont_expr 1%positive [Var example_y] None)]).

(* Two closures at two slots, of the code 1 and of the code 2: the
   parameter is a closure of one of the two. *)
Definition example_union_two_slots_statement : Prop :=
  example_union_of_two (example_union_closure 1%positive 1%positive [])
    (example_union_closure 2%positive 2%positive [])
  = Some (Proof_of_property.Proved [2%positive; 1%positive]).

(* Two closures made alike, at one slot and of one code: the two cases
   are the same. *)
Definition example_union_same_case_statement : Prop :=
  example_union_of_two (example_union_closure 1%positive 1%positive [])
    (example_union_closure 1%positive 1%positive [])
  = Some (Proof_of_property.Proved [1%positive]).

(* Two sets of one function made by [Set_of_closures], which names no
   function slot, of different code: the two closures are at one slot with
   different cases, and the parameter is defined at its kind and no more. *)
Definition example_union_one_slot_two_codes_statement : Prop :=
  example_union_of_two (Set_of_closures 1%positive [])
    (Set_of_closures 2%positive [])
  = Some Proof_of_property.Unknown.

(* A closure and a value of which nothing is known: the parameter is
   defined at its kind and no more. *)
Definition example_union_not_a_closure_statement : Prop :=
  example_union_of_two (example_union_closure 1%positive 1%positive [])
    (example_opaque Value (Tagged_immediate 0))
  = Some Proof_of_property.Unknown.

(* [let y = opaque 0 in let_cont 1 (p) = .. in let x = closure {w = y}
   in apply_cont 1 x]: the closure is made after the [Let_cont], and
   its type speaks of [y], which is bound before it. *)
Definition example_union_slot_in_scope_statement : Prop :=
  example_union_code_ids
    [(example_y, Value, example_opaque Value (Tagged_immediate 0))]
    (Let example_x Value
       (example_union_closure 1%positive 1%positive
          [(example_w, Var example_y)])
       (example_union_apply (Var example_x)))
  = Some (Proof_of_property.Proved [1%positive]).

(* [let_cont 1 (p) = .. in let y = opaque 0 in let x = closure {w = y}
   in apply_cont 1 x]: [y] is bound after the [Let_cont], and the
   parameter is defined at its kind and no more. *)
Definition example_union_slot_out_of_scope_statement : Prop :=
  example_union_code_ids []
    (Let example_y Value (example_opaque Value (Tagged_immediate 0))
       (Let example_x Value
          (example_union_closure 1%positive 1%positive
             [(example_w, Var example_y)])
          (example_union_apply (Var example_x))))
  = Some Proof_of_property.Unknown.
