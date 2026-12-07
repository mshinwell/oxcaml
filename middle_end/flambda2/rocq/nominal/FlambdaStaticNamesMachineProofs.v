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

(* Proofs of the statements of FlambdaStaticNamesMachineSpec.v. Nothing
   here needs review.

   The step of a renamed state goes by cases on its term, through every
   rule of the machine: each part of a rule commutes with the renaming
   by an equation, and the evaluations are those of
   FlambdaStaticNamesPrimitiveProofs.v. A call reads the code that a
   closure names in the renamed static environment, and finds that code
   renamed. The equation of a step gives that of a run by induction on
   the fuel. Each equivalence follows from the run, in one direction for
   every renaming and in the other for the inverse renaming. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaHeapSpec
  FlambdaSemanticsStateSpec FlambdaSemanticsLetContSpec
  FlambdaSemanticsApplyContSpec FlambdaSemanticsSwitchSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaRunUnderSpec FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaNominalSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaStaticNamesPrimitiveSpec
  FlambdaStaticNamesPrimitiveProofs FlambdaStaticNamesMachineSpec.
Import ListNotations.

Section Parts.

Variable r : static_renaming.

(* ======================================================================== *)
(* The tests of subkinds                                                    *)
(* ======================================================================== *)

(* The tagged immediate that a value is, if it is the constant of one. *)
Definition tagged_constant_of (v : value) : option Z :=
  match v with
  | Value_const (Tagged_immediate i) => Some i
  | _ => None
  end.

(* Which of poison (1), null (2) or anything else (0) a value is. *)
Definition special_constant (v : value) : nat :=
  match v with
  | Value_const (Poison _) => 1
  | Value_const Null => 2
  | _ => 0
  end.

Lemma tagged_constant_of_relabel (v : value) :
  tagged_constant_of (relabel_value r v) = tagged_constant_of v.
Proof. destruct v; reflexivity. Qed.

Lemma special_constant_relabel (v : value) :
  special_constant (relabel_value r v) = special_constant v.
Proof. destruct v; reflexivity. Qed.

(* The tests of a subkind with their cases on the constant taken out. *)
Lemma value_of_variant_cases (statics : static_env) (consts : list Z)
    (non_consts : constructor_shapes) (v : value) :
  value_of_subkind statics (Subkind_variant consts non_consts) v
  = match tagged_constant_of v with
    | Some i => is_tagged_immediate v && existsb (Z.eqb i) consts
    | None =>
      match block_of statics v with
      | Some (tag, fields) => block_of_shapes statics non_consts tag fields
      | None => false
      end
    end.
Proof. destruct v; try destruct c; reflexivity. Qed.

Lemma fields_cons_cases (statics : static_env) (nullable : bool)
    (sk : subkind) (sks : field_subkinds) (v : value) (fields : list value) :
  fields_of_subkinds statics (Fields_cons nullable sk sks) (v :: fields)
  = kind_eqb (kind_of_value v) Value
    && match special_constant v with
       | 1 => says_nothing nullable sk
       | 2 => nullable
       | _ => value_of_subkind statics sk v
       end
    && fields_of_subkinds statics sks fields.
Proof. destruct v; try destruct c; reflexivity. Qed.

Lemma value_at_cases (statics : static_env) (ps : param_subkind)
    (v : value) :
  value_at statics ps v
  = match special_constant v with
    | 1 => says_nothing (fst ps) (snd ps)
    | 2 => fst ps
    | _ => value_of_subkind statics (snd ps) v
    end.
Proof. destruct v; try destruct c; reflexivity. Qed.

(* A test of a subkind gives the same answer on a value renamed, under
   the static environment renamed, by the mutual recursion on subkinds,
   shapes and the subkinds of fields. *)
Fixpoint value_of_subkind_relabel (sk : subkind) :
  ∀ (statics : static_env) (v : value),
    value_of_subkind (relabel_static_env r statics) sk (relabel_value r v)
    = value_of_subkind statics sk v
with block_of_shapes_relabel (shapes : constructor_shapes) :
  ∀ (statics : static_env) (tag : Z) (fields : list value),
    block_of_shapes (relabel_static_env r statics) shapes tag
      (map (relabel_value r) fields)
    = block_of_shapes statics shapes tag fields
with fields_of_subkinds_relabel (sks : field_subkinds) :
  ∀ (statics : static_env) (fields : list value),
    fields_of_subkinds (relabel_static_env r statics) sks
      (map (relabel_value r) fields)
    = fields_of_subkinds statics sks fields.
Proof.
  - destruct sk as [ | | n | consts non_consts]; intros statics v.
    + reflexivity.
    + apply is_tagged_immediate_relabel.
    + cbn [value_of_subkind]. rewrite boxed_number_of_relabel.
      reflexivity.
    + rewrite !value_of_variant_cases, tagged_constant_of_relabel,
        is_tagged_immediate_relabel, block_of_relabel.
      destruct (tagged_constant_of v); [ reflexivity | ].
      destruct (block_of statics v) as [[tag fields] | ];
        cbn [option_map fst snd]; [ | reflexivity ].
      apply (block_of_shapes_relabel non_consts).
  - destruct shapes as [ | tag' rest | tag' sks rest];
      intros statics tag fields; cbn [block_of_shapes];
      [ reflexivity | | ];
      destruct (Z.eqb tag tag');
      first
        [ reflexivity
        | apply (fields_of_subkinds_relabel sks)
        | apply (block_of_shapes_relabel rest) ].
  - destruct sks as [ | nullable sk sks]; intros statics [ | v fields];
      cbn [map]; try reflexivity.
    rewrite !fields_cons_cases, kind_of_relabel_value,
      special_constant_relabel, (value_of_subkind_relabel sk statics v),
      (fields_of_subkinds_relabel sks statics fields).
    reflexivity.
Qed.

Lemma value_at_relabel (statics : static_env) (ps : param_subkind)
    (v : value) :
  value_at (relabel_static_env r statics) ps (relabel_value r v)
  = value_at statics ps v.
Proof.
  rewrite !value_at_cases, special_constant_relabel,
    value_of_subkind_relabel.
  reflexivity.
Qed.

Lemma values_of_subkinds_relabel (statics : static_env)
    (vs : list value) (sks : list param_subkind) :
  values_of_subkinds (relabel_static_env r statics)
    (map (relabel_value r) vs) sks
  = values_of_subkinds statics vs sks.
Proof.
  revert vs. induction sks as [ | ps sks IH]; intros [ | v vs];
    cbn [map values_of_subkinds]; try reflexivity.
  rewrite value_at_relabel, IH. reflexivity.
Qed.

(* ======================================================================== *)
(* Terms and code                                                           *)
(* ======================================================================== *)

(* Whether a term binds static names: the test reads the constructors
   of the bindings only, which the renaming keeps. *)
Fixpoint binds_statics_relabel (e : expr) :
  binds_statics (relabel_expr r e) = binds_statics e
with handler_binds_statics_relabel (h : continuation_handler) :
  handler_binds_statics (relabel_handler r h) = handler_binds_statics h.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      cbn [relabel_expr binds_statics]; try reflexivity.
    + apply binds_statics_relabel.
    + apply binds_statics_relabel.
    + rewrite binds_statics_relabel. f_equal.
      induction bindings as [ | [id c | id | s const] bindings IH];
        cbn [map existsb relabel_static_binding binding_binds];
        [ reflexivity | .. ];
        rewrite IH; reflexivity.
    + rewrite handler_binds_statics_relabel, binds_statics_relabel.
      reflexivity.
    + rewrite binds_statics_relabel. f_equal.
      induction handlers as [ | [k h] handlers IH]; cbn [map existsb];
        [ reflexivity | ].
      rewrite handler_binds_statics_relabel, IH. reflexivity.
  - destruct h as [params metadata handler].
    cbn [relabel_handler handler_binds_statics].
    apply binds_statics_relabel.
Qed.

Lemma handlers_bind_statics_relabel
    (handlers : list (continuation * continuation_handler)) :
  handlers_bind_statics
    (map (fun '(k, h) => (k, relabel_handler r h)) handlers)
  = handlers_bind_statics handlers.
Proof.
  unfold handlers_bind_statics.
  induction handlers as [ | [k h] handlers IH]; cbn [map existsb];
    [ reflexivity | ].
  rewrite handler_binds_statics_relabel, IH. reflexivity.
Qed.

(* What the machine reads of code: the renaming moves its body and keeps
   the rest. *)
Lemma code_body_relabel (c : code) :
  code_body (relabel_code r c) = relabel_expr r (code_body c).
Proof. destruct c; reflexivity. Qed.

Lemma code_params_relabel (c : code) :
  code_params (relabel_code r c) = code_params c.
Proof. destruct c; reflexivity. Qed.

Lemma code_my_closure_relabel (c : code) :
  code_my_closure (relabel_code r c) = code_my_closure c.
Proof. destruct c; reflexivity. Qed.

Lemma code_return_continuation_relabel (c : code) :
  code_return_continuation (relabel_code r c) = code_return_continuation c.
Proof. destruct c; reflexivity. Qed.

Lemma code_exn_continuation_relabel (c : code) :
  code_exn_continuation (relabel_code r c) = code_exn_continuation c.
Proof. destruct c; reflexivity. Qed.

Lemma code_params_arity_relabel (c : code) :
  code_params_arity (relabel_code r c) = code_params_arity c.
Proof. destruct c; reflexivity. Qed.

Lemma code_result_arity_relabel (c : code) :
  code_result_arity (relabel_code r c) = code_result_arity c.
Proof. destruct c; reflexivity. Qed.

Lemma code_is_tupled_relabel (c : code) :
  code_is_tupled (relabel_code r c) = code_is_tupled c.
Proof. destruct c; reflexivity. Qed.

Lemma code_is_my_closure_used_relabel (c : code) :
  code_is_my_closure_used (relabel_code r c) = code_is_my_closure_used c.
Proof. destruct c; reflexivity. Qed.

Lemma code_params_subkinds_relabel (c : code) :
  code_params_subkinds (relabel_code r c) = code_params_subkinds c.
Proof. destruct c; reflexivity. Qed.

(* ======================================================================== *)
(* Environments and continuations                                           *)
(* ======================================================================== *)

Lemma bind_params_relabel (params : list variable) :
  ∀ (vs : list value) (vars : env),
    bind_params params (map (relabel_value r) vs) (relabel_env r vars)
    = option_map (relabel_env r) (bind_params params vs vars).
Proof.
  induction params as [ | x params IH]; intros [ | v vs] vars;
    cbn [map bind_params]; try reflexivity.
  exact (IH vs ((x, v) :: vars)).
Qed.

Lemma lookup_relabel_cont_env (k : continuation) (conts : cont_env) :
  lookup k (relabel_cont_env r conts)
  = option_map (relabel_cont_value r) (lookup k conts).
Proof. apply lookup_map_values. Qed.

Lemma resolve_relabel (k : continuation) (conts : cont_env) :
  resolve k (relabel_cont_env r conts)
  = relabel_cont_value r (resolve k conts).
Proof.
  unfold resolve. rewrite lookup_relabel_cont_env.
  destruct (lookup k conts); reflexivity.
Qed.

Lemma relabel_cont_env_app (conts conts' : cont_env) :
  relabel_cont_env r (conts ++ conts')
  = relabel_cont_env r conts ++ relabel_cont_env r conts'.
Proof. apply map_app. Qed.

(* The closures of a group of handlers, made in the environments
   renamed, are the closures renamed. *)
Lemma rec_closures_relabel
    (handlers : list (continuation * continuation_handler)) (vars : env)
    (conts : cont_env) :
  rec_closures (map (fun '(k, h) => (k, relabel_handler r h)) handlers)
    (relabel_env r vars) (relabel_cont_env r conts)
  = relabel_cont_env r (rec_closures handlers vars conts).
Proof.
  unfold rec_closures, relabel_cont_env. rewrite !map_map. apply map_ext.
  intros [k h]. reflexivity.
Qed.

Lemma with_extra_args_relabel (c : cont_value) (extra : list value) :
  with_extra_args (relabel_cont_value r c) (map (relabel_value r) extra)
  = relabel_cont_value r (with_extra_args c extra).
Proof. destruct extra; reflexivity. Qed.

Lemma set_closure_values_relabel (decls : list (function_slot * code_id))
    (vs : list (value_slot * value)) :
  set_closure_values (relabel_function_decls r decls)
    (map (fun slot => (fst slot, relabel_value r (snd slot))) vs)
  = map (relabel_value r) (set_closure_values decls vs).
Proof.
  unfold set_closure_values. unfold relabel_function_decls at 2.
  rewrite !map_map. apply map_ext. intros [slot code]. reflexivity.
Qed.

Lemma naked_immediate_of_relabel (v : value) :
  naked_immediate_of_value (relabel_value r v) = naked_immediate_of_value v.
Proof. destruct v; reflexivity. Qed.

Lemma find_arm_relabel (i : Z) (arms : list (Z * apply_cont)) :
  find_arm i
    (map (fun arm => (fst arm, relabel_apply_cont r (snd arm))) arms)
  = option_map (relabel_apply_cont r) (find_arm i arms).
Proof.
  induction arms as [ | [discriminant ac] arms IH];
    cbn [map find_arm fst snd]; [ reflexivity | ].
  destruct (Z.eqb i discriminant); [ reflexivity | apply IH ].
Qed.

End Parts.

(* ======================================================================== *)
(* Calls                                                                    *)
(* ======================================================================== *)

Section Calls.

Variable r : static_renaming.

(* The call of code renamed, on values renamed: the body renamed runs
   with the parameters bound to the values renamed. *)
Lemma call_code_relabel (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) :
  call_code (relabel_value r closure) (relabel_code r c)
    (map (relabel_value r) vs) args_arity return_arity
    (relabel_cont_value r return_to) (relabel_cont_value r exn_to)
    (relabel_static_env r statics) (relabel_heap r hp) rd
  = relabel_step_result r
      (call_code closure c vs args_arity return_arity return_to exn_to
         statics hp rd).
Proof.
  unfold call_code.
  rewrite code_body_relabel, binds_statics_relabel.
  destruct (binds_statics (code_body c)); [ reflexivity | ].
  rewrite kinds_relabel, code_params_arity_relabel,
    code_result_arity_relabel.
  destruct (negb _); [ reflexivity | ].
  rewrite code_params_subkinds_relabel, values_of_subkinds_relabel.
  destruct (negb _); [ reflexivity | ].
  rewrite code_is_my_closure_used_relabel, code_my_closure_relabel,
    code_params_relabel, code_return_continuation_relabel,
    code_exn_continuation_relabel.
  replace
    (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
       (relabel_value r closure))
    with
      (relabel_env r
         (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
            closure))
    by (destruct (code_is_my_closure_used c); reflexivity).
  rewrite bind_params_relabel.
  destruct
    (bind_params (code_params c) vs
       (my_closure_bound (code_is_my_closure_used c) (code_my_closure c)
          closure));
    reflexivity.
Qed.

Lemma tuple_fields_from_relabel (statics : static_env) (size : nat)
    (tuple : value) (count : nat) :
  ∀ field : nat,
    tuple_fields_from (relabel_static_env r statics) size
      (relabel_value r tuple) field count
    = option_map (map (relabel_value r))
        (tuple_fields_from statics size tuple field count).
Proof.
  induction count as [ | count IH]; intros field;
    cbn [tuple_fields_from]; [ reflexivity | ].
  change [relabel_value r tuple] with (map (relabel_value r) [tuple]).
  rewrite eval_prim_relabelled, IH.
  destruct (eval_prim statics _ [tuple]); cbn [option_map];
    [ | reflexivity ].
  destruct (tuple_fields_from statics size tuple (S field) count);
    reflexivity.
Qed.

(* The arguments of a call, with their values renamed. *)
Definition relabel_arguments (arguments : list value * arity)
    : list value * arity :=
  (map (relabel_value r) (fst arguments), snd arguments).

Lemma detuple_relabel (statics : static_env) (size : nat)
    (vs : list value) (args_arity : arity) :
  detuple (relabel_static_env r statics) size (map (relabel_value r) vs)
    args_arity
  = option_map relabel_arguments (detuple statics size vs args_arity).
Proof.
  unfold detuple.
  destruct vs as [ | tuple rest]; [ reflexivity | ].
  destruct args_arity as [ | first rest_arity]; [ reflexivity | ].
  rewrite kinds_relabel. cbn [map]. destruct (negb _); [ reflexivity | ].
  unfold tuple_fields. rewrite tuple_fields_from_relabel.
  destruct (tuple_fields_from statics size tuple 0 size) as [fields | ];
    cbn [option_map]; [ | reflexivity ].
  unfold relabel_arguments. cbn [fst snd]. rewrite map_app. reflexivity.
Qed.

Lemma arguments_for_code_relabel (statics : static_env) (c : code)
    (vs : list value) (args_arity : arity) :
  arguments_for_code (relabel_static_env r statics) (relabel_code r c)
    (map (relabel_value r) vs) args_arity
  = option_map relabel_arguments
      (arguments_for_code statics c vs args_arity).
Proof.
  unfold arguments_for_code.
  rewrite code_is_tupled_relabel, code_params_arity_relabel.
  destruct (code_is_tupled c); [ apply detuple_relabel | reflexivity ].
Qed.

(* What a call is, with its values and its code renamed. *)
Definition relabel_shape (shape : call_shape) : call_shape :=
  match shape with
  | Full_call closure c vs args_arity =>
    Full_call (relabel_value r closure) (relabel_code r c)
      (map (relabel_value r) vs) args_arity
  | Over_call closure c vs remaining args_arity remaining_arity =>
    Over_call (relabel_value r closure) (relabel_code r c)
      (map (relabel_value r) vs) (map (relabel_value r) remaining)
      args_arity remaining_arity
  | Partial_call partial => Partial_call (relabel_value r partial)
  end.

Lemma shape_of_code_call_relabel (closure : value) (c : code)
    (vs : list value) (args_arity return_arity : arity) :
  shape_of_code_call (relabel_value r closure) (relabel_code r c)
    (map (relabel_value r) vs) args_arity return_arity
  = option_map relabel_shape
      (shape_of_code_call closure c vs args_arity return_arity).
Proof.
  unfold shape_of_code_call. cbv zeta.
  rewrite code_params_arity_relabel, code_result_arity_relabel,
    code_is_tupled_relabel.
  destruct (Nat.eqb _ _); [ reflexivity | ].
  rewrite kinds_relabel. destruct (negb _); [ reflexivity | ].
  destruct (Nat.ltb _ _).
  - cbn [option_map relabel_shape]. rewrite firstn_map, skipn_map.
    reflexivity.
  - destruct (code_is_tupled c); reflexivity.
Qed.

Lemma known_arity_full_relabel (statics : static_env) (called : code_id)
    (args_arity : arity) :
  known_arity_full (relabel_static_env r statics) (relabel_code_id r called)
    args_arity
  = known_arity_full statics called args_arity.
Proof.
  unfold known_arity_full. rewrite lookup_relabel_code.
  destruct args_arity; [ reflexivity | ].
  destruct (lookup called (static_code statics)) as [c | ];
    cbn [option_map]; [ | reflexivity ].
  rewrite code_is_tupled_relabel, code_params_arity_relabel. reflexivity.
Qed.

Lemma code_ids_allow_relabel (code_ids : option (list code_id))
    (called : code_id) :
  code_ids_allow (option_map (map (relabel_code_id r)) code_ids)
    (relabel_code_id r called)
  = code_ids_allow code_ids called.
Proof.
  destruct code_ids as [ids | ]; cbn [option_map code_ids_allow];
    [ apply among_relabel_code_ids | reflexivity ].
Qed.

(* The end of [shape_of_closure_call], once the test of the code called
   is made: the code that a closure names is found renamed. *)
Lemma closure_call_found (statics : static_env) (called : code_id)
    (expected : bool) (closure : value) (vs : list value)
    (args_arity return_arity : arity) :
  match expected,
    lookup (relabel_code_id r called)
      (static_code (relabel_static_env r statics))
  with
  | true, Some c =>
    let* '(vs', args_arity') :=
      arguments_for_code (relabel_static_env r statics) c
        (map (relabel_value r) vs) args_arity
    in
    shape_of_code_call (relabel_value r closure) c vs' args_arity'
      return_arity
  | _, _ => None
  end
  = option_map relabel_shape
      match expected, lookup called (static_code statics) with
      | true, Some c =>
        let* '(vs', args_arity') :=
          arguments_for_code statics c vs args_arity
        in
        shape_of_code_call closure c vs' args_arity' return_arity
      | _, _ => None
      end.
Proof.
  rewrite lookup_relabel_code.
  destruct expected; [ | reflexivity ].
  destruct (lookup called (static_code statics)) as [c | ];
    cbn [option_map]; [ | reflexivity ].
  rewrite arguments_for_code_relabel.
  destruct (arguments_for_code statics c vs args_arity)
    as [[vs' args_arity'] | ];
    cbn [option_map relabel_arguments fst snd]; [ | reflexivity ].
  apply shape_of_code_call_relabel.
Qed.

(* The test of the code that a call names is kept: by equality of two
   code ids for a direct call, by membership in the list for a call of
   known arity. *)
Lemma shape_of_closure_call_relabel (statics : static_env)
    (closure : value) (kind : call_kind) (vs : list value)
    (args_arity return_arity : arity) :
  shape_of_closure_call (relabel_static_env r statics)
    (relabel_value r closure) (relabel_call_kind r kind)
    (map (relabel_value r) vs) args_arity return_arity
  = option_map relabel_shape
      (shape_of_closure_call statics closure kind vs args_arity
         return_arity).
Proof.
  unfold shape_of_closure_call. rewrite closure_of_relabel.
  destruct (closure_of statics closure) as [[called slots] | ];
    cbn [option_map fst snd]; [ | reflexivity ].
  destruct kind as [named | | code_ids]; cbn [relabel_call_kind].
  - rewrite relabel_code_id_eqb. apply closure_call_found.
  - exact
      (closure_call_found statics called true closure vs args_arity
         return_arity).
  - rewrite code_ids_allow_relabel, known_arity_full_relabel.
    apply closure_call_found.
Qed.

Lemma shape_of_call_relabel (statics : static_env) (callee : value)
    (kind : call_kind) (vs : list value) (args_arity return_arity : arity) :
  shape_of_call (relabel_static_env r statics) (relabel_value r callee)
    (relabel_call_kind r kind) (map (relabel_value r) vs) args_arity
    return_arity
  = option_map relabel_shape
      (shape_of_call statics callee kind vs args_arity return_arity).
Proof.
  unfold shape_of_call.
  destruct kind as [named | | code_ids].
  - exact
      (shape_of_closure_call_relabel statics callee (Direct named) vs
         args_arity return_arity).
  - cbn [relabel_call_kind].
    destruct (partial_application_of callee)
      as [[[closure applied] applied_arity] | ] eqn:Hpartial.
    + destruct callee; try discriminate. injection Hpartial as -> -> ->.
      cbn [relabel_value partial_application_of].
      destruct args_arity; [ reflexivity | ].
      rewrite kinds_relabel. destruct (kinds_eqb _ _); [ | reflexivity ].
      rewrite <- map_app.
      exact
        (shape_of_closure_call_relabel statics closure
           Indirect_unknown_arity (applied ++ vs) _ return_arity).
    + replace (partial_application_of (relabel_value r callee))
        with (@None (value * list value * arity))
        by (destruct callee; try reflexivity; discriminate).
      exact
        (shape_of_closure_call_relabel statics callee
           Indirect_unknown_arity vs args_arity return_arity).
  - exact
      (shape_of_closure_call_relabel statics callee
         (Indirect_known_arity code_ids) vs args_arity return_arity).
Qed.

Lemma shape_of_no_callee_call_relabel (statics : static_env)
    (kind : call_kind) (vs : list value) (args_arity : arity) :
  shape_of_no_callee_call (relabel_static_env r statics)
    (relabel_call_kind r kind) (map (relabel_value r) vs) args_arity
  = option_map relabel_shape
      (shape_of_no_callee_call statics kind vs args_arity).
Proof.
  destruct kind as [named | | code_ids];
    cbn [relabel_call_kind shape_of_no_callee_call]; try reflexivity.
  rewrite lookup_relabel_code.
  destruct (lookup named (static_code statics)) as [c | ];
    cbn [option_map]; [ | reflexivity ].
  rewrite code_is_tupled_relabel, code_is_my_closure_used_relabel.
  destruct (code_is_tupled c || code_is_my_closure_used c); reflexivity.
Qed.

(* A call of a shape renamed comes to the result renamed, where what a
   partial application returns to commutes with the renaming. *)
Lemma run_call_relabel
    (return_partial return_partial' : value -> step_result)
    (shape : option call_shape) (return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
    (rd : read_record) :
  (∀ partial : value,
    return_partial' (relabel_value r partial)
    = relabel_step_result r (return_partial partial)) ->
  run_call return_partial' (option_map relabel_shape shape) return_arity
    (relabel_cont_value r return_to) (relabel_cont_value r exn_to)
    (relabel_static_env r statics) (relabel_heap r hp) rd
  = relabel_step_result r
      (run_call return_partial shape return_arity return_to exn_to statics
         hp rd).
Proof.
  intros Hpartial.
  destruct shape
    as [[closure c vs args_arity
        | closure c vs remaining args_arity remaining_arity | partial] | ];
    cbn [option_map relabel_shape run_call].
  - apply call_code_relabel.
  - rewrite code_result_arity_relabel.
    exact
      (call_code_relabel closure c vs args_arity (code_result_arity c)
         (Over_application remaining remaining_arity return_arity return_to
            exn_to)
         exn_to statics hp rd).
  - apply Hpartial.
  - reflexivity.
Qed.

End Calls.

Theorem apply_cont_value_relabelled : apply_cont_value_relabelled_statement.
Proof.
  intros r c.
  induction c
    as [[params metadata handler] def_vars def_conts recursive | k
       | c IH extra
       | remaining remaining_arity return_arity return_to exn_to IHreturn _
       | kinds return_to IHreturn_at]
    using cont_value_over_ind;
    intros vs statics hp rd.
  - cbn [relabel_cont_value relabel_handler apply_cont_value].
    rewrite kinds_relabel.
    destruct (kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata));
      [ | reflexivity ].
    rewrite values_of_subkinds_relabel.
    destruct (values_of_subkinds statics vs (hm_params_subkinds metadata));
      [ | reflexivity ].
    rewrite bind_params_relabel.
    destruct (bind_params params vs def_vars) as [handler_vars | ];
      cbn [option_map]; [ | reflexivity ].
    cbn [relabel_step_result]. unfold relabel_state. simpl_state.
    rewrite relabel_cont_env_app, <- rec_closures_relabel. reflexivity.
  - reflexivity.
  - cbn [relabel_cont_value apply_cont_value]. rewrite <- map_app.
    apply IH.
  - destruct vs as [ | v [ | v' vs]]; try reflexivity.
    cbn [relabel_cont_value apply_cont_value map].
    pose proof
      (shape_of_call_relabel r statics v Indirect_unknown_arity remaining
         remaining_arity return_arity)
      as Hshape.
    cbn [relabel_call_kind] in Hshape. rewrite Hshape.
    apply run_call_relabel. intros partial.
    exact (IHreturn [partial] statics hp rd).
  - cbn [relabel_cont_value apply_cont_value]. rewrite kinds_relabel.
    destruct (kinds_eqb (map kind_of_value vs) kinds);
      [ apply IHreturn_at | reflexivity ].
Qed.

Lemma call_function_relabel (r : static_renaming) (callee : value)
    (kind : call_kind) (vs : list value) (args_arity return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
    (rd : read_record) :
  call_function (relabel_value r callee) (relabel_call_kind r kind)
    (map (relabel_value r) vs) args_arity return_arity
    (relabel_cont_value r return_to) (relabel_cont_value r exn_to)
    (relabel_static_env r statics) (relabel_heap r hp) rd
  = relabel_step_result r
      (call_function callee kind vs args_arity return_arity return_to exn_to
         statics hp rd).
Proof.
  unfold call_function. rewrite shape_of_call_relabel.
  apply run_call_relabel. intros partial.
  exact (apply_cont_value_relabelled r return_to [partial] statics hp rd).
Qed.

(* ======================================================================== *)
(* A step and a run                                                         *)
(* ======================================================================== *)

(* The rule of a set of closures, apart: the match on its function
   declarations is read once the values of the value slots are known. *)
Lemma step_let_set_relabel (r : static_renaming) (bound_vars : list variable)
    (decls : list (function_slot * code_id))
    (slots : list (value_slot * simple)) (body : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  step
    (State
       (Let_set_of_closures bound_vars (relabel_function_decls r decls)
          (relabel_slot_simples r slots) (relabel_expr r body))
       (relabel_env r vars) (relabel_cont_env r conts)
       (relabel_static_env r statics) (relabel_heap r hp) rd)
  = relabel_step_result r
      (step
         (State (Let_set_of_closures bound_vars decls slots body) vars conts
            statics hp rd)).
Proof.
  rewrite !step_let_set_of_closures, eval_value_slots_relabel.
  destruct (eval_value_slots vars slots) as [vs | ]; cbn [option_map].
  2: { destruct decls; reflexivity. }
  rewrite set_closure_values_relabel, bind_params_relabel.
  destruct (bind_params bound_vars (set_closure_values decls vs) vars);
    destruct decls; reflexivity.
Qed.

Theorem step_relabelled : step_relabelled_statement.
Proof.
  intros r s. rewrite (state_eta s). unfold relabel_state. simpl_state.
  destruct (state_expr s)
    as [ x kind d body | xs decls slots body | bindings body | k h body
       | handlers body | ap | ac | scrutinee arms | ];
    cbn [relabel_expr].
  - (* Let *)
    rewrite !step_let_exec, exec_named_relabel.
    destruct
      (exec_named (state_statics s) (state_heap s) (state_reads s)
         (state_vars s) d)
      as [[[v hp'] rd'] | ];
      cbn [option_map fst snd]; [ | reflexivity ].
    rewrite kind_of_relabel_value.
    destruct (kind_eqb (kind_of_value v) kind); reflexivity.
  - (* Let_set_of_closures *)
    apply step_let_set_relabel.
  - (* Let_static *)
    rewrite !step_let_static, eval_static_bindings_relabelled.
    destruct
      (eval_static_bindings (state_vars s) bindings (state_statics s));
      reflexivity.
  - (* Let_cont_non_recursive *)
    rewrite !step_let_cont_non_recursive. reflexivity.
  - (* Let_cont_recursive *)
    rewrite !step_let_cont_recursive, handlers_bind_statics_relabel.
    destruct (handlers_bind_statics handlers); [ reflexivity | ].
    rewrite rec_closures_relabel, <- relabel_cont_env_app. reflexivity.
  - (* Apply *)
    rewrite !step_apply, exn_extra_simples_relabel.
    cbn [relabel_apply ap_callee ap_call_kind ap_args ap_continuation
         ap_exn_continuation ap_args_arity ap_return_arity].
    destruct (ap_callee ap) as [callee_simple | ]; cbn [option_map].
    + rewrite eval_simple_relabelled, !eval_simples_relabel.
      destruct (eval_simple (state_vars s) callee_simple) as [callee | ];
        cbn [option_map]; [ | reflexivity ].
      destruct (eval_simples (state_vars s) (ap_args ap)) as [vs | ];
        cbn [option_map]; [ | reflexivity ].
      destruct (eval_simples (state_vars s) (exn_extra_simples ap))
        as [extra | ];
        cbn [option_map]; [ | reflexivity ].
      rewrite !resolve_relabel, with_extra_args_relabel.
      apply call_function_relabel.
    + rewrite !eval_simples_relabel.
      destruct (eval_simples (state_vars s) (ap_args ap)) as [vs | ];
        cbn [option_map]; [ | reflexivity ].
      destruct (eval_simples (state_vars s) (exn_extra_simples ap))
        as [extra | ];
        cbn [option_map]; [ | reflexivity ].
      rewrite !resolve_relabel, with_extra_args_relabel.
      rewrite !call_no_callee_eq, shape_of_no_callee_call_relabel.
      apply run_call_relabel. intros partial. reflexivity.
  - (* Apply_cont *)
    rewrite !step_apply_cont.
    cbn [relabel_apply_cont ac_args ac_continuation].
    rewrite eval_simples_relabel.
    destruct (eval_simples (state_vars s) (ac_args ac)) as [vs | ];
      cbn [option_map]; [ | reflexivity ].
    unfold apply_continuation. rewrite resolve_relabel.
    apply apply_cont_value_relabelled.
  - (* Switch *)
    rewrite !step_switch, eval_simple_relabelled.
    destruct (eval_simple (state_vars s) scrutinee) as [v | ];
      cbn [option_map]; [ | reflexivity ].
    rewrite naked_immediate_of_relabel.
    destruct (naked_immediate_of_value v) as [i | ]; [ | reflexivity ].
    rewrite find_arm_relabel.
    destruct (find_arm i arms); reflexivity.
  - (* Invalid *)
    rewrite !step_invalid. reflexivity.
Qed.

Theorem run_relabelled : run_relabelled_statement.
Proof.
  intros r fuel. induction fuel as [ | fuel IH]; intros s; cbn [run];
    [ reflexivity | ].
  rewrite step_relabelled.
  destruct (step s) as [s' | k vs hp rd | ]; cbn [relabel_step_result];
    [ apply IH | reflexivity | reflexivity ].
Qed.

(* ======================================================================== *)
(* The inverse renaming                                                     *)
(* ======================================================================== *)

Section Inverse.

Variable r : static_renaming.

Local Abbreviation inverse := (inverse_static_renaming r).

(* A renaming and its inverse cancel, in either order. *)
Lemma relabel_value_inverse (v : value) :
  relabel_value inverse (relabel_value r v) = v
  ∧ relabel_value r (relabel_value inverse v) = v.
Proof.
  split; rewrite <- relabel_value_compose; apply relabel_value_fixed;
    first
      [ apply (proj1 (inverse_after_fixes r))
      | apply (proj2 (inverse_after_fixes r))
      | apply (proj1 (after_inverse_fixes r))
      | apply (proj2 (after_inverse_fixes r)) ].
Qed.

Lemma relabel_values_inverse (vs : list value) :
  map (relabel_value inverse) (map (relabel_value r) vs) = vs
  ∧ map (relabel_value r) (map (relabel_value inverse) vs) = vs.
Proof.
  split; induction vs as [ | v vs IH]; cbn [map]; try reflexivity;
    rewrite IH;
    [ rewrite (proj1 (relabel_value_inverse v))
    | rewrite (proj2 (relabel_value_inverse v)) ];
    reflexivity.
Qed.

Lemma relabel_heap_inverse (hp : heap) :
  relabel_heap inverse (relabel_heap r hp) = hp
  ∧ relabel_heap r (relabel_heap inverse hp) = hp.
Proof.
  split; rewrite <- relabel_heap_compose; apply relabel_heap_fixed;
    first
      [ apply (proj1 (inverse_after_fixes r))
      | apply (proj2 (inverse_after_fixes r))
      | apply (proj1 (after_inverse_fixes r))
      | apply (proj2 (after_inverse_fixes r)) ].
Qed.

Lemma relabel_static_env_inverse (statics : static_env) :
  relabel_static_env inverse (relabel_static_env r statics) = statics
  ∧ relabel_static_env r (relabel_static_env inverse statics) = statics.
Proof.
  split; rewrite <- relabel_static_env_compose;
    apply relabel_static_env_fixed;
    first
      [ apply (proj1 (inverse_after_fixes r))
      | apply (proj2 (inverse_after_fixes r))
      | apply (proj1 (after_inverse_fixes r))
      | apply (proj2 (after_inverse_fixes r)) ].
Qed.

Lemma relabel_behaviour_inverse (b : behaviour) :
  relabel_behaviour inverse (relabel_behaviour r b) = b
  ∧ relabel_behaviour r (relabel_behaviour inverse b) = b.
Proof.
  destruct b as [k vs hp | | ]; cbn [relabel_behaviour];
    [ | split; reflexivity | split; reflexivity ].
  rewrite (proj1 (relabel_values_inverse vs)),
    (proj2 (relabel_values_inverse vs)), (proj1 (relabel_heap_inverse hp)),
    (proj2 (relabel_heap_inverse hp)).
  split; reflexivity.
Qed.

Lemma relabel_step_result_inverse (result : step_result) :
  relabel_step_result inverse (relabel_step_result r result) = result.
Proof.
  destruct result as [s | k vs hp rd | ]; cbn [relabel_step_result];
    [ | | reflexivity ].
  - rewrite (proj1 (relabel_state_inverse r s)). reflexivity.
  - rewrite (proj1 (relabel_values_inverse vs)),
      (proj1 (relabel_heap_inverse hp)).
    reflexivity.
Qed.

Lemma relabel_exit_world_inverse (w : exit_world) :
  relabel_exit_world inverse (relabel_exit_world r w) = w
  ∧ relabel_exit_world r (relabel_exit_world inverse w) = w.
Proof.
  destruct w as [k vs statics hp rd]. unfold relabel_exit_world.
  cbn [exit_cont exit_values exit_statics exit_heap exit_reads].
  rewrite (proj1 (relabel_values_inverse vs)),
    (proj2 (relabel_values_inverse vs)),
    (proj1 (relabel_static_env_inverse statics)),
    (proj2 (relabel_static_env_inverse statics)),
    (proj1 (relabel_heap_inverse hp)), (proj2 (relabel_heap_inverse hp)).
  split; reflexivity.
Qed.

End Inverse.

(* ======================================================================== *)
(* Behaviours, and the world of an exit                                     *)
(* ======================================================================== *)

(* One direction, for every renaming; the other is this one for the
   inverse. *)
Lemma behaves_relabel (r : static_renaming) (s : state) (b : behaviour) :
  behaves s b -> behaves (relabel_state r s) (relabel_behaviour r b).
Proof.
  destruct b as [k vs hp | | ]; cbn [behaves relabel_behaviour].
  - intros (fuel & rd & Hrun). exists fuel, rd.
    rewrite run_relabelled, Hrun. reflexivity.
  - intros (fuel & Hrun). exists fuel.
    rewrite run_relabelled, Hrun. reflexivity.
  - intros Hdiverges fuel. destruct (Hdiverges fuel) as (s' & Hrun).
    exists (relabel_state r s'). rewrite run_relabelled, Hrun. reflexivity.
Qed.

Theorem behaves_relabelled : behaves_relabelled_statement.
Proof.
  intros r s b. split; [ | apply behaves_relabel ].
  intros Hbehaves.
  apply (behaves_relabel (inverse_static_renaming r)) in Hbehaves.
  rewrite (proj1 (relabel_state_inverse r s)),
    (proj1 (relabel_behaviour_inverse r b)) in Hbehaves.
  exact Hbehaves.
Qed.

(* A behaviour of a renamed state is the renaming of one of the state. *)
Lemma behaves_of_relabelled (r : static_renaming) (s : state)
    (b : behaviour) :
  behaves (relabel_state r s) b
  <-> behaves s (relabel_behaviour (inverse_static_renaming r) b).
Proof.
  rewrite <- (proj2 (relabel_behaviour_inverse r b)) at 1.
  apply behaves_relabelled.
Qed.

Lemma step_result_behaves_relabel (r : static_renaming)
    (result : step_result) (b : behaviour) :
  step_result_behaves result b ->
  step_result_behaves (relabel_step_result r result)
    (relabel_behaviour r b).
Proof.
  destruct result as [s | k vs hp rd | ];
    cbn [relabel_step_result step_result_behaves].
  - apply behaves_relabel.
  - intros ->. reflexivity.
  - intros ->. reflexivity.
Qed.

Theorem step_result_behaves_relabelled :
  step_result_behaves_relabelled_statement.
Proof.
  intros r result b. split; [ | apply step_result_behaves_relabel ].
  intros Hbehaves.
  apply (step_result_behaves_relabel (inverse_static_renaming r))
    in Hbehaves.
  rewrite relabel_step_result_inverse,
    (proj1 (relabel_behaviour_inverse r b)) in Hbehaves.
  exact Hbehaves.
Qed.

Lemma exits_world_relabel (r : static_renaming) (s : state)
    (w : exit_world) :
  exits_world s w -> exits_world (relabel_state r s) (relabel_exit_world r w).
Proof.
  intros (n & last & Hrun & Hstep & Hstatics).
  exists n, (relabel_state r last). split; [ | split ].
  - rewrite run_relabelled, Hrun. reflexivity.
  - rewrite step_relabelled, Hstep. reflexivity.
  - unfold relabel_state, relabel_exit_world.
    cbn [state_statics exit_statics]. rewrite Hstatics. reflexivity.
Qed.

Theorem exits_world_relabelled : exits_world_relabelled_statement.
Proof.
  intros r s w. split; [ | apply exits_world_relabel ].
  intros Hexits.
  apply (exits_world_relabel (inverse_static_renaming r)) in Hexits.
  rewrite (proj1 (relabel_state_inverse r s)),
    (proj1 (relabel_exit_world_inverse r w)) in Hexits.
  exact Hexits.
Qed.

(* A world that a renamed state leaves is the renaming of one that the
   state leaves. *)
Lemma exits_world_of_relabelled (r : static_renaming) (s : state)
    (w : exit_world) :
  exits_world (relabel_state r s) w ->
  exits_world s (relabel_exit_world (inverse_static_renaming r) w).
Proof.
  intros Hexits. apply (exits_world_relabelled r).
  rewrite (proj2 (relabel_exit_world_inverse r w)). exact Hexits.
Qed.

(* ======================================================================== *)
(* Two states, both renamed                                                 *)
(* ======================================================================== *)

Lemma refines_relabel (r : static_renaming) (source target : state) :
  refines source target ->
  refines (relabel_state r source) (relabel_state r target).
Proof.
  intros [Hexits Hends]. split.
  - intros k vs hp. rewrite !behaves_of_relabelled. apply Hexits.
  - intros b Hb. rewrite !behaves_of_relabelled.
    change (relabel_behaviour (inverse_static_renaming r) Goes_wrong)
      with Goes_wrong.
    apply Hends. destruct b; [ discriminate | discriminate | exact Hb ].
Qed.

Theorem refines_relabelled : refines_relabelled_statement.
Proof.
  intros r source target. split; [ | apply refines_relabel ].
  intros Hrefines.
  apply (refines_relabel (inverse_static_renaming r)) in Hrefines.
  rewrite !(proj1 (relabel_state_inverse r _)) in Hrefines.
  exact Hrefines.
Qed.

Theorem equivalent_relabelled : equivalent_relabelled_statement.
Proof.
  intros r s s'. split.
  - intros Hequivalent b.
    pose proof (Hequivalent (relabel_behaviour r b)) as Hb.
    rewrite (behaves_relabelled r s), (behaves_relabelled r s') in Hb.
    exact Hb.
  - intros Hequivalent b. rewrite !behaves_of_relabelled.
    apply Hequivalent.
Qed.

Theorem refines_world_relabelled : refines_world_relabelled_statement.
Proof.
  intros r R source target [Hexits Hends]. split.
  - intros w Hw. apply exits_world_of_relabelled in Hw.
    destruct (Hexits _ Hw) as (w' & Hw' & Hrelated).
    exists (relabel_exit_world r w'). split.
    + apply exits_world_relabel. exact Hw'.
    + exists (relabel_exit_world (inverse_static_renaming r) w), w'.
      split; [ exact Hrelated | split; [ | reflexivity ] ].
      symmetry. apply (proj2 (relabel_exit_world_inverse r w)).
  - intros b Hb Hbehaves. rewrite behaves_of_relabelled in Hbehaves.
    destruct (Hends (relabel_behaviour (inverse_static_renaming r) b))
      as [Hwrong | (w & Hw)].
    + destruct b; [ discriminate | discriminate | exact Hb ].
    + exact Hbehaves.
    + left. apply behaves_of_relabelled. exact Hwrong.
    + right. exists (relabel_exit_world r w). apply exits_world_relabel.
      exact Hw.
Qed.

Theorem refines_world_relabelled_kept : refines_world_relabelled_kept_statement.
Proof.
  intros r R source target Hkept Hrefines.
  apply (refines_world_weaken (relabel_world_relation r R) R).
  - intros w w' (w0 & w0' & Hrelated & -> & ->). apply Hkept.
    exact Hrelated.
  - apply refines_world_relabelled. exact Hrefines.
Qed.

(* ======================================================================== *)
(* A state and the state renamed                                            *)
(* ======================================================================== *)

Theorem relabelled_state_refines : relabelled_state_refines_statement.
Proof.
  intros r s. split.
  - intros w Hw. exists (relabel_exit_world r w).
    split; [ apply exits_world_relabel; exact Hw | reflexivity ].
  - intros b Hb Hbehaves. rewrite behaves_of_relabelled in Hbehaves.
    destruct b as [k vs hp | | ];
      [ | left; exact Hbehaves | contradiction Hb; reflexivity ].
    right. cbn [relabel_behaviour] in Hbehaves.
    apply exits_world_behaves in Hbehaves as (statics & rd & Hw).
    eexists. exact Hw.
Qed.
