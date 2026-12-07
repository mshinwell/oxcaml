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

(* Subkinds at binders: what follows from the machine's test of subkinds.

   This file is to be reviewed: the statements.

   Where a handler is applied or the body of code is entered, the machine
   has no step unless the values are of what the parameters state beyond
   their kinds: [apply_cont_value] (FlambdaSemanticsApplyContSpec.v) and
   [call_code] (FlambdaSemanticsCallSpec.v) test [values_of_subkinds]
   (FlambdaSubkindSpec.v). A [Let] states no subkind in the compiler
   ([Bound_var]), and the machine tests none there. This is decision D25,
   at parameters.

   The statements say that a parameter so bound holds a value of what it
   states, that this stays true as the static environment grows, that the
   test looks at a value only through its observations, and what a load
   from a value of the subkind of a block of one tag gives. The proofs are
   in FlambdaSubkindBinderProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A parameter holds a value of what it states                              *)
(* ======================================================================== *)

(* If applying a handler to values [vs] takes a step, [vs] are of what the
   parameters of the handler state. *)
Definition handler_binds_at_subkinds_statement : Prop :=
  ∀ (params : list variable) (metadata : handler_metadata) (handler : expr)
    (def_vars : env) (def_conts : cont_env)
    (recursive : list (continuation * continuation_handler))
    (vs : list value) (statics : static_env) (hp : heap) (rd : read_record)
    (s : state),
    apply_cont_value
      (Closure (Handler params metadata handler) def_vars def_conts recursive)
      vs statics hp rd
    = Step s ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true.

(* If [call_code] takes a step with the arguments [vs], [vs] are of what the
   parameters of [c] state. *)
Definition call_binds_at_subkinds_statement : Prop :=
  ∀ (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (s : state),
    call_code closure c vs args_arity return_arity return_to exn_to statics hp
      rd
    = Step s ->
    values_of_subkinds statics vs (code_params_subkinds c) = true.

(* ======================================================================== *)
(* What a subkind says stays true                                           *)
(* ======================================================================== *)

(* What a subkind says of a value stays true as the static environment
   grows ([statics_extend]), so it still holds where the parameter is used. *)
Definition value_of_subkind_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (sk : subkind) (v : value),
    statics_extend statics statics' ->
    value_of_subkind statics sk v = true ->
    value_of_subkind statics' sk v = true.

(* This holds too of a list of values and what a list of parameters states
   of them ([values_of_subkinds]). *)
Definition values_of_subkinds_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (vs : list value)
    (sks : list param_subkind),
    statics_extend statics statics' ->
    values_of_subkinds statics vs sks = true ->
    values_of_subkinds statics' vs sks = true.

(* ======================================================================== *)
(* The test reads a value through the observations only                     *)
(* ======================================================================== *)

(* Suppose that [R] relates a constant, on either side, only to itself
   ([relates_constants]) and preserves observations
   ([relates_observations], FlambdaPrimitiveLawsSpec.v). If [R] relates
   [vs] to [vs'] one for one and [vs] pass the subkind test, so do [vs']. *)
Definition values_of_subkinds_related_statement : Prop :=
  ∀ (R : value -> value -> Prop) (statics statics' : static_env)
    (vs vs' : list value) (sks : list param_subkind),
    relates_constants R ->
    relates_observations R statics statics' ->
    Forall2 R vs vs' ->
    values_of_subkinds statics vs sks = true ->
    values_of_subkinds statics' vs' sks = true.

(* ======================================================================== *)
(* A block of one tag                                                       *)
(* ======================================================================== *)

(* The subkind of a block of tag [tag] whose fields are of [fields], such
   as a tuple or a record. *)
Definition block_subkind (tag : Z) (fields : field_subkinds) : subkind :=
  Subkind_variant [] (Shape_determined tag fields Shapes_nil).

Fixpoint number_of_fields (sks : field_subkinds) : nat :=
  match sks with
  | Fields_nil => 0
  | Fields_cons _ _ rest => S (number_of_fields rest)
  end.

(* For a value of [block_subkind tag sks], [block_of] gives the tag [tag]
   and one field per entry of [sks]. Each field has kind [Value] and passes
   the test of its entry, of whether it may be null and of its subkind. *)
Definition value_of_block_subkind_statement : Prop :=
  ∀ (statics : static_env) (tag : Z) (sks : field_subkinds) (v : value),
    value_of_subkind statics (block_subkind tag sks) v = true ->
    ∃ fields : list value,
      block_of statics v = Some (tag, fields)
      ∧ length fields = number_of_fields sks
      ∧ fields_of_subkinds statics sks fields = true
      ∧ Forall (fun field => kind_of_value field = Value) fields.

(* A load from a value of [block_subkind tag sks] gives the same result
   whether or not its access kind names the tag and the number of fields. *)
Definition load_at_block_subkind_statement : Prop :=
  ∀ (statics : static_env) (tag : Z) (sks : field_subkinds) (v : value)
    (field_kind : block_access_field_kind) (field : Z),
    value_of_subkind statics (block_subkind tag sks) v = true ->
    eval_block_load statics
      (Block_access_values (Some tag)
         (Some (Z.of_nat (number_of_fields sks))) field_kind)
      field v
    = eval_block_load statics (Block_access_values None None field_kind)
        field v.

(* What [sks] states of the field at a position: whether it may be null,
   and its subkind. *)
Fixpoint field_subkind_at (sks : field_subkinds) (field : nat)
    : option param_subkind :=
  match sks, field with
  | Fields_nil, _ => None
  | Fields_cons nullable sk _, O => Some (nullable, sk)
  | Fields_cons _ _ rest, S field => field_subkind_at rest field
  end.

(* A load with the field kind [Any_value], from a value of
   [block_subkind tag sks] at a position that [sks] describes, gives a value
   of kind [Value] and of what [sks] states of that field. *)
Definition load_of_block_subkind_statement : Prop :=
  ∀ (statics : static_env) (tag : Z) (sks : field_subkinds) (v : value)
    (field : nat) (ps : param_subkind),
    value_of_subkind statics (block_subkind tag sks) v = true ->
    field_subkind_at sks field = Some ps ->
    ∃ loaded : value,
      eval_block_load statics (Block_access_values None None Any_value)
        (Z.of_nat field) v
      = Some loaded
      ∧ kind_of_value loaded = Value
      ∧ value_at statics ps loaded = true.
