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


(* Examples of when a machine environment satisfies a typing environment.

   This file is to be reviewed with FlambdaTypingEnvSpec.v. The examples
   show that what that file states does not hold vacuously, and what it
   says of a name that has no value at run time, a variable that stands
   for nothing in a run, a symbol, code and poison. The examples
   distinguish strict satisfaction from satisfaction with the poison
   exemption. Some fail even with that exemption. The README.md of
   middle_end/flambda2/rocq/ explains the terms valuation and satisfies.

   The first example is the environment that Simplify has built when it
   reaches the last line of

     let x = p in
     let c = <closure of code f, whose value slot w holds x> in
     let y = <the value slot w of c> in
     apply_cont k y

   where [p] is a parameter known to be the tagged immediate 7 or 8. It
   is built with the functions of FlambdaTypingEnv.v, called as the
   compiler calls them: [x] and [y] get the alias type [= p], and the
   type of [c] has [p] in place of [x]. So the last line becomes
   [apply_cont k p]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* What Simplify builds for a small term                                    *)
(* ======================================================================== *)

Definition example_p : variable := 1%positive.
Definition example_x : variable := 2%positive.
Definition example_c : variable := 3%positive.
Definition example_y : variable := 4%positive.
Definition example_f : code_id := 1%positive.
Definition example_w : value_slot := 1%positive.

(* What [Meet_env.add_equation] does when it gives the alias type [= s]
   to a variable just defined: [Typing_env.add_alias] records the two as
   equal, and the one that is no longer canonical gets the alias type of
   the other ([Meet_env.record_demotion]). Both must be canonical. *)
Definition add_alias_of_new_variable (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) (s : simple) : option Typing_env.t :=
  match Typing_env.add_alias tenv (Var x) s with
  | Some (Ok result) =>
    Some
      (Typing_env.replace_equation (Typing_env.add_alias_result_t result)
         (Typing_env.demoted_name result)
         (alias_type_of kind (Typing_env.canonical_element result)))
  | Some Unknown | Some Bottom | None => None
  end.

(* The type that Simplify gives [c] ([Simplify_set_of_closures]): the
   closure at the one function slot of a set with only that function, of
   code [f], whose value slot [w] holds [p]. *)
Definition example_closure_type : flambda_type :=
  exactly_this_closure unnamed_function_slot
    [(unnamed_function_slot, Or_unknown.Known (Function_type example_f))]
    [(unnamed_function_slot, alias_type_of Value (Var example_c))]
    [(example_w, alias_type_of Value (Var example_p))]
    Alloc_mode.Heap_or_local.

Definition example_env : option Typing_env.t :=
  let tenv := Typing_env.create in
  let tenv :=
    Typing_env.add_variable_definition tenv example_p Value Name_mode.normal
  in
  let tenv :=
    Typing_env.replace_equation tenv (Name_var example_p)
      (these_tagged_immediates [7; 8])
  in
  let tenv :=
    Typing_env.add_variable_definition tenv example_x Value Name_mode.normal
  in
  let* tenv :=
    add_alias_of_new_variable tenv example_x Value (Var example_p)
  in
  let tenv :=
    Typing_env.add_variable_definition tenv example_c Value Name_mode.normal
  in
  let tenv :=
    Typing_env.replace_equation tenv (Name_var example_c)
      example_closure_type
  in
  let tenv :=
    Typing_env.add_variable_definition tenv example_y Value Name_mode.normal
  in
  add_alias_of_new_variable tenv example_y Value (Var example_p).

(* The variables of the machine at the last line, where [p] holds [vp]
   and [y] holds [vy]. *)
Definition example_vars (vp vy : value) : env :=
  [(example_y, vy);
   (example_c, Value_closure example_f [(example_w, vp)]);
   (example_x, vp);
   (example_p, vp)].

Definition tagged (i : Z) : value := Value_const (Tagged_immediate i).

(* The construction of [example_env] succeeds. *)
Definition example_env_built_statement : Prop :=
  ∃ tenv : Typing_env.t, example_env = Some tenv.

(* The environment is satisfied strictly by the machine at the last
   line where [p] holds 7, with an empty static environment: the code
   [f] of the closure is not bound there, and nothing is asked of it. *)
Definition example_env_satisfied_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    env_satisfies_strictly tenv empty_static_env
      (example_vars (tagged 7) (tagged 7)).

(* It is not satisfied where [p] holds 9, which does not have its
   type. *)
Definition example_env_wrong_type_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    ~ env_satisfies tenv empty_static_env
        (example_vars (tagged 9) (tagged 9)).

(* Nor is it satisfied where [p] holds 7 and [y] holds 8: the type of
   [y] is the alias type of [p], and the aliases say that the two are
   equal. *)
Definition example_env_wrong_alias_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    ~ env_satisfies tenv empty_static_env
        (example_vars (tagged 7) (tagged 8)).

(* Nor is it satisfied where only [p] has a value: the machine must bind
   every variable that may occur in terms. *)
Definition example_env_unbound_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    ~ env_satisfies tenv empty_static_env [(example_p, tagged 7)].

(* The canonical element of [y] is [p], and the type of [y] is the alias
   type of [p], so Simplify writes [p] for [y]. *)
Definition example_env_canonical_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal)
      (Var example_y)
    = Some (Some (alias_type_of Value (Var example_p), Var example_p)).

(* Poison, which a parameter for a field of an inactive variant case can
   hold. Where [p], [x] and [y] hold poison of kind [Value], and [c] holds
   it in slot [w], the environment is satisfied with the names that hold
   poison exempt: of their types only the kind is asked. *)
Definition poison (k : flambda_kind) : value := Value_const (Poison k).

Definition example_env_poison_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    env_satisfies tenv empty_static_env
      (example_vars (poison Value) (poison Value)).

(* It is not satisfied strictly there. *)
Definition example_env_poison_not_strictly_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    ~ env_satisfies_strictly tenv empty_static_env
        (example_vars (poison Value) (poison Value)).

(* There poison has the alias type of [p] but not the type that the
   environment finds for [p]. So an alias type of a name that is exempt
   may not be replaced by the type of the name. *)
Definition example_env_poison_alias_type_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    type_satisfied empty_static_env
      (example_vars (poison Value) (poison Value)) (poison Value)
      (alias_type_of Value (Var example_p))
    ∧ Typing_env.find tenv (Name_var example_p) None
      = Some (these_tagged_immediates [7; 8])
    ∧ ~ type_satisfied empty_static_env
          (example_vars (poison Value) (poison Value)) (poison Value)
          (these_tagged_immediates [7; 8]).

(* A relation on a name that holds poison. When a field [p] of an inactive
   variant case is itself unboxed, unboxing passes poison for [p] and 0
   for [i], the parameter for [Is_int] of [p], whose type is that
   relation. *)
Definition example_i : variable := 8%positive.

Definition example_relation_env : Typing_env.t :=
  let tenv := Typing_env.create in
  let tenv :=
    Typing_env.add_variable_definition tenv example_p Value Name_mode.normal
  in
  let tenv :=
    Typing_env.add_variable_definition tenv example_i
      (Naked_number Kind_naked_immediate) Name_mode.normal
  in
  Typing_env.replace_equation tenv (Name_var example_i)
    (is_int_for_scrutinee (Name_var example_p)).

(* The environment is satisfied strictly where [p] holds an immediate
   and [i] holds 1. *)
Definition example_relation_env_immediate_statement : Prop :=
  env_satisfies_strictly example_relation_env empty_static_env
    [(example_i, Value_const (Naked_immediate 1)); (example_p, tagged 5)].

(* Where [p] holds poison and [i] holds 0, it is satisfied with poison
   exempt: [p] holds poison, and [i] is exempt because its type is an
   [Is_int] relation on [p]. *)
Definition example_relation_env_poison_statement : Prop :=
  env_satisfies example_relation_env empty_static_env
    [(example_i, Value_const (Naked_immediate 0)); (example_p, poison Value)].

(* [example_env] is not satisfied where [p] holds poison and [y], an
   alias of [p], holds 7: the aliases must hold, poison or not. *)
Definition example_env_poison_alias_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_env = Some tenv ->
    ~ env_satisfies tenv empty_static_env
        (example_vars (poison Value) (tagged 7)).

(* Nor is it satisfied where [p] holds poison of a kind other than its
   own. *)
Definition example_env_poison_kind_statement : Prop :=
  ∀ (tenv : Typing_env.t) (v : value),
    example_env = Some tenv ->
    v = poison (Naked_number Kind_naked_immediate) ->
    ~ env_satisfies tenv empty_static_env (example_vars v v).

(* ======================================================================== *)
(* A name that has no value at run time                                     *)
(* ======================================================================== *)

(* The environment in which the body of [f] is simplified:
   [Typing_env.closure_env] of [example_env], which puts its variables out
   of scope in terms, with the closure called defined as an alias of [c]. *)
Definition example_my_closure : variable := 5%positive.

Definition example_body_env : option Typing_env.t :=
  let* tenv := example_env in
  let tenv := Typing_env.closure_env tenv in
  let tenv :=
    Typing_env.add_variable_definition tenv example_my_closure Value
      Name_mode.normal
  in
  add_alias_of_new_variable tenv example_my_closure Value (Var example_c).

(* In the body the machine binds the closure called and no other
   variable: [p], [x], [c] and [y] have no value there. *)
Definition example_body_vars (v : value) : env :=
  [(example_my_closure, Value_closure example_f [(example_w, v)])].

Definition example_body_env_built_statement : Prop :=
  ∃ tenv : Typing_env.t, example_body_env = Some tenv.

(* [p] is bound in the environment but may not occur in a term; the
   closure called may. *)
Definition example_body_env_scope_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_body_env = Some tenv ->
    Typing_env.mem None tenv (Name_var example_p) = true
    ∧ ~ in_scope_in_terms tenv example_p
    ∧ in_scope_in_terms tenv example_my_closure.

(* The environment is satisfied strictly where the value slot of the
   closure called holds 7: the valuation gives [p] that value. *)
Definition example_body_env_satisfied_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_body_env = Some tenv ->
    env_satisfies_strictly tenv empty_static_env
      (example_body_vars (tagged 7)).

(* It is not satisfied where the slot holds 9: [p] would have to be 9,
   as the slot is, and its type says 7 or 8. So what is known of a
   variable out of scope constrains the values in scope. *)
Definition example_body_env_wrong_slot_statement : Prop :=
  ∀ tenv : Typing_env.t,
    example_body_env = Some tenv ->
    ~ env_satisfies tenv empty_static_env (example_body_vars (tagged 9)).

(* ======================================================================== *)
(* A variable that stands for nothing in a run                              *)
(* ======================================================================== *)

(* The handler of a continuation with parameter [q]: one use passes the
   immediate 0, the other a block of tag 0 whose field is a variable known
   there to be the tagged immediate 4 or 5. The join brings that variable
   in as [e], in types only, and gives [q] the type "the immediate 0, or a
   block of tag 0 whose field is [e]". *)
Definition example_q : variable := 6%positive.
Definition example_e : variable := 7%positive.

Definition example_join_type : flambda_type :=
  create_variant false
    (Or_unknown.Known (these_naked_immediates [0]))
    (Or_unknown.Known
       (row_like_for_blocks_create_exactly 0 1 (Scannable Value_only)
          [alias_type_of Value (Var example_e)] Alloc_mode.Heap))
    No_extensions.

Definition example_join_env : Typing_env.t :=
  let tenv := Typing_env.create in
  let tenv :=
    Typing_env.add_variable_definition tenv example_q Value Name_mode.normal
  in
  let tenv :=
    Typing_env.add_variable_definition tenv example_e Value
      Name_mode.in_types
  in
  let tenv :=
    Typing_env.replace_equation tenv (Name_var example_e)
      (these_tagged_immediates [4; 5])
  in
  Typing_env.replace_equation tenv (Name_var example_q) example_join_type.

(* In a run that comes through the first use, [q] holds 0 and [e]
   stands for nothing: the environment is satisfied strictly by the
   valuation that gives [e] no value. *)
Definition example_join_env_immediate_statement : Prop :=
  env_satisfies_strictly example_join_env empty_static_env
    [(example_q, tagged 0)].

(* In a run that comes through the second, [q] holds a block whose
   field is 4, and the valuation gives [e] that value. *)
Definition example_join_env_block_statement : Prop :=
  env_satisfies_strictly example_join_env empty_static_env
    [(example_q, Value_block 0 [tagged 4])].

(* The environment is not satisfied where the field is 6: [e] would
   have to be 6, as the field is, and its type says 4 or 5. *)
Definition example_join_env_wrong_block_statement : Prop :=
  ~ env_satisfies example_join_env empty_static_env
      [(example_q, Value_block 0 [tagged 6])].

(* An environment that is not bottom, in which a variable that exists
   only in types has the type bottom. [Meet_env] makes such environments
   when told not to raise on bottom ([add_concrete_equation_on_canonical_name]);
   the binary join works in one. *)
Definition example_absent_env : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_variable_definition Typing_env.create example_e Value
       Name_mode.in_types)
    (Name_var example_e) (bottom Value).

(* It is satisfied strictly by exactly the valuations that give the
   variable no value. So a name whose type is bottom may just have no
   value; only for a name that has a value does the type bottom show that
   the program point is not reached. *)
Definition example_absent_env_satisfied_statement : Prop :=
  ∀ (statics : static_env) (valuation : env),
    typing_env_satisfied_strictly statics valuation example_absent_env
    <-> lookup example_e valuation = None.

(* ======================================================================== *)
(* A symbol                                                                 *)
(* ======================================================================== *)

Definition example_s : symbol := 1%positive.

(* A symbol that is defined and has no equation has the type of the
   values that are not null. A symbol is such a value whatever the
   static environment binds it to, or if it binds it to nothing. *)
Definition example_defined_symbol_statement : Prop :=
  ∀ (statics : static_env) (vars : env),
    env_satisfies_strictly
      (Typing_env.add_symbol_definition Typing_env.create example_s) statics
      vars.

(* The same symbol with the type of the blocks of tag 0 whose one field
   is the tagged immediate 1. *)
Definition example_symbol_env : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_symbol_definition Typing_env.create example_s)
    (Name_symbol example_s)
    (immutable_block false 0 (Scannable Value_only) Alloc_mode.Heap
       [these_tagged_immediates [1]]).

(* It is satisfied strictly where the static environment binds the
   symbol to such a block, and not satisfied where it does not bind
   it. *)
Definition example_symbol_env_satisfied_statement : Prop :=
  env_satisfies_strictly example_symbol_env
    (Static_env [] [(example_s, Static_block 0 [tagged 1])]) [].

Definition example_symbol_env_unbound_statement : Prop :=
  ∀ vars : env, ~ env_satisfies example_symbol_env empty_static_env vars.
