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



(* What the functions that make up the meet keep, one function at a time.

   This file is to be reviewed: the statements, which are about the
   functions of FlambdaMeet.v. The contract of the whole meet is in
   FlambdaMeetSpec.v; it is to be proved from statements of this kind,
   and the join of types uses some of these functions too. The proofs
   are in FlambdaMeetStepsProofs.v, which needs no review.

   The meet of two types is made of the meets of their parts.
   [meet_call_ok] says what one call of the meet of a part must keep: the
   environment and the part answered fit, and a value of which both inputs
   are true is not lost. [part_meet_ok] asks this of every call that
   answers, on an environment and inputs that fit. The statements:
   - [reduce_head_of_kind_naked_immediate_sound_statement]: reducing the
     relations of a head of naked immediates loses no value;
   - [map_result_ok_statement], [meet_unknown_ok_statement],
     [combine_results2_ok_statement] and
     [meet_or_unknown_or_bottom_ok_statement]: each of these ways of
     building the meet of a part from other meets keeps [meet_call_ok]
     or [part_meet_ok];
   - [meet_mapping_ok_statement]: what the meet of two products,
     component by component, answers;
   - [set_meet_cases_statement]: [set_meet] answers what both sets have;
   - [naked_number_meet_ok_statement]: the meet of two heads of naked
     numbers is right.
   The README.md of middle_end/flambda2/rocq/ explains the terms
   satisfies, contract and valid static environment. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The relations of a naked immediate, reduced                              *)
(* ======================================================================== *)

(* [reduce_head_of_kind_naked_immediate] loses no value: under a valuation
   that strictly satisfies the environment, a value that satisfies the head
   satisfies the head answered, which is not bottom. *)
Definition reduce_head_of_kind_naked_immediate_sound_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (head : head_of_kind_naked_immediate) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    head_of_kind_naked_immediate_satisfied statics valuation v head ->
    ∃ head' : head_of_kind_naked_immediate,
      reduce_head_of_kind_naked_immediate tenv head = Or_bottom.Ok head'
      ∧ head_of_kind_naked_immediate_satisfied statics valuation v head'.

(* ======================================================================== *)
(* The meet of a part of a type                                             *)
(* ======================================================================== *)

(* The meet of two types is made of the meets of their parts: sets of
   numbers, products of types, the cases of a row-like structure, and so
   on. A call that answers [Meet_result.Ok] gives one of its inputs or a
   new part, with the environment extended. This section says what it is
   for such a meet, on parts of any type [A], to be right, on the model of
   [meet_expanded_head_keeps] and [meet_expanded_head_sound]
   (FlambdaMeetSpec.v). The predicates [fits] and [satisfied] say what it
   is for a part to fit an environment and to be true of the value in hand
   under a valuation. *)

Section Part.

Context {A : Type}.

Variable fits : Typing_env.t -> A -> Prop.
Variable satisfied : static_env -> env -> A -> Prop.

(* If a part fits an environment, it fits every extension of that
   environment. If it fits [tenv] and is true under a valuation, it is true
   under any valuation that agrees with that one on the variables of [tenv]. *)
Definition part_stable : Prop :=
  (∀ (menv menv' : Meet_env.t) (a : A),
     meet_env_extends menv menv' ->
     fits (Meet_env.typing_env menv) a ->
     fits (Meet_env.typing_env menv') a)
  ∧ (∀ (statics : static_env) (tenv : Typing_env.t)
       (valuation valuation' : env) (a : A),
       fits tenv a ->
       extended_from tenv valuation valuation' ->
       satisfied statics valuation a ->
       satisfied statics valuation' a).

(* One call of the meet of a part keeps the environment and the part
   answered fitting, and, under a valid static environment and a valuation
   that strictly satisfies the environment and satisfies both inputs, loses
   no value. *)
Definition meet_call_ok (menv : Meet_env.t) (a1 a2 : A)
    (result : Meet_result.t A) : Prop :=
  let tenv := Meet_env.typing_env menv in
  (∀ (r : meet_return_value A) (menv' : Meet_env.t),
     result = Meet_result.Ok r menv' ->
     meet_env_extends menv menv'
     ∧ typing_env_fits (Meet_env.typing_env menv')
     ∧ fits (Meet_env.typing_env menv') (extract_value r a1 a2)
     ∧ new_names_avoided menv menv')
  ∧ ∀ (statics : static_env) (valuation : env),
      statics_valid statics ->
      typing_env_satisfied_strictly statics valuation tenv ->
      satisfied statics valuation a1 ->
      satisfied statics valuation a2 ->
      ∃ (r : meet_return_value A) (menv' : Meet_env.t) (valuation' : env),
        result = Meet_result.Ok r menv'
        ∧ extended_from tenv valuation valuation'
        ∧ typing_env_satisfied_strictly statics valuation'
            (Meet_env.typing_env menv')
        ∧ satisfied statics valuation' (extract_value r a1 a2)
        ∧ keeps_equations_valued tenv (Meet_env.typing_env menv') valuation
            valuation'.

(* [meet_call_ok] holds of every call that answers, on an environment and
   inputs that fit. [None] is a fatal error of the compiler, a lack of
   fuel, or a recursion of [Meet_env] out of turns (FlambdaMeetEnv.v). *)
Definition part_meet_ok
    (meet : Meet_env.t -> A -> A -> option (Meet_result.t A)) : Prop :=
  ∀ (menv : Meet_env.t) (a1 a2 : A) (result : Meet_result.t A),
    typing_env_fits (Meet_env.typing_env menv) ->
    fits (Meet_env.typing_env menv) a1 ->
    fits (Meet_env.typing_env menv) a2 ->
    meet menv a1 a2 = Some result ->
    meet_call_ok menv a1 a2 result.

End Part.

(* A part that may be unknown fits, and is true, when it is unknown or when
   what is known fits and is true. *)
Definition or_unknown_fits {A : Type} (fits : Typing_env.t -> A -> Prop)
    (tenv : Typing_env.t) (x : Or_unknown.t A) : Prop :=
  match x with
  | Or_unknown.Unknown => True
  | Or_unknown.Known a => fits tenv a
  end.

Definition or_unknown_satisfied {A : Type}
    (satisfied : static_env -> env -> A -> Prop) (statics : static_env)
    (valuation : env) (x : Or_unknown.t A) : Prop :=
  match x with
  | Or_unknown.Unknown => True
  | Or_unknown.Known a => satisfied statics valuation a
  end.

(* [map_result f] makes an answer of a meet of parts into an answer of the
   meet of their images by [f]. The theorem assumes that [f] maps parts that
   fit to parts that fit, and that an image is true exactly when its part is. *)
Definition map_result_ok_statement : Prop :=
  ∀ (A B : Type)
    (fits_a : Typing_env.t -> A -> Prop)
    (satisfied_a : static_env -> env -> A -> Prop)
    (fits_b : Typing_env.t -> B -> Prop)
    (satisfied_b : static_env -> env -> B -> Prop) (f : A -> B)
    (menv : Meet_env.t) (a1 a2 : A) (result : Meet_result.t A),
    (∀ (tenv : Typing_env.t) (a : A), fits_a tenv a -> fits_b tenv (f a)) ->
    (∀ (statics : static_env) (valuation : env) (a : A),
       satisfied_b statics valuation (f a) <-> satisfied_a statics valuation a)
    ->
    meet_call_ok fits_a satisfied_a menv a1 a2 result ->
    meet_call_ok fits_b satisfied_b menv (f a1) (f a2)
      (map_result f result).

(* [meet_unknown] keeps [part_meet_ok], given that a part that
   [contents_is_bottom] says is bottom is true of nothing. *)
Definition meet_unknown_ok_statement : Prop :=
  ∀ (A : Type)
    (fits : Typing_env.t -> A -> Prop)
    (satisfied : static_env -> env -> A -> Prop)
    (meet_contents : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (contents_is_bottom : A -> bool),
    (∀ (statics : static_env) (valuation : env) (a : A),
       contents_is_bottom a = true -> ~ satisfied statics valuation a) ->
    part_meet_ok fits satisfied meet_contents ->
    part_meet_ok (or_unknown_fits fits)
      (or_unknown_satisfied satisfied)
      (meet_unknown meet_contents contents_is_bottom).

(* [combine_results2] meets two pairs of parts, part by part, one after
   the other. The theorem assumes that [rebuild] makes of two parts that
   fit a thing that fits, true exactly when both parts are. *)
Definition combine_results2_ok_statement : Prop :=
  ∀ (A B C : Type)
    (fits_a : Typing_env.t -> A -> Prop)
    (satisfied_a : static_env -> env -> A -> Prop)
    (fits_b : Typing_env.t -> B -> Prop)
    (satisfied_b : static_env -> env -> B -> Prop)
    (fits_c : Typing_env.t -> C -> Prop)
    (satisfied_c : static_env -> env -> C -> Prop)
    (meet_a : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (meet_b : Meet_env.t -> B -> B -> option (Meet_result.t B))
    (rebuild : A -> B -> C) (menv : Meet_env.t) (left_a right_a : A)
    (left_b right_b : B) (result : Meet_result.t C),
    let tenv := Meet_env.typing_env menv in
    part_stable fits_a satisfied_a ->
    part_stable fits_b satisfied_b ->
    part_meet_ok fits_a satisfied_a meet_a ->
    part_meet_ok fits_b satisfied_b meet_b ->
    (∀ (tenv : Typing_env.t) (a : A) (b : B),
       fits_a tenv a -> fits_b tenv b -> fits_c tenv (rebuild a b)) ->
    (∀ (statics : static_env) (valuation : env) (a : A) (b : B),
       satisfied_c statics valuation (rebuild a b)
       <-> satisfied_a statics valuation a ∧ satisfied_b statics valuation b)
    ->
    typing_env_fits tenv ->
    fits_a tenv left_a ->
    fits_a tenv right_a ->
    fits_b tenv left_b ->
    fits_b tenv right_b ->
    combine_results2 menv meet_a meet_b left_a right_a left_b right_b rebuild
    = Some result ->
    meet_call_ok fits_c satisfied_c menv
      (rebuild left_a left_b) (rebuild right_a right_b) result.

(* [meet_or_unknown_or_bottom] meets two inputs that may be unknown or
   bottom, by [meet_elt] where both are known; [inj] maps an input to the
   type [B] of the answer. The theorem assumes [inj Bottom] true of nothing. *)
Definition meet_or_unknown_or_bottom_ok_statement : Prop :=
  ∀ (A B : Type)
    (fits : Typing_env.t -> B -> Prop)
    (satisfied : static_env -> env -> B -> Prop)
    (inj : or_unknown_or_bottom A -> B)
    (meet_elt : Meet_env.t -> A -> A -> option (Meet_result.t B))
    (menv : Meet_env.t) (input1 input2 : or_unknown_or_bottom A)
    (result : Meet_result.t B),
    let tenv := Meet_env.typing_env menv in
    (∀ (a1 a2 : A) (result : Meet_result.t B),
       fits tenv (inj (Ok a1)) ->
       fits tenv (inj (Ok a2)) ->
       meet_elt menv a1 a2 = Some result ->
       meet_call_ok fits satisfied menv (inj (Ok a1))
         (inj (Ok a2)) result) ->
    (∀ (statics : static_env) (valuation : env),
       ~ satisfied statics valuation (inj Bottom)) ->
    typing_env_fits tenv ->
    fits tenv (inj input1) ->
    fits tenv (inj input2) ->
    meet_or_unknown_or_bottom meet_elt menv input1 input2 = Some result ->
    meet_call_ok fits satisfied menv (inj input1)
      (inj input2) result.

(* ======================================================================== *)
(* Products                                                                 *)
(* ======================================================================== *)

(* [meet_mapping] meets two products component by component. The theorem
   assumes that [fold2] goes through [keys] in order. A new product answered
   is [rebuild] of one component per key, in reverse order. *)
Definition meet_mapping_ok_statement : Prop :=
  ∀ (K A M : Type)
    (fits : Typing_env.t -> A -> Prop)
    (satisfied : K -> static_env -> env -> A -> Prop)
    (meet_data : Meet_env.t -> A -> A -> option (Meet_result.t A))
    (fold2 :
      (K -> option A -> option A -> mapping_state K A -> mapping_state K A) ->
      M -> M -> mapping_state K A -> mapping_state K A)
    (keys : list K) (get_left get_right : K -> option A) (menv : Meet_env.t)
    (left right : M) (rebuild : list (K * A) -> M)
    (result : Meet_result.t M),
    let tenv := Meet_env.typing_env menv in
    (∀ (f :
          K -> option A -> option A -> mapping_state K A ->
          mapping_state K A)
       (init : mapping_state K A),
       fold2 f left right init
       = List.fold_left
           (fun state key => f key (get_left key) (get_right key) state)
           keys init) ->
    (∀ key : K, part_stable fits (satisfied key)) ->
    (∀ key : K,
       part_meet_ok fits (satisfied key) meet_data) ->
    typing_env_fits tenv ->
    (∀ (key : K) (a : A), get_left key = Some a -> fits tenv a) ->
    (∀ (key : K) (a : A), get_right key = Some a -> fits tenv a) ->
    meet_mapping meet_data fold2 menv left right rebuild = Some result ->
    (∀ (r : meet_return_value M) (menv' : Meet_env.t),
       result = Meet_result.Ok r menv' ->
       meet_env_extends menv menv'
       ∧ typing_env_fits (Meet_env.typing_env menv')
       ∧ new_names_avoided menv menv'
       ∧ ∀ m : M,
           r = New_result m ->
           ∃ l : list (K * A),
             m = rebuild l
             ∧ map fst l = rev keys
             ∧ ∀ (key : K) (a : A),
                 (key, a) ∈ l -> fits (Meet_env.typing_env menv') a)
    ∧ ∀ (statics : static_env) (valuation : env),
        statics_valid statics ->
        typing_env_satisfied_strictly statics valuation tenv ->
        (∀ (key : K) (a : A),
           get_left key = Some a -> satisfied key statics valuation a) ->
        (∀ (key : K) (a : A),
           get_right key = Some a -> satisfied key statics valuation a) ->
        ∃ (r : meet_return_value M) (menv' : Meet_env.t) (valuation' : env),
          result = Meet_result.Ok r menv'
          ∧ extended_from tenv valuation valuation'
          ∧ typing_env_satisfied_strictly statics valuation'
              (Meet_env.typing_env menv')
          ∧ keeps_equations_valued tenv (Meet_env.typing_env menv') valuation
              valuation'
          ∧ ∀ m : M,
              r = New_result m ->
              ∃ l : list (K * A),
                m = rebuild l
                ∧ map fst l = rev keys
                ∧ ∀ (key : K) (a : A),
                    (key, a) ∈ l ->
                    fits (Meet_env.typing_env menv') a
                    ∧ satisfied key statics valuation' a.

(* ======================================================================== *)
(* Sets                                                                     *)
(* ======================================================================== *)

(* If [eqb] decides equality, [set_meet] answers bottom only for disjoint
   sets, and otherwise, in the environment given, their intersection, not
   empty if neither input is. An empty input is answered as it is. *)
Definition set_meet_cases_statement : Prop :=
  ∀ (K B : Type) (eqb : K -> K -> bool) (of_set : list K -> B)
    (env : Meet_env.t) (s1 s2 : list K),
    decides_equality eqb ->
    match set_meet eqb of_set env s1 s2 with
    | Meet_result.Bottom _ => ∀ key : K, ~ (key ∈ s1 ∧ key ∈ s2)
    | Meet_result.Ok r env' =>
      env' = env
      ∧ ∃ s : list K,
          extract_value r (of_set s1) (of_set s2) = of_set s
          ∧ (∀ key : K, key ∈ s <-> key ∈ s1 ∧ key ∈ s2)
          ∧ (s1 <> [] -> s2 <> [] -> s <> [])
    end.

(* The meet of two heads of naked numbers of a kind other than the
   immediates has [part_meet_ok]. Such a head is a set of numbers, and it
   fits if it is not empty. *)
Definition naked_number_meet_ok_statement : Prop :=
  ∀ (k : naked_number_kind) (v : value),
    part_meet_ok
      (fun (_ : Typing_env.t) (numbers : list Z) => numbers <> [])
      (fun (_ : static_env) (_ : env) (numbers : list Z) =>
         naked_numbers_satisfied k v numbers)
      (fun (env : Meet_env.t) (t1 t2 : list Z) =>
         Some (meet_head_of_kind_naked_number env t1 t2)).
