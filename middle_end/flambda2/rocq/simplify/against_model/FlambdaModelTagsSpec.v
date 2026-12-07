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

(* This file defines properties of the model about tags. [tag_names]
   gives the names on which a type records a [Get_tag] relation, at any
   depth; [tags_of_blocks] holds of a valuation in which no such name of a
   type of the typing environment holds an immediate.

   When the meet restricts the result of a recorded [Get_tag] relation to
   a set of numbers, the compiler gives the name a type of blocks with the
   tags in that set (the first choice in FlambdaMeetChoicesSpec.v). The
   model's [relation_holds] (FlambdaTypeMeaningSpec.v) admits an immediate
   for any result. A value that satisfies the relation and is not an
   immediate satisfies that type if the result is in the set
   ([relation_get_tag_statement]). So [meet_valued]
   (SimplifyTypingEnvContractsSpec.v) asks that no name under [Get_tag], in
   a type of the environment or in either operand, holds an immediate.
   Nothing is asked of the variable [get_tag] of a [Variant]: the meet of
   two variants uses it only where the value is a block. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv.
Import ListNotations.

(* ======================================================================== *)
(* The names of the relations of a type                                     *)
(* ======================================================================== *)

(* [names_in] visits the naked immediate types at every depth of a type
   and joins the lists that [of_relations] returns for their inverse
   relations. The recursion follows that of [free_variables]
   (FlambdaTypeGrammar.v). *)
Section Names_in.

Variable of_relations : list (Relation.t * name) -> list name.

Definition names_of_descr {head : Type} (names_of_head : head -> list name)
    (ty : type_descr head) : list name :=
  match ty with
  | Ok (No_alias head) => names_of_head head
  | Ok (Equals _) | Unknown | Bottom => []
  end.

(* The two arguments stand for [names_in] and [names_of_env_extension],
   defined below. *)
Definition names_of_block_case (names_in : flambda_type -> list name)
    (names_of_env_extension : env_extension -> list name)
    (case : row_like_block_case) : list name :=
  flat_map names_in (case_maps_to case)
  ++ names_of_env_extension (case_env_extension case).

Fixpoint names_in (t : flambda_type) : list name :=
  match t with
  | Type_value ty => names_of_descr names_of_head_of_kind_value ty
  | Type_naked_immediate ty =>
    names_of_descr (fun head => of_relations (inverse_relations head)) ty
  | Type_naked_number _ _ | Type_rec_info _ | Type_region _ => []
  end

with names_of_head_of_kind_value (head : head_of_kind_value) : list name :=
  match head with
  | Head_of_kind_value non_null _ =>
    match non_null with
    | Ok head => names_of_head_of_kind_value_non_null head
    | Unknown | Bottom => []
    end
  end

with names_of_head_of_kind_value_non_null
    (head : head_of_kind_value_non_null) : list name :=
  match head with
  | Variant _ immediates _ blocks extensions _ =>
    match immediates with
    | Or_unknown.Known ty => names_in ty
    | Or_unknown.Unknown => []
    end
    ++ match blocks with
       | Or_unknown.Known blocks => names_of_row_like_for_blocks blocks
       | Or_unknown.Unknown => []
       end
    ++ match extensions with
       | No_extensions => []
       | Ext when_immediate when_block =>
         names_of_env_extension when_immediate
         ++ names_of_env_extension when_block
       end
  | Mutable_block _ | String _ => []
  | Boxed_number _ contents _ => names_in contents
  | Closures by_function_slot _ =>
    names_of_row_like_for_closures by_function_slot
  end

with names_of_row_like_for_blocks (blocks : row_like_for_blocks)
    : list name :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    flat_map
      (fun case =>
         match snd case with
         | Or_unknown.Known case =>
           names_of_block_case names_in names_of_env_extension case
         | Or_unknown.Unknown => []
         end)
      known_tags
    ++ match other_tags with
       | Or_bottom.Ok case =>
         names_of_block_case names_in names_of_env_extension case
       | Or_bottom.Bottom => []
       end
  end

with names_of_row_like_for_closures (closures : row_like_for_closures)
    : list name :=
  match closures with
  | Row_like_for_closures known_closures =>
    flat_map
      (fun case =>
         names_of_closures_entry (case_maps_to (snd case))
         ++ names_of_env_extension (case_env_extension (snd case)))
      known_closures
  end

with names_of_closures_entry (entry : closures_entry) : list name :=
  match entry with
  | Closures_entry _ closure_types value_slot_types =>
    flat_map (fun binding => names_in (snd binding)) closure_types
    ++ flat_map (fun binding => names_in (snd binding)) value_slot_types
  end

with names_of_env_extension (extension : env_extension) : list name :=
  match extension with
  | Env_extension equations =>
    flat_map (fun binding => names_in (snd binding)) equations
  end.

End Names_in.

(* The names on which a type records a [Get_tag] relation, at any depth. *)
Definition tag_names (t : flambda_type) : list name :=
  names_in
    (flat_map
       (fun relation : Relation.t * name =>
          match fst relation with
          | Relation.Get_tag => [snd relation]
          | Relation.Is_null | Relation.Is_int => []
          end))
    t.

(* ======================================================================== *)
(* The valuations in which no name under [Get_tag] holds an immediate       *)
(* ======================================================================== *)

(* No name under a [Get_tag] relation of the type holds an immediate in
   the valuation. Nothing is asked of a name that has no value. *)
Definition type_tags_of_blocks (valuation : env) (t : flambda_type) : Prop :=
  ∀ (x : name) (w : value),
    x ∈ tag_names t -> value_of_name valuation x = Some w -> ~ is_immediate w.

(* [type_tags_of_blocks] holds of every type that [tenv] gives a name. *)
Definition tags_of_blocks (valuation : env) (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type) (mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    type_tags_of_blocks valuation ty.
