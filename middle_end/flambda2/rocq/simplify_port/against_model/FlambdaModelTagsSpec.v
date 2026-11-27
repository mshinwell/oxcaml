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

(* The names of which a type records a tag, and the valuations in which
   those names hold no immediate.

   THIS FILE NAMES THE MODEL ONLY. It holds definitions only: one
   recursion over a type and three definitions made of it. They are to
   be reviewed.

   What they are for. Where a naked immediate is the result of the
   relation [Get_tag] on a name, and is met with numbers, the
   compiler's meet gives the name a type of blocks. The model's
   meaning of the relation holds of an immediate too
   ([relation_holds], FlambdaTypeMeaningSpec.v), so that answer is
   false of a valuation in which the name holds an immediate
   (FlambdaMeetChoicesSpec.v, the first place). It is true of every
   other value that the relation holds of
   ([relation_get_tag_statement], FlambdaTypeMeaningSpec.v). So a
   claim about the compiler's meet is made of the valuations in which
   NO NAME UNDER A [Get_tag] RELATION HOLDS AN IMMEDIATE
   ([tags_of_blocks]). The relation may be anywhere in a type: at its
   top, in the immediates of a variant, in a field, in an extension;
   the meet reaches each. So the names are collected at every depth
   ([tag_names]).

   Nothing is asked of the variable that holds the tag of a variant
   (the [get_tag] of a [Variant]): it holds a naked immediate, and the
   meet of two variants reads it only where the value is a block.

   A machine that has run [Get_tag] on a name has a block there: the
   primitive has a value on no immediate. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv.
Import ListNotations.

(* ======================================================================== *)
(* The names of the relations of a type                                     *)
(* ======================================================================== *)

(* The names that a type has in the relations of which a naked
   immediate in it is the result, at any depth; [of_relations] says
   which names of one list of relations are taken. The recursion is
   that of [free_variables] (FlambdaTypeGrammar.v). *)
Section Names_in.

Variable of_relations : list (Relation.t * name) -> list name.

Definition names_of_descr {head : Type} (names_of_head : head -> list name)
    (ty : type_descr head) : list name :=
  match ty with
  | Ok (No_alias head) => names_of_head head
  | Ok (Equals _) | Unknown | Bottom => []
  end.

(* The two arguments stand for the functions being defined below. *)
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

(* The names under a [Get_tag] relation in a type, at any depth. *)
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
(* The valuations in which a tag is the tag of no immediate                 *)
(* ======================================================================== *)

(* No name under a [Get_tag] relation in the type holds an immediate.
   Nothing is asked of a name that has no value. *)
Definition type_tags_of_blocks (valuation : env) (t : flambda_type) : Prop :=
  ∀ (x : name) (w : value),
    x ∈ tag_names t -> value_of_name valuation x = Some w -> ~ is_immediate w.

(* The same of every type that the environment has for a name. *)
Definition tags_of_blocks (valuation : env) (tenv : Typing_env.t) : Prop :=
  ∀ (n : name) (ty : flambda_type) (mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    type_tags_of_blocks valuation ty.
