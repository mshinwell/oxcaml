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


(* Proofs of the statements of FlambdaEnvRelabelAliasSpec.v. Nothing here
   needs review.

   Each proof has the shape of its companion in FlambdaEnvRenameProofs.v.
   The functions of the aliases read, of the map from names to types,
   the binding times and the name modes only; so the map of the
   environment relabelled, whose types are relabelled too, may be
   replaced by the map whose keys only are relabelled, and the laws of
   FlambdaEnvAliasesRelabelAddProofs.v apply. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaNominalSpec
  FlambdaStaticNamesSpec FlambdaStaticNamesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaTypeRelabelMeaningProofs FlambdaTypeRelabelProofs
  FlambdaEnvAliasesRelabelSpec FlambdaEnvAliasesRelabelProofs
  FlambdaEnvRelabelSpec FlambdaEnvRelabelProofs
  FlambdaEnvAliasesRelabelAddSpec FlambdaEnvAliasesRelabelAddProofs
  FlambdaEnvRelabelAliasSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the functions of the aliases take of the environment relabelled     *)
(* ======================================================================== *)

(* The resolver of the environment relabelled is the resolver of the
   environment, relabelled. *)
Lemma resolver_of_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) :
  Typing_env.binding_time_resolver (relabel_typing_env r tenv) n
  = relabel_resolver r (Typing_env.binding_time_resolver tenv) n.
Proof.
  unfold relabel_resolver.
  rewrite <- (proj2 (relabel_name_inverse r n)) at 1.
  apply binding_time_resolver_relabel.
Qed.

(* The map from names to types of the environment relabelled gives each
   name the binding time and the name mode that the map of the
   environment, with its keys relabelled, gives it. *)
Lemma times_of_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) :
  option_map snd
    (Keyed.lookup name_eqb n
       (Typing_env.names_to_types (relabel_typing_env r tenv)))
  = option_map snd
      (Keyed.lookup name_eqb n
         (relabel_binding_times r (Typing_env.names_to_types tenv))).
Proof.
  rewrite names_to_types_relabelled.
  unfold relabel_binding_times, Keyed.map_bindings.
  induction (Typing_env.names_to_types tenv) as [ | [n' [ty bt]] bindings IH];
    simpl; [ reflexivity | ].
  destruct n' as [x | sym]; simpl;
    match goal with
    | |- context [name_eqb n ?n'] => destruct (name_eqb n n')
    end;
    first [ reflexivity | exact IH ].
Qed.

Lemma canonical_element_of_relabelled (r : static_renaming)
    (tenv : Typing_env.t) (simple : simple)
    (elt_name_mode min_name_mode : Name_mode.t) :
  Aliases.get_canonical_element_exn
    (Typing_env.binding_time_resolver (relabel_typing_env r tenv))
    (Typing_env.names_to_types (relabel_typing_env r tenv))
    (Typing_env.aliases (relabel_typing_env r tenv)) (relabel_simple r simple)
    elt_name_mode min_name_mode
    (Typing_env.min_binding_time (relabel_typing_env r tenv))
  = option_map (relabel_simple r)
      (Aliases.get_canonical_element_exn
         (Typing_env.binding_time_resolver tenv)
         (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) simple
         elt_name_mode min_name_mode (Typing_env.min_binding_time tenv)).
Proof.
  rewrite
    (get_canonical_element_exn_alike_here _
       (relabel_resolver r (Typing_env.binding_time_resolver tenv)) _
       (relabel_binding_times r (Typing_env.names_to_types tenv))
       (resolver_of_relabelled r tenv) (times_of_relabelled r tenv)).
  rewrite aliases_relabel.
  exact
    (relabel_canonical_at_mode flambda_type r
       (Typing_env.binding_time_resolver tenv)
       (Typing_env.names_to_types tenv) (Typing_env.aliases tenv) simple
       elt_name_mode min_name_mode (Typing_env.min_binding_time tenv)).
Qed.

(* ======================================================================== *)
(* The type of a simple in a term                                           *)
(* ======================================================================== *)

Lemma relabel_type_type_for_const (r : static_renaming) (c : const) :
  relabel_type r (type_for_const c) = type_for_const c.
Proof.
  destruct c; cbn [type_for_const];
    try (unfold this_const; rewrite (proj1 (relabel_type_alias r));
         reflexivity);
    try reflexivity.
  match goal with
  | |- context [unknown ?k] => destruct k as [ | [] | | ]
  end;
    reflexivity.
Qed.

(* [Typing_env.find_with_binding_time_and_mode], at a name relabelled:
   the binding found, relabelled. *)
Lemma find_scoped_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (n : name) (kind : option flambda_kind) :
  Typing_env.find_with_binding_time_and_mode (relabel_typing_env r tenv)
    (relabel_name r n) kind
  = option_map (relabel_binding r)
      (Typing_env.find_with_binding_time_and_mode tenv n kind).
Proof.
  unfold Typing_env.find_with_binding_time_and_mode.
  rewrite find_unscoped_relabelled.
  destruct (Typing_env.find_with_binding_time_and_mode' tenv n kind)
    as [[ty binding_time] | ];
    reflexivity.
Qed.

(* The type that a simple has in a term, before its canonical element
   is asked for. *)
Lemma typed_simple_relabelled (r : static_renaming) (tenv : Typing_env.t)
    (simple : simple) :
  match relabel_simple r simple with
  | Const const =>
    Some (type_for_const const, Binding_time.With_name_mode.consts)
  | Var x =>
    Typing_env.find_with_binding_time_and_mode (relabel_typing_env r tenv)
      (Name_var x) None
  | Symbol s =>
    Typing_env.find_with_binding_time_and_mode (relabel_typing_env r tenv)
      (Name_symbol s) None
  end
  = option_map (relabel_binding r)
      match simple with
      | Const const =>
        Some (type_for_const const, Binding_time.With_name_mode.consts)
      | Var x =>
        Typing_env.find_with_binding_time_and_mode tenv (Name_var x) None
      | Symbol s =>
        Typing_env.find_with_binding_time_and_mode tenv (Name_symbol s) None
      end.
Proof.
  destruct simple as [x | sym | c]; cbn [relabel_simple].
  - exact (find_scoped_relabelled r tenv (Name_var x) None).
  - exact (find_scoped_relabelled r tenv (Name_symbol sym) None).
  - cbn [option_map]. unfold relabel_binding. cbn [fst snd].
    rewrite relabel_type_type_for_const. reflexivity.
Qed.

Theorem type_simple_in_term_exn_relabel :
  type_simple_in_term_exn_relabel_statement.
Proof.
  intros r tenv min_name_mode simple.
  unfold Typing_env.type_simple_in_term_exn.
  rewrite typed_simple_relabelled.
  destruct
    match simple with
    | Const const =>
      Some (type_for_const const, Binding_time.With_name_mode.consts)
    | Var x =>
      Typing_env.find_with_binding_time_and_mode tenv (Name_var x) None
    | Symbol s =>
      Typing_env.find_with_binding_time_and_mode tenv (Name_symbol s) None
    end
    as [[ty binding_time] | ];
    [ | reflexivity ].
  cbv beta iota. cbn [option_map]. unfold relabel_binding. cbn [fst snd].
  rewrite canonical_element_of_relabelled, kind_relabel_type.
  destruct
    (Aliases.get_canonical_element_exn _ _ _ simple _ _ _)
    as [alias | ];
    cbn [option_map fst snd]; [ | reflexivity ].
  rewrite (proj1 (relabel_type_alias r)). reflexivity.
Qed.

(* ======================================================================== *)
(* An alias                                                                 *)
(* ======================================================================== *)

Theorem aliases_add_relabelled : aliases_add_relabelled_statement.
Proof.
  intros r tenv canonical_element1 canonical_element2.
  unfold Typing_env.aliases_add.
  rewrite
    (add_alike_here _
       (relabel_resolver r (Typing_env.binding_time_resolver tenv)) _
       (relabel_binding_times r (Typing_env.names_to_types tenv))
       (resolver_of_relabelled r tenv) (times_of_relabelled r tenv)).
  rewrite aliases_relabel, (relabel_add flambda_type).
  destruct
    (Aliases.add (Typing_env.binding_time_resolver tenv)
       (Typing_env.names_to_types tenv) (Typing_env.aliases tenv)
       canonical_element1 canonical_element2)
    as [[result | ] | ];
    reflexivity.
Qed.

Theorem add_alias_relabelled : add_alias_relabelled_statement.
Proof.
  intros r tenv canonical_element1 canonical_element2.
  unfold Typing_env.add_alias. rewrite aliases_add_relabelled.
  destruct (Typing_env.aliases_add tenv canonical_element1 canonical_element2)
    as [[result | ] | ];
    reflexivity.
Qed.
