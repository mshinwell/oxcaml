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


(* Proofs of the statements of FlambdaReifyBlockSpec.v. Nothing here
   needs review.

   [Reify.reify] is unfolded and each test of its text is rewritten with
   the premise that decides it. A field that is lifted as a symbol or a
   constant is reified as that simple without a call of the test on
   variables, so the loop over the fields answers exactly the simples
   given, as many as the fields. The statement on the type of an
   immutable block follows from the general one: that type is not an
   alias, and its expansion is computed without the environment. The
   statement on [canonical_in_terms] unfolds both lookups, which take
   the same name mode for a variable and for a constant. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeAccessSpec FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaExpandHead FlambdaProvers
  FlambdaReify FlambdaReifyBlockSpec.
Import ListNotations.

(* ======================================================================== *)
(* The fields                                                               *)
(* ======================================================================== *)

(* The test of equality of kinds holds of a kind and itself. *)
Lemma kind_eqb_same (k : flambda_kind) : kind_eqb k k = true.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k) as [ _ | Hne ];
    [ reflexivity | contradiction Hne; reflexivity ].
Qed.

(* A field that is lifted as [s] is reified as [s], whatever the test on
   variables is. *)
Lemma reify_field_lifted (tenv : Typing_env.t)
    (var_allowed : Alloc_mode.t -> variable -> option bool)
    (alloc_mode : Alloc_mode.t) (field : flambda_type * flambda_kind)
    (s : simple) :
  field_is_symbol_or_constant_alias tenv field s ->
  Reify.reify_field tenv var_allowed alloc_mode field = Some (Some s).
Proof.
  intros [Hkind [[c [Halias Hcanonical]] Hsymbol_or_constant]].
  unfold Reify.reify_field, Provers.prove_equals_to_simple_of_kind.
  rewrite Hkind, kind_eqb_same. cbv beta iota. cbn [negb].
  unfold Provers.canonical_simple_of_alias.
  rewrite Halias, Hcanonical. cbv beta iota.
  destruct s as [ x | sym | const ];
    [ contradiction Hsymbol_or_constant | reflexivity | reflexivity ].
Qed.

(* Fields that are all lifted are reified as the simples given. *)
Lemma reify_fields_lifted (tenv : Typing_env.t)
    (var_allowed : Alloc_mode.t -> variable -> option bool)
    (alloc_mode : Alloc_mode.t)
    (fields : list (flambda_type * flambda_kind)) (simples : list simple) :
  Forall2 (field_is_symbol_or_constant_alias tenv) fields simples ->
  Reify.reify_fields tenv var_allowed alloc_mode fields = Some simples.
Proof.
  intros Hlifted.
  induction Hlifted as [ | field s fields simples Hfield _ IHfields ];
    [ reflexivity | ].
  simpl. rewrite (reify_field_lifted tenv var_allowed alloc_mode field s
                    Hfield), IHfields.
  reflexivity.
Qed.

(* [Reify.try_to_reify_fields] answers the simples of fields that are all
   lifted. *)
Lemma try_to_reify_fields_lifted (tenv : Typing_env.t)
    (var_allowed : Alloc_mode.t -> variable -> option bool)
    (alloc_mode : Alloc_mode.t)
    (fields : list (flambda_type * flambda_kind)) (simples : list simple) :
  Forall2 (field_is_symbol_or_constant_alias tenv) fields simples ->
  Reify.try_to_reify_fields tenv var_allowed alloc_mode fields
  = Some (Some simples).
Proof.
  intros Hlifted.
  unfold Reify.try_to_reify_fields.
  rewrite (reify_fields_lifted tenv var_allowed alloc_mode fields simples
             Hlifted).
  cbv beta iota.
  rewrite (Forall2_length Hlifted), Nat.eqb_refl. reflexivity.
Qed.

(* ======================================================================== *)
(* Where reification lifts a block                                          *)
(* ======================================================================== *)

(* The [match] of [Reify.reify] on the expanded type answers the
   immutable block, whatever the test on variables and the answer that
   it falls back on are. *)
Lemma reify_expanded_lifts_immutable_block
    (var_allowed : Alloc_mode.t -> variable -> option bool)
    (tenv : Typing_env.t) (try_canonical_simple : Reification_result.t)
    (t : flambda_type) (e : Expanded_type.t)
    (is_int get_tag : option variable) (immediates : flambda_type)
    (blocks : row_like_for_blocks) (extensions : variant_extensions)
    (is_unique : bool) (tag : Z) (shape : scannable_block_shape)
    (size : nat) (field_types : list flambda_type)
    (alloc_mode : Alloc_mode.t) (fields : list simple) :
  expand_head tenv t = Some e ->
  Expanded_type.descr e
  = Ok
      (Expanded_type.Head_value
         (Head_of_kind_value
            (Ok
               (Variant is_int (Or_unknown.Known immediates) get_tag
                  (Or_unknown.Known blocks) extensions is_unique))
            Not_null)) ->
  Provers.is_bottom tenv immediates = Some true ->
  row_like_for_blocks_get_singleton blocks
  = Some (tag, Scannable shape, size, field_types, alloc_mode) ->
  size = length field_types ->
  length (field_kinds (Scannable shape) (length field_types))
  = length field_types ->
  Provers.tag_is_scannable tag = true ->
  Forall2 (field_is_symbol_or_constant_alias tenv)
    (combine field_types
       (field_kinds (Scannable shape) (length field_types)))
    fields ->
  Reify.reify_expanded var_allowed tenv try_canonical_simple t
  = Some
      (Reification_result.Lift
         (To_lift.Immutable_block tag is_unique shape fields)).
Proof.
  intros Hexpand Hdescr Himmediates_bottom Hsingleton Hsize Hkinds_length
    Htag_scannable Hlifted.
  unfold Reify.reify_expanded, Provers.expand_head.
  rewrite Hexpand. cbv beta iota.
  unfold descr_oub_of_expanded. rewrite Hdescr. cbv beta iota.
  rewrite Himmediates_bottom, Hsingleton. cbv beta iota zeta.
  rewrite Hsize, Nat.eqb_refl. cbn [negb].
  rewrite Hkinds_length, Nat.eqb_refl. cbn [negb].
  rewrite Htag_scannable. cbn [negb].
  rewrite (try_to_reify_fields_lifted tenv var_allowed alloc_mode _ fields
             Hlifted).
  reflexivity.
Qed.

Theorem reify_lifts_immutable_block :
  reify_lifts_immutable_block_statement.
Proof.
  intros allowed_if_free_vars_defined_in var_is_defined_at_toplevel
    var_is_symbol_projection tenv t e is_int get_tag immediates blocks
    extensions is_unique tag shape size field_types alloc_mode fields
    Hcanonical_not_static Hexpand Hdescr Himmediates_bottom Hsingleton
    Hsize Hkinds_length Htag_scannable Hlifted.
  unfold Reify.reify. cbv zeta.
  destruct Hcanonical_not_static as [ Hno_canonical | [ x Hcanonical_var ] ];
    [ rewrite Hno_canonical | rewrite Hcanonical_var ];
    cbv beta iota;
    exact (reify_expanded_lifts_immutable_block _ tenv _ t e is_int get_tag
             immediates blocks extensions is_unique tag shape size
             field_types alloc_mode fields Hexpand Hdescr
             Himmediates_bottom Hsingleton Hsize Hkinds_length
             Htag_scannable Hlifted).
Qed.

(* ======================================================================== *)
(* At the type of an immutable block                                        *)
(* ======================================================================== *)

(* The blocks of one tag and of one known size are their own singleton. *)
Lemma get_singleton_create_exactly (tag : Z) (size : nat)
    (shape : block_shape) (maps_to : list flambda_type)
    (alloc_mode : Alloc_mode.t) :
  row_like_for_blocks_get_singleton
    (row_like_for_blocks_create_exactly tag size shape maps_to alloc_mode)
  = Some (tag, shape, size, maps_to, alloc_mode).
Proof.
  unfold row_like_for_blocks_get_singleton,
    row_like_for_blocks_create_exactly.
  cbn -[Z.eqb].
  unfold Keyed.get_singleton_binding, Keyed.compact, Keyed.tabulate,
    Keyed.domain.
  simpl.
  rewrite Z.eqb_refl. reflexivity.
Qed.

Theorem reify_lifts_immutable_block_type :
  reify_lifts_immutable_block_type_statement.
Proof.
  intros allowed_if_free_vars_defined_in var_is_defined_at_toplevel
    var_is_symbol_projection tenv is_unique tag shape alloc_mode
    field_types fields Hkinds_length Htag_scannable Hlifted.
  set (blocks :=
         row_like_for_blocks_create_exactly tag (length field_types)
           (Scannable shape) field_types alloc_mode).
  apply (reify_lifts_immutable_block allowed_if_free_vars_defined_in
           var_is_defined_at_toplevel var_is_symbol_projection tenv _
           (Expanded_type.create_value
              (Head_of_kind_value
                 (Ok
                    (Variant None
                       (Or_unknown.Known
                          (bottom (Naked_number Kind_naked_immediate)))
                       None (Or_unknown.Known blocks) No_extensions
                       is_unique))
                 Not_null))
           None None (bottom (Naked_number Kind_naked_immediate)) blocks
           No_extensions is_unique tag shape (length field_types)
           field_types alloc_mode fields);
    [ left; reflexivity | reflexivity | reflexivity | reflexivity
    | apply get_singleton_create_exactly | reflexivity
    | exact Hkinds_length | exact Htag_scannable | exact Hlifted ].
Qed.

(* ======================================================================== *)
(* The canonical element in terms                                           *)
(* ======================================================================== *)

Theorem canonical_in_terms_lookup_of_non_symbol :
  canonical_in_terms_lookup_of_non_symbol_statement.
Proof.
  intros tenv c s Hnot_symbol [ _ [ ty Hin_term ] ].
  unfold Typing_env.type_simple_in_term_exn in Hin_term.
  unfold Typing_env.get_canonical_simple_exn.
  destruct c as [ x | sym | const ].
  - (* A variable: both lookups take the name mode that the environment
       answers for it. *)
    cbn [Typing_env.binding_time_and_mode_of_simple
         Typing_env.binding_time_and_mode].
    unfold option_map.
    destruct (Typing_env.find_with_binding_time_and_mode tenv (Name_var x)
                None) as [ [ ty' binding_time_and_mode ] | ];
      [ | discriminate Hin_term ].
    cbv beta iota zeta in Hin_term |- *.
    destruct (Aliases.get_canonical_element_exn _ _ _ _ _ _ _)
      as [ alias | ];
      [ | discriminate Hin_term ].
    injection Hin_term as _ Halias. rewrite Halias. reflexivity.
  - exfalso. exact (Hnot_symbol sym eq_refl).
  - (* A constant: both lookups take the name mode of the constants. *)
    cbn [Typing_env.binding_time_and_mode_of_simple option_map].
    cbv beta iota zeta in Hin_term |- *.
    destruct (Aliases.get_canonical_element_exn _ _ _ _ _ _ _)
      as [ alias | ];
      [ | discriminate Hin_term ].
    injection Hin_term as _ Halias. rewrite Halias. reflexivity.
Qed.
