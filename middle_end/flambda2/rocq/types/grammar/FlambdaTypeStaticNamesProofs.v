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



(* Proofs of the statements of FlambdaTypeStaticNamesSpec.v. Nothing
   here needs review.

   The statements on symbols follow from [free_names_relabel_type] and
   [free_names_rename_type], since the symbols of a type are read off
   its free names. The other proofs are each one induction over the
   grammar of types ([types_induction]), with the shape of their
   companions for variables in FlambdaTypeRenameProofs.v; two
   renamings that relabel a type alike are those that agree on each
   name and each code id of a list. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeRenameSpec FlambdaTypeRenameProofs
  FlambdaTypeRelabelSpec FlambdaTypeRelabelProofs
  FlambdaTypeStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two functions that agree on a list                                       *)
(* ======================================================================== *)

Section Agree.

Context {A B : Type}.

(* [f] and [g] give the same result at each element of [l]. *)
Definition agree_on (f g : A -> B) (l : list A) : Prop :=
  ∀ a : A, a ∈ l -> f a = g a.

Lemma agree_on_app (f g : A -> B) (l l' : list A) :
  agree_on f g (l ++ l') -> agree_on f g l ∧ agree_on f g l'.
Proof.
  intros Hagree. split; intros a Hin; apply Hagree, in_or_app; auto.
Qed.

Lemma agree_on_cons (f g : A -> B) (a : A) (l : list A) :
  agree_on f g (a :: l) -> f a = g a ∧ agree_on f g l.
Proof.
  intros Hagree. split; [ apply Hagree; left; reflexivity | ].
  intros a' Hin. apply Hagree. right. exact Hin.
Qed.

Lemma agree_on_flat_map {C : Type} (f g : A -> B) (h : C -> list A)
    (l : list C) (c : C) :
  agree_on f g (flat_map h l) -> c ∈ l -> agree_on f g (h c).
Proof.
  intros Hagree Hin a Ha. apply Hagree, in_flat_map. exists c. auto.
Qed.

(* Two functions that map a list to the same list agree on it. *)
Lemma agree_on_of_map_eq (f g : A -> B) (l : list A) :
  map f l = map g l -> agree_on f g l.
Proof.
  induction l as [ | a l IH]; simpl; intros Heq a' Hin; [ contradiction | ].
  injection Heq as Hhead Htail.
  destruct Hin as [<- | Hin]; [ exact Hhead | exact (IH Htail a' Hin) ].
Qed.

End Agree.

Arguments agree_on : simpl never.

(* The maps over what may be unknown or bottom, and over the bindings
   of a map, give the same result for two functions that agree on
   what they are applied to. *)
Section Maps_ext.

Context {A B : Type}.

Lemma or_unknown_map_ext (f g : A -> B) (a : Or_unknown.t A) :
  (∀ x : A, a = Or_unknown.Known x -> f x = g x) ->
  or_unknown_map f a = or_unknown_map g a.
Proof.
  destruct a as [x | ]; simpl; [ | reflexivity ].
  intros Hext. rewrite (Hext x eq_refl). reflexivity.
Qed.

Lemma or_bottom_map_ext (f g : A -> B) (a : Or_bottom.t A) :
  (∀ x : A, a = Or_bottom.Ok x -> f x = g x) ->
  or_bottom_map f a = or_bottom_map g a.
Proof.
  destruct a as [x | ]; simpl; [ | reflexivity ].
  intros Hext. rewrite (Hext x eq_refl). reflexivity.
Qed.

Lemma or_unknown_or_bottom_map_ext (f g : A -> B)
    (a : or_unknown_or_bottom A) :
  (∀ x : A, a = Ok x -> f x = g x) ->
  or_unknown_or_bottom_map f a = or_unknown_or_bottom_map g a.
Proof.
  destruct a as [ | x | ]; simpl; [ reflexivity | | reflexivity ].
  intros Hext. rewrite (Hext x eq_refl). reflexivity.
Qed.

Lemma keyed_map_values_ext {K : Type} (f g : A -> B)
    (m : Keyed.finite_map K A) :
  (∀ (key : K) (a : A), (key, a) ∈ m -> f a = g a) ->
  Keyed.map_values f m = Keyed.map_values g m.
Proof.
  intros Hext. unfold Keyed.map_values. apply map_ext_in.
  intros [key a] Hin. simpl. rewrite (Hext key a Hin). reflexivity.
Qed.

Lemma map_values_ext (f g : A -> B) (m : finite_map A) :
  (∀ (slot : positive) (a : A), (slot, a) ∈ m -> f a = g a) ->
  map_values f m = map_values g m.
Proof. exact (keyed_map_values_ext f g m). Qed.

End Maps_ext.

(* ======================================================================== *)
(* The symbols among names                                                  *)
(* ======================================================================== *)

(* A symbol is among the symbols of a list of names exactly when its
   name is in the list. *)
Lemma symbol_among_names (s : symbol) (names : list name) :
  s ∈ flat_map symbols_of_name names <-> Name_symbol s ∈ names.
Proof.
  rewrite in_flat_map. split.
  - intros [[x | s'] [Hin Hs]]; simpl in Hs; [ contradiction | ].
    destruct Hs as [<- | []]. exact Hin.
  - intros Hin. exists (Name_symbol s). split; [ exact Hin | ].
    left. reflexivity.
Qed.

(* Two renamings agree on each name of a list exactly when they agree
   on each symbol among the names. *)
Lemma names_agree_iff (r r' : static_renaming) (names : list name) :
  agree_on (relabel_name r) (relabel_name r') names
  <-> (∀ s : symbol,
        s ∈ flat_map symbols_of_name names ->
        relabel_symbol r s = relabel_symbol r' s).
Proof.
  split.
  - intros Hagree s Hin. apply symbol_among_names in Hin.
    specialize (Hagree _ Hin). simpl in Hagree.
    injection Hagree as Hsymbol. exact Hsymbol.
  - intros Hsymbols [x | s] Hin; simpl; [ reflexivity | ].
    rewrite (Hsymbols s); [ reflexivity | ].
    apply symbol_among_names. exact Hin.
Qed.

Lemma symbols_of_names_relabelled (r : static_renaming) (names : list name) :
  flat_map symbols_of_name (map (relabel_name r) names)
  = map (relabel_symbol r) (flat_map symbols_of_name names).
Proof.
  induction names as [ | [x | s] names IH]; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma symbols_of_names_renamed (rho : renaming) (names : list name) :
  flat_map symbols_of_name (map (rename_name rho) names)
  = flat_map symbols_of_name names.
Proof.
  induction names as [ | [x | s] names IH]; simpl; rewrite ?IH; reflexivity.
Qed.

(* ======================================================================== *)
(* Two renamings that agree on the names and the code ids of a type         *)
(* ======================================================================== *)

Section Alike.

Variables r r' : static_renaming.

Local Abbreviation names_agree :=
  (agree_on (relabel_name r) (relabel_name r')).
Local Abbreviation ids_agree :=
  (agree_on (relabel_code_id r) (relabel_code_id r')).

Lemma relabel_simple_alike_on_names (s : simple) :
  names_agree (free_names_of_simple s) ->
  relabel_simple r s = relabel_simple r' s.
Proof.
  destruct s as [x | sym | c]; simpl; intros Hagree;
    [ reflexivity | | reflexivity ].
  destruct (agree_on_cons _ _ _ _ Hagree) as [Hsymbol _]. simpl in Hsymbol.
  injection Hsymbol as Hsymbol. rewrite Hsymbol. reflexivity.
Qed.

Lemma relabel_descr_alike {head : Type}
    (free_names_of_head : head -> list name) (f f' : head -> head)
    (ty : type_descr head) :
  names_agree (free_names_of_descr free_names_of_head ty) ->
  (∀ h : head, ty = Ok (No_alias h) -> f h = f' h) ->
  relabel_descr r f ty = relabel_descr r' f' ty.
Proof.
  destruct ty as [ | [h | s] | ]; simpl; intros Hagree Hhead;
    [ reflexivity | | | reflexivity ].
  - rewrite (Hhead h eq_refl). reflexivity.
  - rewrite (relabel_simple_alike_on_names s Hagree). reflexivity.
Qed.

Let type_alike (t : flambda_type) : Prop :=
  names_agree (free_names t) ->
  ids_agree (code_ids_of_type t) ->
  relabel_type r t = relabel_type r' t.

Let extension_alike (extension : env_extension) : Prop :=
  names_agree (free_names_of_env_extension extension) ->
  ids_agree (code_ids_of_env_extension extension) ->
  relabel_env_extension r extension = relabel_env_extension r' extension.

Lemma relabel_block_case_alike (case : row_like_block_case) :
  P_block_case type_alike extension_alike case ->
  names_agree
    (free_names_of_block_case free_names free_names_of_env_extension case) ->
  ids_agree
    (code_ids_of_block_case code_ids_of_type code_ids_of_env_extension
       case) ->
  relabel_block_case (relabel_type r) (relabel_env_extension r) case
  = relabel_block_case (relabel_type r') (relabel_env_extension r') case.
Proof.
  destruct case as [maps_to index extension].
  unfold relabel_block_case, free_names_of_block_case,
    code_ids_of_block_case.
  simpl. intros [Htypes Hextension] Hnames Hids.
  simpl in Htypes, Hextension.
  apply agree_on_app in Hnames as [Hnames_fields Hnames_extension].
  apply agree_on_app in Hids as [Hids_fields Hids_extension].
  rewrite (Hextension Hnames_extension Hids_extension). f_equal.
  apply map_ext_in. intros ty Hin.
  exact (Htypes ty Hin (agree_on_flat_map _ _ _ _ _ Hnames_fields Hin)
           (agree_on_flat_map _ _ _ _ _ Hids_fields Hin)).
Qed.

(* Two renamings that agree on the free names and the code ids of a
   structure of the grammar relabel it alike. *)
Lemma relabel_type_alike_all :
  (∀ t : flambda_type, type_alike t)
  ∧ (∀ head : head_of_kind_value,
      names_agree (free_names_of_head_of_kind_value head) ->
      ids_agree (code_ids_of_head_of_kind_value head) ->
      relabel_head_of_kind_value r head = relabel_head_of_kind_value r' head)
  ∧ (∀ head : head_of_kind_value_non_null,
      names_agree (free_names_of_head_of_kind_value_non_null head) ->
      ids_agree (code_ids_of_head_of_kind_value_non_null head) ->
      relabel_head_of_kind_value_non_null r head
      = relabel_head_of_kind_value_non_null r' head)
  ∧ (∀ blocks : row_like_for_blocks,
      names_agree (free_names_of_row_like_for_blocks blocks) ->
      ids_agree (code_ids_of_row_like_for_blocks blocks) ->
      relabel_row_like_for_blocks r blocks
      = relabel_row_like_for_blocks r' blocks)
  ∧ (∀ closures : row_like_for_closures,
      names_agree (free_names_of_row_like_for_closures closures) ->
      ids_agree (code_ids_of_row_like_for_closures closures) ->
      relabel_row_like_for_closures r closures
      = relabel_row_like_for_closures r' closures)
  ∧ (∀ entry : closures_entry,
      names_agree (free_names_of_closures_entry entry) ->
      ids_agree (code_ids_of_closures_entry entry) ->
      relabel_closures_entry r entry = relabel_closures_entry r' entry)
  ∧ (∀ extension : env_extension, extension_alike extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead Hnames Hids. simpl. f_equal.
    apply (relabel_descr_alike free_names_of_head_of_kind_value);
      [ exact Hnames | ].
    intros h ->. exact (Hhead Hnames Hids).
  - (* Type_naked_immediate *)
    intros ty Hnames Hids. simpl. f_equal.
    apply (relabel_descr_alike free_names_of_naked_immediate);
      [ exact Hnames | ].
    intros [numbers relations] ->.
    unfold relabel_head_of_kind_naked_immediate. simpl. f_equal.
    apply map_ext_in. intros [relation n] Hin. simpl. f_equal.
    exact (Hnames n (in_map snd relations (relation, n) Hin)).
  - intros k ty Hnames Hids. simpl. f_equal.
    apply (relabel_descr_alike (fun _ => [])); [ exact Hnames | ].
    intros h _. reflexivity.
  - intros ty Hnames Hids. simpl. f_equal.
    apply (relabel_descr_alike (fun _ => [])); [ exact Hnames | ].
    intros h _. reflexivity.
  - intros ty Hnames Hids. simpl. f_equal.
    apply (relabel_descr_alike (fun _ => [])); [ exact Hnames | ].
    intros h _. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null Hnames Hids. simpl.
    rewrite (or_unknown_or_bottom_map_ext
               (relabel_head_of_kind_value_non_null r)
               (relabel_head_of_kind_value_non_null r') non_null);
      [ reflexivity | ].
    intros head ->. simpl in Hnames, Hids.
    apply agree_on_app in Hnames as [Hnames _].
    exact (Hnon_null Hnames Hids).
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions Hnames Hids. simpl in Hnames, Hids.
    apply agree_on_app in Hnames as [_ Hnames].
    apply agree_on_app in Hnames as [Hnames_immediates Hnames].
    apply agree_on_app in Hnames as [_ Hnames].
    apply agree_on_app in Hnames as [Hnames_blocks Hnames_extensions].
    apply agree_on_app in Hids as [Hids_immediates Hids].
    apply agree_on_app in Hids as [Hids_blocks Hids_extensions]. simpl.
    rewrite (or_unknown_map_ext (relabel_type r) (relabel_type r')
               immediates),
      (or_unknown_map_ext (relabel_row_like_for_blocks r)
         (relabel_row_like_for_blocks r') blocks).
    + destruct extensions as [ | when_immediate when_block];
        [ reflexivity | ].
      simpl in Hnames_extensions, Hids_extensions.
      apply agree_on_app in Hnames_extensions
        as [Hnames_immediate Hnames_block].
      apply agree_on_app in Hids_extensions as [Hids_immediate Hids_block].
      destruct Hextensions as [Himmediate Hblock].
      rewrite (Himmediate Hnames_immediate Hids_immediate),
        (Hblock Hnames_block Hids_block).
      reflexivity.
    + intros row ->. exact (Hblocks Hnames_blocks Hids_blocks).
    + intros ty ->. exact (Himmediates Hnames_immediates Hids_immediates).
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents Hnames Hids. simpl.
    rewrite (Hcontents Hnames Hids). reflexivity.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures Hnames Hids. simpl.
    rewrite (Hclosures Hnames Hids). reflexivity.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother Hnames Hids.
    simpl in Hnames, Hids.
    apply agree_on_app in Hnames as [Hnames_known Hnames_other].
    apply agree_on_app in Hids as [Hids_known Hids_other]. simpl.
    rewrite
      (keyed_map_values_ext
         (or_unknown_map
            (relabel_block_case (relabel_type r) (relabel_env_extension r)))
         (or_unknown_map
            (relabel_block_case (relabel_type r')
               (relabel_env_extension r')))
         known_tags),
      (or_bottom_map_ext
         (relabel_block_case (relabel_type r) (relabel_env_extension r))
         (relabel_block_case (relabel_type r') (relabel_env_extension r'))
         other_tags);
      [ reflexivity | | ].
    + intros case ->.
      exact (relabel_block_case_alike case Hother Hnames_other Hids_other).
    + intros tag case Hin. apply or_unknown_map_ext. intros case' ->.
      exact (relabel_block_case_alike case' (Hknown tag case' Hin)
               (agree_on_flat_map _ _ _ _ _ Hnames_known Hin)
               (agree_on_flat_map _ _ _ _ _ Hids_known Hin)).
  - (* Row_like_for_closures *)
    intros known_closures Hknown Hnames Hids. simpl in Hnames, Hids. simpl.
    rewrite
      (map_values_ext
         (relabel_closures_case (relabel_closures_entry r)
            (relabel_env_extension r))
         (relabel_closures_case (relabel_closures_entry r')
            (relabel_env_extension r'))
         known_closures);
      [ reflexivity | ].
    intros slot [entry index extension] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension.
    pose proof (agree_on_flat_map _ _ _ _ _ Hnames Hin) as Hnames_case.
    pose proof (agree_on_flat_map _ _ _ _ _ Hids Hin) as Hids_case.
    simpl in Hnames_case, Hids_case.
    apply agree_on_app in Hnames_case as [Hnames_entry Hnames_extension].
    apply agree_on_app in Hids_case as [Hids_entry Hids_extension].
    unfold relabel_closures_case. simpl.
    rewrite (Hentry Hnames_entry Hids_entry),
      (Hextension Hnames_extension Hids_extension).
    reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots
      Hnames Hids. simpl in Hnames, Hids.
    apply agree_on_app in Hnames as [Hnames_closures Hnames_slots].
    apply agree_on_app in Hids as [Hids_functions Hids].
    apply agree_on_app in Hids as [Hids_closures Hids_slots]. simpl.
    rewrite
      (map_values_ext (relabel_type r) (relabel_type r') closure_types),
      (map_values_ext (relabel_type r) (relabel_type r') value_slot_types),
      (map_values_ext (or_unknown_map (relabel_function_type r))
         (or_unknown_map (relabel_function_type r')) function_types);
      [ reflexivity | | | ].
    + (* The code id of a function type *)
      intros g code Hin. apply or_unknown_map_ext. intros [id] ->.
      unfold relabel_function_type. simpl. f_equal.
      apply Hids_functions. unfold code_ids_of_function_types.
      apply in_flat_map. exists (g, Or_unknown.Known (Function_type id)).
      split; [ exact Hin | simpl; left; reflexivity ].
    + intros w ty Hin.
      exact (Hslots w ty Hin (agree_on_flat_map _ _ _ _ _ Hnames_slots Hin)
               (agree_on_flat_map _ _ _ _ _ Hids_slots Hin)).
    + intros g ty Hin.
      exact (Hclosures g ty Hin
               (agree_on_flat_map _ _ _ _ _ Hnames_closures Hin)
               (agree_on_flat_map _ _ _ _ _ Hids_closures Hin)).
  - (* Env_extension *)
    intros equations Htypes Hnames Hids. simpl in Hnames, Hids. simpl.
    f_equal. apply map_ext_in. intros [n ty] Hin.
    pose proof (agree_on_flat_map _ _ _ _ _ Hnames Hin) as Hnames_equation.
    simpl in Hnames_equation.
    apply agree_on_cons in Hnames_equation as [Hname Hnames_type].
    simpl.
    rewrite Hname,
      (Htypes n ty Hin Hnames_type (agree_on_flat_map _ _ _ _ _ Hids Hin)).
    reflexivity.
Qed.

End Alike.

(* ======================================================================== *)
(* The code ids of a type relabelled, and of a type renamed                 *)
(* ======================================================================== *)

Section Relabelled_code_ids.

Variable r : static_renaming.

Let type_relabelled (t : flambda_type) : Prop :=
  code_ids_of_type (relabel_type r t)
  = map (relabel_code_id r) (code_ids_of_type t).

Let extension_relabelled (extension : env_extension) : Prop :=
  code_ids_of_env_extension (relabel_env_extension r extension)
  = map (relabel_code_id r) (code_ids_of_env_extension extension).

Lemma code_ids_of_block_case_relabelled (case : row_like_block_case) :
  P_block_case type_relabelled extension_relabelled case ->
  code_ids_of_block_case code_ids_of_type code_ids_of_env_extension
    (relabel_block_case (relabel_type r) (relabel_env_extension r) case)
  = map (relabel_code_id r)
      (code_ids_of_block_case code_ids_of_type code_ids_of_env_extension
         case).
Proof.
  destruct case as [maps_to index extension].
  unfold relabel_block_case, code_ids_of_block_case. simpl.
  intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite map_app, flat_map_map', map_flat_map', Hextension. f_equal.
  apply flat_map_ext_in'. exact Htypes.
Qed.

Lemma code_ids_relabelled_all :
  (∀ t : flambda_type, type_relabelled t)
  ∧ (∀ head : head_of_kind_value,
      code_ids_of_head_of_kind_value (relabel_head_of_kind_value r head)
      = map (relabel_code_id r) (code_ids_of_head_of_kind_value head))
  ∧ (∀ head : head_of_kind_value_non_null,
      code_ids_of_head_of_kind_value_non_null
        (relabel_head_of_kind_value_non_null r head)
      = map (relabel_code_id r)
          (code_ids_of_head_of_kind_value_non_null head))
  ∧ (∀ blocks : row_like_for_blocks,
      code_ids_of_row_like_for_blocks (relabel_row_like_for_blocks r blocks)
      = map (relabel_code_id r) (code_ids_of_row_like_for_blocks blocks))
  ∧ (∀ closures : row_like_for_closures,
      code_ids_of_row_like_for_closures
        (relabel_row_like_for_closures r closures)
      = map (relabel_code_id r) (code_ids_of_row_like_for_closures closures))
  ∧ (∀ entry : closures_entry,
      code_ids_of_closures_entry (relabel_closures_entry r entry)
      = map (relabel_code_id r) (code_ids_of_closures_entry entry))
  ∧ (∀ extension : env_extension, extension_relabelled extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_relabelled.
    destruct ty as [ | [h | s] | ]; simpl;
      [ reflexivity | exact Hhead | reflexivity | reflexivity ].
  - intros ty. unfold type_relabelled. reflexivity.
  - intros k ty. unfold type_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. reflexivity.
  - intros ty. unfold type_relabelled. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ]; simpl;
      [ reflexivity | exact Hnon_null | reflexivity ].
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions.
    destruct extensions as [ | when_immediate when_block].
    + destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?Himmediates, ?Hblocks; reflexivity.
    + destruct Hextensions as [Himmediate Hblock].
      destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?map_app, ?Himmediates, ?Hblocks, Himmediate, Hblock;
        reflexivity.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. exact Hcontents.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    unfold Keyed.map_values.
    rewrite map_app, flat_map_map', map_flat_map'. f_equal.
    + apply flat_map_ext_in'. intros [tag [case | ]] Hin; simpl;
        [ | reflexivity ].
      exact (code_ids_of_block_case_relabelled case (Hknown tag case Hin)).
    + destruct other_tags as [case | ]; simpl; [ | reflexivity ].
      exact (code_ids_of_block_case_relabelled case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. unfold map_values.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [slot [entry index extension]] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. simpl.
    rewrite map_app, Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. unfold code_ids_of_function_types, map_values.
    rewrite !flat_map_map', !map_app, !map_flat_map'.
    f_equal; [ | f_equal ]; apply flat_map_ext_in'.
    + intros [slot [code | ]] _; reflexivity.
    + intros [slot ty] Hin. exact (Hclosures slot ty Hin).
    + intros [slot ty] Hin. exact (Hslots slot ty Hin).
  - (* Env_extension *)
    intros equations Htypes. unfold extension_relabelled. simpl.
    rewrite flat_map_map', map_flat_map'. apply flat_map_ext_in'.
    intros [n ty] Hin. simpl. exact (Htypes n ty Hin).
Qed.

End Relabelled_code_ids.

Section Renamed_code_ids.

Variable rho : renaming.

Let type_renamed (t : flambda_type) : Prop :=
  code_ids_of_type (rename_type rho t) = code_ids_of_type t.

Let extension_renamed (extension : env_extension) : Prop :=
  code_ids_of_env_extension (rename_env_extension rho extension)
  = code_ids_of_env_extension extension.

Lemma code_ids_of_block_case_renamed (case : row_like_block_case) :
  P_block_case type_renamed extension_renamed case ->
  code_ids_of_block_case code_ids_of_type code_ids_of_env_extension
    (rename_block_case (rename_type rho) (rename_env_extension rho) case)
  = code_ids_of_block_case code_ids_of_type code_ids_of_env_extension case.
Proof.
  destruct case as [maps_to index extension].
  unfold rename_block_case, code_ids_of_block_case. simpl.
  intros [Htypes Hextension]. simpl in Htypes, Hextension.
  rewrite flat_map_map', Hextension. f_equal.
  apply flat_map_ext_in'. exact Htypes.
Qed.

(* A renaming of variables keeps the code ids of each structure of the
   grammar. *)
Lemma code_ids_renamed_all :
  (∀ t : flambda_type, type_renamed t)
  ∧ (∀ head : head_of_kind_value,
      code_ids_of_head_of_kind_value (rename_head_of_kind_value rho head)
      = code_ids_of_head_of_kind_value head)
  ∧ (∀ head : head_of_kind_value_non_null,
      code_ids_of_head_of_kind_value_non_null
        (rename_head_of_kind_value_non_null rho head)
      = code_ids_of_head_of_kind_value_non_null head)
  ∧ (∀ blocks : row_like_for_blocks,
      code_ids_of_row_like_for_blocks (rename_row_like_for_blocks rho blocks)
      = code_ids_of_row_like_for_blocks blocks)
  ∧ (∀ closures : row_like_for_closures,
      code_ids_of_row_like_for_closures
        (rename_row_like_for_closures rho closures)
      = code_ids_of_row_like_for_closures closures)
  ∧ (∀ entry : closures_entry,
      code_ids_of_closures_entry (rename_closures_entry rho entry)
      = code_ids_of_closures_entry entry)
  ∧ (∀ extension : env_extension, extension_renamed extension).
Proof.
  apply types_induction.
  - (* Type_value *)
    intros ty Hhead. unfold type_renamed.
    destruct ty as [ | [h | s] | ]; simpl;
      [ reflexivity | exact Hhead | reflexivity | reflexivity ].
  - intros ty. unfold type_renamed. reflexivity.
  - intros k ty. unfold type_renamed. reflexivity.
  - intros ty. unfold type_renamed. reflexivity.
  - intros ty. unfold type_renamed. reflexivity.
  - (* Head_of_kind_value *)
    intros non_null is_null Hnon_null.
    destruct non_null as [ | head | ]; simpl;
      [ reflexivity | exact Hnon_null | reflexivity ].
  - (* Variant *)
    intros is_int immediates get_tag blocks extensions is_unique Himmediates
      Hblocks Hextensions.
    destruct extensions as [ | when_immediate when_block].
    + destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?Himmediates, ?Hblocks; reflexivity.
    + destruct Hextensions as [Himmediate Hblock].
      destruct immediates as [ty | ], blocks as [row | ]; simpl;
        rewrite ?Himmediates, ?Hblocks, Himmediate, Hblock; reflexivity.
  - (* Mutable_block *)
    reflexivity.
  - (* Boxed_number *)
    intros k contents alloc_mode Hcontents. exact Hcontents.
  - (* Closures *)
    intros by_function_slot alloc_mode Hclosures. exact Hclosures.
  - (* String *)
    reflexivity.
  - (* Row_like_for_blocks *)
    intros known_tags other_tags alloc_mode Hknown Hother. simpl.
    unfold Keyed.map_values. rewrite flat_map_map'. f_equal.
    + apply flat_map_ext_in'. intros [tag [case | ]] Hin; simpl;
        [ | reflexivity ].
      exact (code_ids_of_block_case_renamed case (Hknown tag case Hin)).
    + destruct other_tags as [case | ]; simpl; [ | reflexivity ].
      exact (code_ids_of_block_case_renamed case Hother).
  - (* Row_like_for_closures *)
    intros known_closures Hknown. simpl. unfold map_values.
    rewrite flat_map_map'. apply flat_map_ext_in'.
    intros [slot [entry index extension]] Hin.
    destruct (Hknown slot _ Hin) as [Hentry Hextension].
    simpl in Hentry, Hextension. simpl.
    rewrite Hentry, Hextension. reflexivity.
  - (* Closures_entry *)
    intros function_types closure_types value_slot_types Hclosures Hslots.
    simpl. unfold map_values. rewrite !flat_map_map'. f_equal.
    f_equal; apply flat_map_ext_in'.
    + intros [g ty] Hin. exact (Hclosures g ty Hin).
    + intros [w ty] Hin. exact (Hslots w ty Hin).
  - (* Env_extension *)
    intros equations Htypes. unfold extension_renamed. simpl.
    rewrite flat_map_map'. apply flat_map_ext_in'.
    intros [n ty] Hin. simpl. exact (Htypes n ty Hin).
Qed.

End Renamed_code_ids.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem relabel_type_extensional : relabel_type_extensional_statement.
Proof.
  split.
  - intros r r' t Hsymbols Hcode_ids.
    apply (proj1 (relabel_type_alike_all r r') t);
      [ apply names_agree_iff; exact Hsymbols | exact Hcode_ids ].
  - intros r r' extension Hsymbols Hcode_ids.
    destruct (relabel_type_alike_all r r')
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    apply Hextension;
      [ apply names_agree_iff; exact Hsymbols | exact Hcode_ids ].
Qed.

Theorem relabel_type_fixes : relabel_type_fixes_statement.
Proof.
  split.
  - intros r t Hsymbols Hcode_ids.
    rewrite (proj1 relabel_type_extensional r identity_static_renaming t).
    + apply (proj1 relabel_type_identity).
    + intros s Hin. exact (Hsymbols s Hin).
    + intros id Hin. exact (Hcode_ids id Hin).
  - intros r extension Hsymbols Hcode_ids.
    rewrite
      (proj2 relabel_type_extensional r identity_static_renaming extension).
    + apply (proj2 relabel_type_identity).
    + intros s Hin. exact (Hsymbols s Hin).
    + intros id Hin. exact (Hcode_ids id Hin).
Qed.

Theorem code_ids_of_relabel_type : code_ids_of_relabel_type_statement.
Proof.
  split.
  - intros r t. exact (proj1 (code_ids_relabelled_all r) t).
  - intros r extension.
    destruct (code_ids_relabelled_all r)
      as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact (Hextension extension).
Qed.

Theorem relabel_type_alike : relabel_type_alike_statement.
Proof.
  split.
  - intros r r' t Hsame. split.
    + unfold symbols_of_type. apply names_agree_iff, agree_on_of_map_eq.
      rewrite <- !(proj1 free_names_relabel_type), Hsame. reflexivity.
    + apply agree_on_of_map_eq.
      rewrite <- !(proj1 code_ids_of_relabel_type), Hsame. reflexivity.
  - intros r r' extension Hsame. split.
    + unfold symbols_of_env_extension.
      apply names_agree_iff, agree_on_of_map_eq.
      rewrite <- !(proj2 free_names_relabel_type), Hsame. reflexivity.
    + apply agree_on_of_map_eq.
      rewrite <- !(proj2 code_ids_of_relabel_type), Hsame. reflexivity.
Qed.

Theorem symbols_of_relabel_type : symbols_of_relabel_type_statement.
Proof.
  split.
  - intros r t. unfold symbols_of_type.
    rewrite (proj1 free_names_relabel_type).
    apply symbols_of_names_relabelled.
  - intros r extension. unfold symbols_of_env_extension.
    rewrite (proj2 free_names_relabel_type).
    apply symbols_of_names_relabelled.
Qed.

Theorem symbols_of_rename_type : symbols_of_rename_type_statement.
Proof.
  split.
  - intros rho t. unfold symbols_of_type.
    rewrite (proj1 free_names_rename_type). apply symbols_of_names_renamed.
  - intros rho extension. unfold symbols_of_env_extension.
    rewrite (proj2 free_names_rename_type). apply symbols_of_names_renamed.
Qed.

Theorem code_ids_of_rename_type : code_ids_of_rename_type_statement.
Proof.
  split.
  - intros rho t. exact (proj1 (code_ids_renamed_all rho) t).
  - intros rho extension.
    destruct (code_ids_renamed_all rho) as [_ [_ [_ [_ [_ [_ Hextension]]]]]].
    exact (Hextension extension).
Qed.
