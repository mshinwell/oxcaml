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

(* The proofs of the statements of FlambdaJoinBroughtInEmptySpec.v, by
   computation on the instances. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeMeaningBoolSpec FlambdaTypeMeaningBoolProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinAddsSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesProofs FlambdaSimplifySwitchProofs FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec FlambdaJoinInTermsSpec
  FlambdaJoinRepairSpec FlambdaJoinRepairProofs.
From OxCamlFlambda2Types Require Import
  FlambdaJoinLastPhaseAssignedSpec.
From OxCamlFlambda2Types Require Import
  FlambdaJoinBroughtInEmptySpec.
Import ListNotations.

Import Brought_in_empty.

(* ======================================================================== *)
(* Reading the environments of the instances                                *)
(* ======================================================================== *)

(* A variable that an environment knows has an entry. *)
Lemma known_entry (tenv : Typing_env.t) (x : variable) :
  Typing_env.mem None tenv (Name_var x) = true ->
  ∃ entry : flambda_type * Binding_time.With_name_mode.t,
    (Name_var x, entry) ∈ Typing_env.names_to_types tenv.
Proof.
  intros Hmem. unfold Typing_env.mem in Hmem.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [entry | ] eqn:Hlookup; [ | discriminate Hmem ].
  exists entry. exact (keyed_lookup_in name_eqb name_eqb_eq _ _ _ Hlookup).
Qed.

(* The entries of an environment of the instances, one goal for each. *)
Ltac entries H :=
  vm_compute in H;
  repeat (destruct H as [H | H]; [ inversion H; subst; clear H | ]);
  [ .. | destruct H ].

Ltac entries_of H :=
  apply (keyed_lookup_in name_eqb name_eqb_eq) in H; entries H.

(* The uses of the inputs. *)
Lemma use_at_cases (ty : flambda_type) (index : Index.t)
    (use : Typing_env.t) :
  use_at (inputs ty) index use ->
  (index = 0%nat ∧ use = first_with ty)
  ∨ (index = 1%nat ∧ use = Brought_in.second_env).
Proof.
  intros [id Hid]. destruct index as [ | [ | index]]; cbn in Hid.
  - injection Hid as _ <-. left. split; reflexivity.
  - injection Hid as _ <-. right. split; reflexivity.
  - destruct index; discriminate Hid.
Qed.

Lemma use_at_first (ty : flambda_type) : use_at (inputs ty) 0 (first_with ty).
Proof. exists tt. reflexivity. Qed.

Lemma use_at_second (ty : flambda_type) :
  use_at (inputs ty) 1 Brought_in.second_env.
Proof. exists tt. reflexivity. Qed.

(* ======================================================================== *)
(* The first use, at each type                                              *)
(* ======================================================================== *)

(* The first use before [p] is given its type. *)
Definition first_before (ty : flambda_type) : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_variable_definition
       (Typing_env.increment_scope Brought_in.initial_tenv) Brought_in.x Value
       Name_mode.in_types)
    (Name_var Brought_in.x) ty.

(* The obligations of [replace_equation_invariant] after the first, on
   a computed environment. *)
Ltac replaced_invariant :=
  first
    [ solve [ reflexivity ]
    | solve [ intros y Hy; vm_compute in Hy;
              repeat (destruct Hy as [<- | Hy]; [ reflexivity | ]);
              destruct Hy ]
    | solve [ intros ty' binding_time_and_mode Hlookup;
              vm_compute in Hlookup; injection Hlookup as <- _;
              reflexivity ]
    | solve [ intros alias Halias; vm_compute in Halias;
              discriminate Halias ]
    | solve [ left; vm_compute; reflexivity ] ].

Ltac first_invariant_of ty :=
  change (typing_env_invariant
            (Typing_env.replace_equation (first_before ty)
               (Name_var Brought_in.p)
               (immutable_block false 0 (Scannable Value_only)
                  Alloc_mode.Heap [alias_type_of Value (Var Brought_in.x)])));
  apply replace_equation_invariant;
  [ apply replace_equation_invariant;
    [ apply add_variable_definition_invariant; [ | reflexivity ];
      apply increment_scope_invariant; exact initial_invariant
    | .. ]; replaced_invariant
  | .. ]; replaced_invariant.

Lemma first_with_invariant (ty : flambda_type) :
  either_type ty -> typing_env_invariant (first_with ty).
Proof.
  intros [-> | ->]; [ first_invariant_of Brought_in.type_of_x
                    | first_invariant_of bottom_field ].
Qed.

Lemma first_with_aliases_kinded (ty : flambda_type) :
  either_type ty -> aliases_kinded (first_with ty).
Proof.
  intros [-> | ->];
    (apply replace_equation_aliases_kinded;
     [ eexists; vm_compute; reflexivity
     | apply replace_equation_aliases_kinded;
       [ eexists; vm_compute; reflexivity
       | apply add_variable_definition_aliases_kinded;
         [ vm_compute; reflexivity | reflexivity | ];
         apply increment_scope_aliases_kinded;
         exact initial_aliases_kinded ] ]).
Qed.

(* ======================================================================== *)
(* The inputs                                                               *)
(* ======================================================================== *)

Ltac on_use Huse :=
  destruct (use_at_cases _ _ _ Huse) as [[-> ->] | [-> ->]].

(* A goal [simple_of_kind] or a kind of a constant, computed. *)
Ltac of_kind :=
  first [ solve [ eexists; vm_compute; reflexivity ]
        | solve [ vm_compute; reflexivity ] ].

(* A list computed to pairs, each of which [of_kind] holds of. *)
Ltac listed_of_kind Hin :=
  vm_compute in Hin;
  repeat (destruct Hin as [Hin | Hin];
          [ inversion Hin; subst; clear Hin; of_kind | ]);
  destruct Hin.

(* What the inputs are asked, of a computed environment. *)
Ltac types_kinded_tac :=
  intros n ty' binding_time_and_mode Hlookup; entries_of Hlookup;
  intros s k Hin; listed_of_kind Hin.

Ltac symbols_of_kind_value_tac :=
  intros sym ty' binding_time_and_mode Hlookup; entries_of Hlookup.

Ltac no_bottom_tac :=
  intros _ n ty' binding_time_and_mode Hlookup; entries_of Hlookup;
  vm_compute; reflexivity.

Ltac fit_otherwise_tac :=
  split;
  [ apply types_well_formed_b_iff; vm_compute; reflexivity
  | intros n ty' binding_time_and_mode Hlookup; entries_of Hlookup;
    intros m k Hin; listed_of_kind Hin ].

Ltac agree_tac Hmem Hfind :=
  match type of Hmem with
  | Typing_env.mem None _ (Name_var ?y) = true =>
    destruct (known_entry _ _ Hmem) as [entry Hentry]; entries Hentry
  end;
  match type of Hfind with
  | Typing_env.find _ _ (Some ?kind) = _ =>
    destruct kind as [ | [] | | ]; vm_compute in Hfind;
    try discriminate Hfind; eexists; vm_compute; reflexivity
  end.

Theorem brought_in_empty_inputs : brought_in_empty_inputs_statement.
Proof.
  intros ty Hty inputs.
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - (* join_inputs_well_formed *)
    split; [ | split; [ | split; [ | split ] ] ].
    + split; [ exact initial_invariant | ].
      intros index use Huse. on_use Huse;
        [ exact (first_with_invariant ty Hty) | exact second_invariant ].
    + split; [ no_bottom_tac | ].
      intros index use Huse. on_use Huse;
        [ destruct Hty as [-> | ->]; no_bottom_tac | no_bottom_tac ].
    + intros index use Huse _. on_use Huse;
        [ destruct Hty as [-> | ->] | ]; eexists; vm_compute; reflexivity.
    + intros index use sym Huse Hmem. on_use Huse;
        [ destruct Hty as [-> | ->] | ]; vm_compute in Hmem;
        discriminate Hmem.
    + split.
      * intros y Hy. destruct (known_entry _ _ Hy) as [entry Hentry].
        entries Hentry; reflexivity.
      * intros index use y Huse Hy. on_use Huse;
          [ destruct Hty as [-> | ->] | ];
          destruct (known_entry _ _ Hy) as [entry Hentry];
          entries Hentry; reflexivity.
  - (* uses_kinded *)
    intros index use Huse. on_use Huse.
    + split; [ | split ].
      * destruct Hty as [-> | ->]; types_kinded_tac.
      * exact (first_with_aliases_kinded ty Hty).
      * destruct Hty as [-> | ->]; symbols_of_kind_value_tac.
    + split; [ types_kinded_tac | ].
      split; [ exact second_aliases_kinded | symbols_of_kind_value_tac ].
  - (* uses_agree_with_source_on_kinds *)
    intros index use n kind ty' Huse Hmem Hfind.
    destruct n as [y | sym].
    + on_use Huse; [ destruct Hty as [-> | ->] | ]; agree_tac Hmem Hfind.
    + vm_compute in Hfind. discriminate Hfind.
  - exact initial_fits.
  - (* uses_fit_otherwise *)
    intros index use Huse _. on_use Huse;
      [ destruct Hty as [-> | ->] | ]; fit_otherwise_tac.
  - (* each use knows the source *)
    intros index use y Huse Hy.
    destruct (known_entry _ _ Hy) as [entry Hentry]. entries Hentry;
      on_use Huse; try (destruct Hty as [-> | ->]); reflexivity.
Qed.

(* ======================================================================== *)
(* The runs                                                                 *)
(* ======================================================================== *)

(* No value has the type [bottom_field]: it is no immediate, and a block
   of its one case has one field, of the type bottom. *)
Lemma bottom_field_empty (statics : static_env) (vars : env) (v : value) :
  ~ type_satisfied statics vars v bottom_field.
Proof.
  intros H.
  unfold bottom_field, immutable_block, create_variant,
    row_like_for_blocks_create_exactly in H.
  apply non_null_value_satisfied in H.
  cbn [head_of_kind_value_non_null_satisfied] in H.
  destruct H
    as [[i [_ [_ [Himmediate _]]]] | [tag [fields [_ [_ [_ [Hrow _]]]]]]].
  - exact (bottom_satisfied _ _ _ _ Himmediate).
  - apply row_like_for_blocks_find_iff in Hrow.
    cbn [Keyed.lookup] in Hrow.
    match type of Hrow with
    | context [ Z.eqb ?a ?b ] => destruct (Z.eqb a b)
    end; [ | exact Hrow ].
    destruct Hrow as [[Hlength _] [Hfields _]].
    cbn [index_domain length] in Hlength.
    destruct fields as [ | field [ | ]]; try discriminate Hlength.
    destruct Hfields as [Hfield _]. exact Hfield.
Qed.

Lemma no_statics_valid : statics_valid empty_static_env.
Proof. apply Forall_nil. Qed.

(* A variable that a computed environment knows has a value in a
   computed valuation that has one for each of them. *)
Ltac known_valued :=
  intros y Hy; destruct (known_entry _ _ Hy) as [entry Hentry];
  entries Hentry; eexists; reflexivity.

(* The blocks that the [Simple]s of a computed valuation hold have tags
   in range. *)
Ltac block_tag_in_range Hblock :=
  vm_compute in Hblock;
  first [ discriminate Hblock
        | injection Hblock; intros; subst;
          unfold FlambdaTypeMeaningSpec.is_tag; lia ].

Ltac blocks_tagged valuation :=
  intros simple v tag fields _ Heval Hblock;
  destruct simple as [y | sym | c]; cbn [eval_simple] in Heval;
  [ unfold valuation in Heval; apply lookup_in in Heval;
    repeat (destruct Heval as [Heval | Heval];
            [ inversion Heval; subst; clear Heval;
              block_tag_in_range Hblock | ]);
    destruct Heval
  | injection Heval as <-; block_tag_in_range Hblock
  | injection Heval as <-; block_tag_in_range Hblock ].

Lemma strictly_of_entries (tenv : Typing_env.t) (valuation : env) :
  Typing_env.is_bottom tenv = false ->
  entries_satisfied_b empty_static_env tenv valuation = true ->
  Typing_env.aliases tenv = Aliases.empty ->
  typing_env_satisfied_strictly empty_static_env valuation tenv.
Proof.
  intros Hbottom Hentries Haliases.
  apply entries_give_strict_satisfaction; [ exact Hbottom | exact Hentries | ].
  rewrite Haliases. apply empty_respected.
Qed.

Theorem brought_in_empty_runs : brought_in_empty_runs_statement.
Proof.
  split; [ | split ].
  - destruct (brought_in_run empty_static_env)
      as [Hsource [Hsecond _]].
    split; [ exact Hsecond | ]. split; [ exact Hsource | ].
    split; [ exact no_statics_valid | ]. split.
    + known_valued.
    + blocks_tagged Brought_in.valuation.
  - split; [ | split ].
    + apply strictly_of_entries; vm_compute; reflexivity.
    + apply strictly_of_entries; vm_compute; reflexivity.
    + split; [ exact no_statics_valid | ]. split.
      * known_valued.
      * blocks_tagged first_valuation.
  - intros statics valuation v Hx [_ [Htypes _]].
    assert (Hlookup :
              ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
                Keyed.lookup name_eqb (Name_var Brought_in.x)
                  (Typing_env.names_to_types (first_with bottom_field))
                = Some (bottom_field, binding_time_and_mode)).
    { eexists. vm_compute. reflexivity. }
    destruct Hlookup as [binding_time_and_mode Hlookup].
    destruct (Htypes _ _ _ v Hlookup Hx) as [[[] _] | Hsatisfied].
    exact (bottom_field_empty _ _ _ Hsatisfied).
Qed.

(* ======================================================================== *)
(* The contract's conclusion at the run of the second use                   *)
(* ======================================================================== *)

Ltac aliases_empty :=
  match goal with
  | |- aliases_respected ?a _ =>
    let H := fresh in
    assert (H : a = Aliases.empty) by (vm_compute; reflexivity);
    rewrite H; apply empty_respected
  end.

(* A definition of a computed analysis holds of the run. *)
Ltac definitions_hold_tac :=
  intros y simples kind simple v Hlookup Hfind Hvalue;
  apply lookup_in in Hlookup; vm_compute in Hlookup;
  repeat (destruct Hlookup as [Hlookup | Hlookup];
          [ inversion Hlookup; subst; clear Hlookup;
            vm_compute in Hfind; injection Hfind as <-;
            vm_compute in Hvalue; injection Hvalue as <-; reflexivity
          | ]);
  destruct Hlookup.

Ltac admission_tac :=
  eexists; eexists; split; [ vm_compute; reflexivity | ];
  split; [ vm_compute; reflexivity | ];
  split; [ reflexivity | ];
  intros statics;
  split;
  [ apply entries_give_strict_satisfaction;
    [ vm_compute; reflexivity | vm_compute; reflexivity | aliases_empty ]
  | ];
  split; [ exact valuation_of_result_extends | ];
  split;
  [ intros y Hy; destruct (known_entry _ _ Hy) as [entry Hentry];
    entries Hentry; reflexivity
  | ];
  split; definitions_hold_tac.

Theorem brought_in_empty_admitted : brought_in_empty_admitted_statement.
Proof.
  intros choices ty [-> | ->] [-> | ->]; admission_tac.
Qed.

(* ======================================================================== *)
(* The run of the join, and no values for the names without one             *)
(* ======================================================================== *)

Definition get {A : Type} (default : A) (o : option A) : A :=
  match o with
  | Some a => a
  | None => default
  end.

Section Run.

Variable choices : Join_env.choices.
Variable ty : flambda_type.

Definition run_p : Join_env.parameters := join_parameters 5.

Definition run_jt : Join_env.n_way_join_type :=
  model_join_of_types 5 Brought_in.fuel.

Definition run_fuel : nat := fuel_of_env Brought_in.fuel.

Definition run_envs : Joined_envs.t :=
  get []
    (Join_env.cut_for_joins (cut_after (inputs ty))
       (map (fun binding => (fst binding, snd (snd binding)))
          (Index.number (uses (inputs ty))))).

Definition run_s0 : Join_env.t :=
  Join_env.create run_envs
    (Bindings_in_target_env.from_source_env avoid (source (inputs ty))).

Definition run_s1 : Join_env.t :=
  get run_s0
    (Join_env.join_aliases_into_bindings run_p run_fuel run_s0 run_envs).

Definition run_2 : Join_env.inverse_relations * Join_env.t :=
  get ([], run_s1)
    (Join_env.n_way_join_delayed_equations run_fuel choices run_jt run_s1 []
       (Join_env.new_equations_in_joined_envs run_s1 run_s0)).

Definition run_3 : Join_env.inverse_relations * Join_env.t :=
  get run_2
    (Join_env.n_way_join_loop 5 run_p run_fuel choices run_jt (snd run_2)
       (fst run_2)
       (Join_env.new_definitions_of_existentials (snd run_2) run_s0)).

Definition run_imported : list (variable * flambda_kind) :=
  Bindings_in_target_env.imported_variables_in_order
    (Join_env.bindings (snd run_3)).

Definition run_last
    : recorded * finite_map (Simples_in_joined_envs.t * flambda_kind) :=
  get (nothing_recorded, [])
    (Join_env.define_or_eliminate_variables_and_add_equations
       (recording
          (Meet_env.typing_env
             (variables_defined meet_env_functions
                (Meet_env.with_names_to_avoid
                   (Meet_env.create (source (inputs ty)))
                   (Bindings_in_target_env.names_to_avoid
                      (Join_env.bindings (snd run_3))))
                run_imported)))
       run_fuel tt (snd run_3) nothing_recorded (fst run_3)).

Definition run_kept : list (variable * flambda_kind) :=
  skipn (length run_imported) (recorded_variables (fst run_last)).

Definition run_extension (n : nat) : list (name * flambda_type) :=
  match nth_error (recorded_extensions (fst run_last)) n with
  | Some (Env_extension equations) => equations
  | None => []
  end.

End Run.

Ltac run_tac :=
  match goal with
  | |- ∃ (_ : Joined_envs.t) (_ : Join_env.t) (_ : Join_env.inverse_relations)
         (_ : list (variable * flambda_kind))
         (_ _ : list (name * flambda_type))
         (_ : finite_map (Simples_in_joined_envs.t * flambda_kind)),
         model_join_run ?c _ _ _ (inputs ?t) _ _ _ _ _ _ _ ∧ _ =>
    exists (run_envs t), (snd (run_3 c t)), (fst (run_3 c t)),
      (run_kept c t), (run_extension c t 0), (run_extension c t 1),
      (snd (run_last c t));
    split;
    [ exists (run_s1 t), (snd (run_2 c t)), (fst (run_2 c t));
      split; [ vm_compute; reflexivity | ];
      split; [ vm_compute; reflexivity | ];
      split; [ vm_compute; reflexivity | ];
      split; vm_compute; reflexivity
    | ]
  end.

(* No value has [Brought_in.type_of_x] where [g] holds 7. *)
Lemma type_of_x_not_at_seven (statics : static_env) (vars : env) (v : value) :
  lookup Brought_in.g vars = Some (Value_const (Naked_immediate 7)) ->
  ~ type_satisfied statics vars v Brought_in.type_of_x.
Proof.
  intros Hg Hsatisfied.
  unfold Brought_in.type_of_x in Hsatisfied.
  rewrite type_satisfied_value in Hsatisfied. cbn in Hsatisfied.
  rewrite head_of_kind_value_satisfied_eq in Hsatisfied.
  unfold variable_is in Hsatisfied. rewrite Hg in Hsatisfied.
  destruct Hsatisfied as [[_ Heq] | [_ [_ Heq]]]; discriminate Heq.
Qed.

Ltac member_tac :=
  vm_compute; repeat (first [ left; reflexivity | right ]).

Ltac not_assignable_tac ty_of_x empty :=
  run_tac;
  split;
  [ intros r relation y v [recorded [Hrecorded Hin]] _;
    apply lookup_in in Hrecorded; vm_compute in Hrecorded;
    repeat (destruct Hrecorded as [Hrecorded | Hrecorded];
            [ inversion Hrecorded; subst; clear Hrecorded | ]);
    [ | destruct Hrecorded ];
    vm_compute in Hin;
    repeat (destruct Hin as [Hin | Hin];
            [ inversion Hin; subst; clear Hin; eexists; vm_compute;
              reflexivity
            | ]);
    destruct Hin
  | intros statics [assign [_ [_ Hassigned]]];
    destruct (Hassigned (Name_var Brought_in.x) ty_of_x)
      as [v [_ Hsatisfied]];
    [ member_tac | vm_compute; reflexivity | ];
    empty statics assign v Hsatisfied ].

Ltac bottom_field_empty_at statics assign v Hsatisfied :=
  exact (bottom_field_empty _ _ _ Hsatisfied).

Ltac type_of_x_empty_at statics assign v Hsatisfied :=
  refine (type_of_x_not_at_seven statics _ v _ Hsatisfied);
  rewrite lookup_app;
  match goal with
  | |- match lookup _ ?tv with _ => _ end = _ =>
    let H := fresh in
    assert (H : lookup Brought_in.g tv
                = Some (Value_const (Naked_immediate 7)))
      by (vm_compute; reflexivity);
    rewrite H; reflexivity
  end.

Theorem brought_in_empty_not_assignable :
  brought_in_empty_not_assignable_statement.
Proof.
  intros choices ty [-> | ->] [-> | ->].
  - not_assignable_tac Brought_in.type_of_x type_of_x_empty_at.
  - not_assignable_tac bottom_field bottom_field_empty_at.
  - not_assignable_tac Brought_in.type_of_x type_of_x_empty_at.
  - not_assignable_tac bottom_field bottom_field_empty_at.
Qed.

(* How the instance comes about (not a statement of the Spec, which does
   not say it): at the run of the join, [x] is a variable brought in;
   the first extension of the last phase has its equation, of the type
   given; and the target answered has that type for it. *)
Lemma brought_in_empty_mechanism (choices : Join_env.choices)
    (ty : flambda_type) :
  either_test choices ->
  either_type ty ->
  (Brought_in.x, Value) ∈ run_imported choices ty
  ∧ (Name_var Brought_in.x, ty) ∈ run_extension choices ty 0
  ∧ ∃ (target : Typing_env.t) (analysis : Analysis.t unit),
      join choices ty = Some (target, analysis)
      ∧ Typing_env.find target (Name_var Brought_in.x) None = Some ty.
Proof.
  intros [-> | ->] [-> | ->];
    (split; [ member_tac | split; [ member_tac | ] ]);
    eexists; eexists; (split; [ vm_compute; reflexivity | ]);
    vm_compute; reflexivity.
Qed.

(* ======================================================================== *)
(* The type bottom itself                                                   *)
(* ======================================================================== *)

Theorem brought_in_bottom_refused : brought_in_bottom_refused_statement.
Proof.
  intros choices Hchoices.
  split; [ vm_compute; reflexivity | ]. split.
  - destruct Hchoices as [-> | ->];
      (eexists; eexists; split; [ vm_compute; reflexivity | ]);
      intros statics valuation [Hbottom _]; vm_compute in Hbottom;
      discriminate Hbottom.
  - intros [_ Huses].
    assert (Hlookup :
              ∃ binding_time_and_mode : Binding_time.With_name_mode.t,
                Keyed.lookup name_eqb (Name_var Brought_in.x)
                  (Typing_env.names_to_types (first_with (bottom Value)))
                = Some (bottom Value, binding_time_and_mode)).
    { eexists. vm_compute. reflexivity. }
    destruct Hlookup as [binding_time_and_mode Hlookup].
    assert (Hfirst :
              Typing_env.is_bottom (first_with (bottom Value)) = false).
    { vm_compute. reflexivity. }
    pose proof (Huses 0%nat _ (use_at_first (bottom Value)) Hfirst _ _ _
                  Hlookup) as Hnot.
    vm_compute in Hnot. discriminate Hnot.
Qed.
