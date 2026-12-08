(* The domain of the meet: the meets of heads.

   For a flat head and a mild head, in either order, in a plain
   environment: the meet of the two with a join that answers the
   environment of the meet where it joins two copies of it, and the
   meet with the join that forgets, answer alike. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetEnvAliasOfBlockProofs.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainWalk DomainDisjunction.
Import ListNotations.

(* ======================================================================== *)
(* Naked immediates                                                         *)
(* ======================================================================== *)

(* The meet of two heads that name no relation calls no meet and no
   join, and answers the environment given. *)
Lemma naked_immediate_simulated (choices : meet_choices)
    (mh1 mh2 : meet_expanded_head) (env : Meet_env.t)
    (h1 h2 : head_of_kind_naked_immediate)
    (answer : Meet_result.t head_of_kind_naked_immediate) :
  no_relation h1 = true -> no_relation h2 = true ->
  meet_head_of_kind_naked_immediate choices mh1 env h1 h2 = Some answer ->
  meet_head_of_kind_naked_immediate choices mh2 (erase env) h1 h2
  = Some (erase_result answer)
  /\ forall (r : meet_return_value head_of_kind_naked_immediate)
       (env' : Meet_env.t),
       answer = Meet_result.Ok r env' ->
       env' = env /\ no_relation (extract_value r h1 h2) = true.
Proof.
  destruct h1 as [imms1 rels1], h2 as [imms2 rels2].
  unfold no_relation. cbn [inverse_relations].
  destruct rels1; [ | discriminate ]. destruct rels2; [ | discriminate ].
  intros _ _ H.
  unfold meet_head_of_kind_naked_immediate in H |- *.
  destruct imms1 as [l1 | ], imms2 as [l2 | ]; cbn in H |- *;
    repeat match type of H with
           | context [Keyed.is_empty (Keyed.inter ?f ?a ?b)] =>
             destruct (Keyed.inter f a b) eqn:?; cbn in H |- *
           | context [Keyed.is_empty ?l] =>
             destruct (Keyed.is_empty l) eqn:?; cbn in H |- *
           | context [set_meet] => unfold set_meet in H |- *; cbn in H |- *
           | context [Keyed.all_among ?f ?a ?b] =>
             destruct (Keyed.all_among f a b) eqn:?; cbn in H |- *
           end;
    (injection H as <-; split; [ reflexivity | ]; intros r env' Hr;
     first [ discriminate Hr
           | injection Hr as <- <-; split; reflexivity ]).
Qed.

(* ======================================================================== *)
(* The immediates and the blocks of a variant                               *)
(* ======================================================================== *)

Lemma bare_is_flat (t : flambda_type) :
  bare_naked_immediate t = true -> flat t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty]; try discriminate.
  destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; exact H.
Qed.

Lemma to_type_mild (e : Expanded_type.t) :
  mild_x e = true -> mild (Expanded_type.to_type e) = true.
Proof.
  unfold mild_x, Expanded_type.to_type.
  destruct (Expanded_type.descr e) as [ | head | ].
  - intros _. apply flat_is_mild. apply unknown_is_flat.
  - destruct head; cbn; intros H; try reflexivity; exact H.
  - intros _. apply flat_is_mild. apply bottom_is_flat.
Qed.

(* A meet of two types answers only if they are of one kind. *)
Lemma meet_type_kinds (mh : meet_expanded_head) (env : Meet_env.t)
    (t1 t2 : flambda_type) (answer : Meet_result.t flambda_type) :
  Meet_env.meet_type env t1 t2 mh = Some answer ->
  kind_eqb (kind t1) (kind t2) = true.
Proof.
  unfold Meet_env.meet_type, Meet_env.meet.
  destruct (kind_eqb (kind t1) (kind t2)); [ reflexivity | ].
  cbn. discriminate.
Qed.

(* A mild type of the kind of a type of naked immediates with no name
   is flat. *)
Lemma mild_beside_bare (t1 t2 : flambda_type) :
  bare_naked_immediate t1 = true -> mild t2 = true ->
  kind_eqb (kind t1) (kind t2) = true \/ kind_eqb (kind t2) (kind t1) = true ->
  flat t2 = true.
Proof.
  destruct t1 as [ty1 | ty1 | k1 ty1 | ty1 | ty1]; try discriminate.
  intros _ Hmild Hkind.
  destruct t2 as [ty2 | ty2 | k2 ty2 | ty2 | ty2]; try reflexivity.
  - destruct Hkind as [Hkind | Hkind]; cbn in Hkind; discriminate Hkind.
  - destruct ty2 as [ | [head | s] | ]; try reflexivity. exact Hmild.
Qed.

(* A type that is neither input of a meet with a type of naked
   immediates with no name has no name. *)
Lemma new_beside_bare (t : flambda_type) (x1 e : Expanded_type.t) :
  bare_naked_immediate t = true ->
  Expanded_type.of_non_alias_type t = Some x1 ->
  same_sort x1 e -> flat_x e = true ->
  bare_naked_immediate (Expanded_type.to_type e) = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty]; try discriminate.
  unfold same_sort, flat_x, Expanded_type.to_type.
  destruct ty as [ | [head | s] | ]; cbn; intros _ Hx1;
    try discriminate Hx1; injection Hx1 as <-; cbn;
    destruct (Expanded_type.descr e) as [ | head' | ]; cbn;
    try (intros Hsort; exact (False_ind _ Hsort));
    destruct head'; cbn; try (intros Hsort; exact (False_ind _ Hsort)).
  intros _ Hflat. exact Hflat.
Qed.

(* What is said of the immediates of a variant: the type is mild, and
   has no name if [strict] holds. *)
Definition immediates_fine (strict : Prop)
    (immediates : Or_unknown.t flambda_type) : Prop :=
  match immediates with
  | Or_unknown.Known t =>
    mild t = true /\ (strict -> bare_naked_immediate t = true)
  | Or_unknown.Unknown => True
  end.

Definition bare_or_unknown (immediates : Or_unknown.t flambda_type) : Prop :=
  match immediates with
  | Or_unknown.Known t => bare_naked_immediate t = true
  | Or_unknown.Unknown => True
  end.

Lemma bare_or_unknown_fine (strict : Prop)
    (immediates : Or_unknown.t flambda_type) :
  bare_or_unknown immediates -> immediates_fine strict immediates.
Proof.
  destruct immediates as [t | ]; [ | intros _; exact I ].
  cbn. intros H. split; [ exact (bare_is_mild t H) | intros _; exact H ].
Qed.

Section Heads.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variables mh1 mh2 : meet_expanded_head.
Hypothesis Hjoin : join_keeps_two_scoped join.
Hypothesis Hmh : simulated mh1 mh2.

(* The immediates: those of one side have no name, and those of the
   other are mild. *)
Lemma immediates_simulated (strict : Prop)
    (imms1 imms2 : Or_unknown.t flambda_type) :
  (bare_or_unknown imms1 /\ immediates_fine strict imms2)
  \/ (immediates_fine strict imms1 /\ bare_or_unknown imms2) ->
  side_simulated (meet_unknown (meet mh1) is_obviously_bottom)
    (meet_unknown (meet mh2) is_obviously_bottom) (immediates_fine strict)
    imms1 imms2.
Proof.
  intros Hdom env answer Hinv H.
  assert (Hfine1 : immediates_fine strict imms1)
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (bare_or_unknown_fine _ _ H1) | exact H1 ]).
  assert (Hfine2 : immediates_fine strict imms2)
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (bare_or_unknown_fine _ _ H2) ]).
  unfold meet_unknown in H |- *.
  destruct imms1 as [t1 | ], imms2 as [t2 | ].
  - destruct (is_obviously_bottom t1), (is_obviously_bottom t2);
      cbn [andb] in H |- *; cbv beta iota in H |- *;
      try (injection H as <-; split; [ reflexivity | ];
           intros r env' Hr; discriminate Hr).
    unfold meet in H |- *.
    destruct (Meet_env.meet_type env t1 t2 mh1) as [met | ] eqn:Hmeet;
      [ | discriminate H ].
    pose proof (meet_type_kinds _ _ _ _ _ Hmeet) as Hkind.
    assert (Hflat : flat t1 = true /\ flat t2 = true).
    { destruct Hdom as [[Hbare [Hmild _]] | [[Hmild _] Hbare]];
        cbn in Hbare.
      - split; [ exact (bare_is_flat _ Hbare) | ].
        exact (mild_beside_bare _ _ Hbare Hmild (or_introl Hkind)).
      - split; [ | exact (bare_is_flat _ Hbare) ].
        exact (mild_beside_bare _ _ Hbare Hmild (or_intror Hkind)). }
    destruct Hflat as [Hflat1 Hflat2].
    destruct (meet_type_simulated mh1 mh2 Hmh env t1 t2 met Hinv
                (or_introl (conj Hflat1 (flat_is_mild _ Hflat2))) Hmeet)
      as [Hmeet2 Hpost].
    rewrite Hmeet2. cbn [option_map] in H |- *. injection H as <-.
    split; [ destruct met as [r | [ | | | t] env1]; reflexivity | ].
    intros r env' Hr.
    destruct met as [r0 | r0 env1]; [ discriminate Hr | ].
    destruct (Hpost r0 env1 eq_refl) as [Hinv' Hnew].
    assert (Hinv1 : inv env1)
      by exact (Hinv' (conj (or_intror Hflat2) (or_intror Hflat1))).
    destruct r0 as [ | | | t]; cbn [map_result] in Hr;
      injection Hr as <- <-; (split; [ exact Hinv1 | ]);
      cbn [extract_value]; try assumption.
    destruct (Hnew t eq_refl) as [e [-> [Hmild [Hflat [x1 [x2 Hsort]]]]]].
    destruct Hsort as [Hx1 [Hx2 [Hsort1 Hsort2]]].
    cbn. split; [ exact (to_type_mild _ Hmild) | ].
    intros Hstrict.
    destruct Hfine1 as [_ Hbare1].
    exact (new_beside_bare t1 x1 e (Hbare1 Hstrict) Hx1 Hsort1
             (Hflat Hflat1 Hflat2)).
  - destruct (is_obviously_bottom t1); injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      [ discriminate Hr | ].
    injection Hr as <- <-. split; [ exact Hinv | exact Hfine1 ].
  - destruct (is_obviously_bottom t2); injection H as <-;
      (split; [ reflexivity | ]); intros r env' Hr;
      [ discriminate Hr | ].
    injection Hr as <- <-. split; [ exact Hinv | exact Hfine2 ].
  - injection H as <-. split; [ reflexivity | ].
    intros r env' Hr. injection Hr as <- <-. split; [ exact Hinv | exact I ].
Qed.

(* The blocks, with the variable of the tag: where the blocks of one
   side are bottom the meet is bottom, and the meet of the rows is not
   called. *)
Definition blocks_side (j : join_scoped_envs) (mh : meet_expanded_head)
    (env : Meet_env.t)
    (left right : option variable * Or_unknown.t row_like_for_blocks)
    : option
        (Meet_result.t (option variable * Or_unknown.t row_like_for_blocks))
    :=
  combine_results2 env (meet_relation mh)
    (meet_unknown (meet_row_like_for_blocks j choices mh)
       row_like_for_blocks_is_bottom)
    (fst left) (fst right) (snd left) (snd right)
    (fun get_tag blocks => (get_tag, blocks)).

Definition bottom_blocks (blocks : Or_unknown.t row_like_for_blocks) : Prop :=
  exists b : row_like_for_blocks,
    blocks = Or_unknown.Known b /\ row_like_for_blocks_is_bottom b = true.

Lemma blocks_side_bottom
    (P : option variable * Or_unknown.t row_like_for_blocks -> Prop)
    (blocks1 blocks2 : Or_unknown.t row_like_for_blocks) :
  bottom_blocks blocks1 \/ bottom_blocks blocks2 ->
  side_simulated (blocks_side join mh1) (blocks_side forgetful_join mh2) P
    (None, blocks1) (None, blocks2)
  /\ forall (env env' : Meet_env.t)
       (r : meet_return_value
              (option variable * Or_unknown.t row_like_for_blocks)),
       blocks_side join mh1 env (None, blocks1) (None, blocks2)
       <> Some (Meet_result.Ok r env').
Proof.
  intros Hbottom.
  unfold side_simulated, blocks_side, combine_results2, meet_relation,
    meet_unknown.
  cbn [fst snd]. cbv beta iota.
  destruct Hbottom as [[b [-> Hb]] | [b [-> Hb]]].
  - destruct blocks2 as [b2 | ]; rewrite Hb; cbn [andb];
      [ destruct (row_like_for_blocks_is_bottom b2) | ];
      (split;
       [ intros env answer Hinv H; injection H as <-;
         split; [ reflexivity | intros r env' Hr; discriminate Hr ]
       | intros env env' r H; discriminate H ]).
  - destruct blocks1 as [b1 | ]; rewrite Hb;
      [ destruct (row_like_for_blocks_is_bottom b1); cbn [andb] | ];
      (split;
       [ intros env answer Hinv H; injection H as <-;
         split; [ reflexivity | intros r env' Hr; discriminate Hr ]
       | intros env env' r H; discriminate H ]).
Qed.

(* ----- Variants. --------------------------------------------------------- *)

(* What is said of the blocks of a variant: they are mild, and bottom
   if [strict] holds. *)
Definition blocks_fine (strict : Prop)
    (blocks : Or_unknown.t row_like_for_blocks) : Prop :=
  match blocks with
  | Or_unknown.Known b =>
    mild_row_like_for_blocks b = true
    /\ (strict -> row_like_for_blocks_is_bottom b = true)
  | Or_unknown.Unknown => ~ strict
  end.

Definition blocks_part_fine (strict : Prop)
    (part : option variable * Or_unknown.t row_like_for_blocks) : Prop :=
  fst part = None /\ blocks_fine strict (snd part).

Definition variant_parts : Type :=
  option variable * option variable * Or_unknown.t row_like_for_blocks
  * Or_unknown.t flambda_type * variant_extensions.

(* The parts of a variant that is mild, and flat if [strict] holds. *)
Definition parts_fine (strict : Prop) (parts : variant_parts) : Prop :=
  let '(is_int, get_tag, blocks, immediates, extensions) := parts in
  is_int = None /\ get_tag = None /\ blocks_fine strict blocks
  /\ immediates_fine strict immediates /\ extensions = No_extensions.

(* The parts of a flat variant. *)
Definition flat_parts (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks) : Prop :=
  bare_or_unknown immediates /\ bottom_blocks blocks.

Lemma bottom_blocks_fine (strict : Prop)
    (blocks : Or_unknown.t row_like_for_blocks) :
  bottom_blocks blocks -> blocks_fine strict blocks.
Proof.
  intros [b [-> Hb]]. cbn. split; [ | intros _; exact Hb ].
  destruct b as [known other mode].
  destruct known; [ | discriminate Hb ].
  destruct other; [ discriminate Hb | ]. reflexivity.
Qed.

Lemma flat_parts_fine (strict : Prop)
    (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks) :
  flat_parts immediates blocks ->
  parts_fine strict (None, None, blocks, immediates, No_extensions).
Proof.
  intros [Himmediates Hblocks]. cbn.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ exact (bottom_blocks_fine _ _ Hblocks) | ].
  split; [ exact (bare_or_unknown_fine _ _ Himmediates) | reflexivity ].
Qed.

Lemma variant_simulated (strict : Prop) (env : Meet_env.t)
    (blocks1 blocks2 : Or_unknown.t row_like_for_blocks)
    (imms1 imms2 : Or_unknown.t flambda_type)
    (answer : Meet_result.t variant_parts) :
  inv env ->
  (flat_parts imms1 blocks1
   /\ parts_fine strict (None, None, blocks2, imms2, No_extensions))
  \/ (parts_fine strict (None, None, blocks1, imms1, No_extensions)
      /\ flat_parts imms2 blocks2) ->
  meet_variant join choices mh1 env None None blocks1 imms1 None None blocks2
    imms2 No_extensions No_extensions
  = Some answer ->
  meet_variant forgetful_join choices mh2 (erase env) None None blocks1 imms1
    None None blocks2 imms2 No_extensions No_extensions
  = Some (erase_result answer)
  /\ forall (r : meet_return_value variant_parts) (env' : Meet_env.t),
       answer = Meet_result.Ok r env' ->
       inv env'
       /\ parts_fine strict
            (extract_value r (None, None, blocks1, imms1, No_extensions)
               (None, None, blocks2, imms2, No_extensions)).
Proof.
  intros Hinv Hdom H.
  assert (Hfine1 :
            parts_fine strict (None, None, blocks1, imms1, No_extensions))
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (flat_parts_fine _ _ _ H1) | exact H1 ]).
  assert (Hfine2 :
            parts_fine strict (None, None, blocks2, imms2, No_extensions))
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (flat_parts_fine _ _ _ H2) ]).
  assert (Himms :
            (bare_or_unknown imms1 /\ immediates_fine strict imms2)
            \/ (immediates_fine strict imms1 /\ bare_or_unknown imms2)).
  { destruct Hdom as [[[Hbare _] Hfine] | [Hfine [Hbare _]]].
    - left. split; [ exact Hbare | ].
      exact (proj1 (proj2 (proj2 (proj2 Hfine)))).
    - right. split; [ | exact Hbare ].
      exact (proj1 (proj2 (proj2 (proj2 Hfine)))). }
  assert (Hbottom : bottom_blocks blocks1 \/ bottom_blocks blocks2)
    by (destruct Hdom as [[[_ Hb] _] | [_ [_ Hb]]];
        [ left | right ]; exact Hb).
  destruct (blocks_side_bottom (blocks_part_fine strict) blocks1 blocks2
              Hbottom) as [Hblocks Hnever].
  unfold meet_variant, combine_results2, option_map in H |- *.
  cbn [meet_relation] in H |- *. cbv beta iota zeta in H |- *.
  destruct (meet_disjunction join choices mh1 _ _ _ _ env imms1
              (None, blocks1) No_extensions imms2 (None, blocks2)
              No_extensions) as [d | ] eqn:Hd in H; [ | discriminate H ].
  destruct (meet_disjunction_simulated join choices mh1 mh2
              (meet_unknown (meet mh1) is_obviously_bottom)
              (meet_unknown (meet mh2) is_obviously_bottom)
              (blocks_side join mh1) (blocks_side forgetful_join mh2)
              (fun _ =>
                 Or_unknown.Known (bottom (Naked_number Kind_naked_immediate)))
              (fun _ => (None, Or_unknown.Known row_like_for_blocks_bottom))
              (immediates_fine strict) (blocks_part_fine strict)
              (fun immediates part =>
                 immediates_fine strict immediates
                 /\ blocks_part_fine strict part)
              env imms1 imms2 (None, blocks1) (None, blocks2) d Hjoin Hmh Hinv
              (immediates_simulated strict imms1 imms2 Himms) Hblocks)
    as [Hd2 Hpost].
  - intros env0 env_a ra Hinv0 Ha1.
    destruct (immediates_simulated strict imms1 imms2 Himms env0 _ Hinv0 Ha1)
      as [_ Hposta].
    split; [ exact (proj2 (Hposta ra env_a eq_refl)) | ].
    split; [ reflexivity | ]. cbn.
    split; [ reflexivity | intros _; reflexivity ].
  - intros env0 env_b rb _ Hb1. exfalso. exact (Hnever _ _ _ Hb1).
  - intros env0 env_a env_b ra rb _ _ Hb1. exfalso.
    exact (Hnever _ _ _ Hb1).
  - exact Hd.
  - run2 Hd2.
    destruct d as [rd | rd envd]; cbn [erase_result map_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpost rd envd eq_refl) as [Hinvd Hnewd].
      destruct rd as [ | | | [[imms [get_tag blocks]] extensions]];
        cbn [map_result combine_meet_return_values extract_value] in H |- *;
        injection H as <-; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinvd | ]); cbn [extract_value];
        try assumption.
      destruct (Hnewd imms (get_tag, blocks) extensions eq_refl)
        as [[Himmsd [Hget_tag Hblocksd]] ->].
      cbn [fst snd] in Hget_tag, Hblocksd. subst get_tag.
      cbn. repeat split; assumption.
Qed.

(* ----- Values that are not null. ---------------------------------------- *)

(* What is said of a head that is not null: it is mild, and flat if
   [strict] holds. *)
Definition non_null_fine (strict : Prop) (head : head_of_kind_value_non_null)
    : Prop :=
  mild_head_of_kind_value_non_null head = true
  /\ (strict -> flat_non_null head = true).

Lemma flat_non_null_is_mild (head : head_of_kind_value_non_null) :
  flat_non_null head = true -> mild_head_of_kind_value_non_null head = true.
Proof.
  intros H.
  exact (flat_head_of_kind_value_is_mild
           (Head_of_kind_value (Ok head) Not_null) H).
Qed.

Lemma flat_non_null_fine (strict : Prop) (head : head_of_kind_value_non_null) :
  flat_non_null head = true -> non_null_fine strict head.
Proof.
  intros H. split; [ exact (flat_non_null_is_mild _ H) | intros _; exact H ].
Qed.

Lemma flat_variant_parts (is_int get_tag : option variable)
    (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) :
  flat_non_null
    (Variant is_int immediates get_tag blocks extensions is_unique)
  = true ->
  is_int = None /\ get_tag = None /\ extensions = No_extensions
  /\ flat_parts immediates blocks.
Proof.
  cbn [flat_non_null].
  destruct is_int; [ discriminate | ].
  destruct get_tag; [ discriminate | ].
  destruct blocks as [b | ]; [ | discriminate ].
  destruct extensions; [ | discriminate ].
  intros H. apply andb_true_iff in H. destruct H as [Hb Hi].
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ reflexivity | ]. split.
  - destruct immediates; [ exact Hi | exact I ].
  - exists b. split; [ reflexivity | exact Hb ].
Qed.

Lemma variant_fine_parts (strict : Prop) (is_int get_tag : option variable)
    (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) :
  non_null_fine strict
    (Variant is_int immediates get_tag blocks extensions is_unique)
  <-> parts_fine strict (is_int, get_tag, blocks, immediates, extensions).
Proof.
  split.
  - intros [Hmild Hflat].
    cbn [mild_head_of_kind_value_non_null] in Hmild.
    apply andb_true_iff in Hmild. destruct Hmild as [Hmild Hextensions].
    apply andb_true_iff in Hmild. destruct Hmild as [Hmild Hblocks].
    apply andb_true_iff in Hmild. destruct Hmild as [Hmild Hget_tag].
    apply andb_true_iff in Hmild. destruct Hmild as [His_int Himmediates].
    destruct is_int; [ discriminate His_int | ].
    destruct get_tag; [ discriminate Hget_tag | ].
    destruct extensions; [ | discriminate Hextensions ].
    cbn [parts_fine].
    split; [ reflexivity | ]. split; [ reflexivity | ]. split.
    + destruct blocks as [b | ].
      * split; [ exact Hblocks | ]. intros Hs.
        destruct (flat_variant_parts _ _ _ _ _ _ (Hflat Hs))
          as [_ [_ [_ [_ [b' [Hb' Hbottom]]]]]].
        injection Hb' as <-. exact Hbottom.
      * intros Hs.
        destruct (flat_variant_parts _ _ _ _ _ _ (Hflat Hs))
          as [_ [_ [_ [_ [b' [Hb' _]]]]]].
        discriminate Hb'.
    + split; [ | reflexivity ].
      destruct immediates as [t | ]; [ | exact I ].
      split; [ exact Himmediates | ]. intros Hs.
      destruct (flat_variant_parts _ _ _ _ _ _ (Hflat Hs))
        as [_ [_ [_ [Hbare _]]]].
      exact Hbare.
  - cbn [parts_fine]. intros [-> [-> [Hblocks [Himmediates ->]]]]. split.
    + cbn [mild_head_of_kind_value_non_null no_variable].
      destruct immediates as [t | ], blocks as [b | ];
        cbn in Himmediates, Hblocks.
      * destruct Himmediates as [Ht _]. destruct Hblocks as [Hb _].
        rewrite Ht, Hb. reflexivity.
      * destruct Himmediates as [Ht _]. rewrite Ht. reflexivity.
      * destruct Hblocks as [Hb _]. rewrite Hb. reflexivity.
      * reflexivity.
    + intros Hs. cbn [flat_non_null].
      destruct blocks as [b | ]; [ | exfalso; exact (Hblocks Hs) ].
      destruct Hblocks as [_ Hbottom]. rewrite (Hbottom Hs).
      destruct immediates as [t | ]; [ | reflexivity ].
      destruct Himmediates as [_ Hbare]. rewrite (Hbare Hs). reflexivity.
Qed.

Lemma unknown_type_flat (t : flambda_type) :
  is_obviously_unknown t = true -> flat t = true.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

Lemma unknown_type_no_alias (t : flambda_type) :
  is_obviously_unknown t = true -> get_alias_opt t = None.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

Lemma unknown_type_expanded (t : flambda_type) (x : Expanded_type.t) :
  is_obviously_unknown t = true ->
  Expanded_type.of_non_alias_type t = Some x ->
  Expanded_type.descr x = Unknown.
Proof.
  destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [head | s] | ]; cbn; intros H Hx;
    try discriminate H; injection Hx as <-; reflexivity.
Qed.

Lemma non_null_simulated (strict : Prop)
    (hd1 hd2 : head_of_kind_value_non_null) :
  (flat_non_null hd1 = true /\ non_null_fine strict hd2)
  \/ (non_null_fine strict hd1 /\ flat_non_null hd2 = true) ->
  side_simulated (meet_head_of_kind_value_non_null join choices mh1)
    (meet_head_of_kind_value_non_null forgetful_join choices mh2)
    (non_null_fine strict) hd1 hd2.
Proof.
  intros Hdom env answer Hinv H.
  assert (Hfine1 : non_null_fine strict hd1)
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (flat_non_null_fine _ _ H1) | exact H1 ]).
  assert (Hfine2 : non_null_fine strict hd2)
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (flat_non_null_fine _ _ H2) ]).
  destruct hd1 as [is_int1 imms1 get_tag1 blocks1 ext1 u1 | mode1
                  | k1 n1 mode1 | closures1 mode1 | strs1];
    destruct hd2 as [is_int2 imms2 get_tag2 blocks2 ext2 u2 | mode2
                    | k2 n2 mode2 | closures2 mode2 | strs2];
    try (destruct Hdom as [[Hf _] | [_ Hf]]; discriminate Hf);
    cbn [meet_head_of_kind_value_non_null] in H |- *;
    try (injection H as <-; split; [ reflexivity | ];
         intros r env' Hr; discriminate Hr).
  - (* Two variants. *)
    pose proof (proj1 (variant_fine_parts strict _ _ _ _ _ _) Hfine1)
      as Hparts1.
    pose proof (proj1 (variant_fine_parts strict _ _ _ _ _ _) Hfine2)
      as Hparts2.
    assert (Hdomv :
              (flat_parts imms1 blocks1
               /\ parts_fine strict (is_int2, get_tag2, blocks2, imms2, ext2))
              \/ (parts_fine strict (is_int1, get_tag1, blocks1, imms1, ext1)
                  /\ flat_parts imms2 blocks2)).
    { destruct Hdom as [[Hflat _] | [_ Hflat]]; [ left | right ]; split;
        try assumption;
        exact (proj2 (proj2 (proj2 (flat_variant_parts _ _ _ _ _ _ Hflat)))). }
    cbn [parts_fine] in Hparts1, Hparts2.
    destruct Hparts1 as [-> [-> [_ [_ ->]]]].
    destruct Hparts2 as [-> [-> [_ [_ ->]]]].
    unfold option_map in H |- *.
    destruct (meet_variant join choices mh1 env None None blocks1 imms1 None
                None blocks2 imms2 No_extensions No_extensions)
      as [v | ] eqn:Hv; [ | discriminate H ].
    destruct (variant_simulated strict env blocks1 blocks2 imms1 imms2 v Hinv
                Hdomv Hv) as [Hv2 Hpost].
    rewrite Hv2. injection H as <-.
    destruct v as [rv | rv envv]; cbn [erase_result map_result].
    + split; [ reflexivity | ]. intros r env' Hr. discriminate Hr.
    + destruct (Hpost rv envv eq_refl) as [Hinvv Hpartsv].
      destruct rv as [ | | | [[[[is_int get_tag] blocks] imms] ext]];
        cbn [map_result]; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinvv | ]); cbn [extract_value]; try assumption.
      exact (proj2 (variant_fine_parts strict _ _ _ _ _ _) Hpartsv).
  - (* A variant and a mutable block. *)
    destruct blocks1 as [[known other mode_left] | ];
      unfold meet_alloc_mode in H |- *;
      [ destruct mode_left, mode2 | ]; cbv beta iota in H |- *;
      injection H as <-; (split; [ reflexivity | ]);
      intros r env' Hr; injection Hr as <- <-;
      (split; [ exact Hinv | ]); cbn [extract_value];
      first [ exact Hfine2
            | split; [ reflexivity | intros Hs; exact (proj2 Hfine2 Hs) ] ].
  - (* A mutable block and a variant. *)
    destruct blocks2 as [[known other mode_right] | ];
      unfold meet_alloc_mode in H |- *;
      [ destruct mode1, mode_right | ]; cbv beta iota in H |- *;
      injection H as <-; (split; [ reflexivity | ]);
      intros r env' Hr; injection Hr as <- <-;
      (split; [ exact Hinv | ]); cbn [extract_value];
      first [ exact Hfine1
            | split; [ reflexivity | intros Hs; exact (proj2 Hfine1 Hs) ] ].
  - (* Two boxed numbers. *)
    destruct (boxable_number_eqb k1 k2);
      [ | injection H as <-; split; [ reflexivity | ];
          intros r env' Hr; discriminate Hr ].
    unfold combine_results2, meet in H |- *.
    destruct (Meet_env.meet_type env n1 n2 mh1) as [met | ] eqn:Hmeet;
      [ | discriminate H ].
    assert (Hunknown :
              is_obviously_unknown n1 = true \/ is_obviously_unknown n2 = true)
      by (destruct Hdom as [[Hf _] | [_ Hf]]; [ left | right ]; exact Hf).
    assert (Hdomt : types_in_domain n1 n2).
    { destruct Hunknown as [Hu | Hu].
      - left. split; [ exact (unknown_type_flat _ Hu) | exact (proj1 Hfine2) ].
      - right.
        split; [ exact (proj1 Hfine1) | exact (unknown_type_flat _ Hu) ]. }
    destruct (meet_type_simulated mh1 mh2 Hmh env n1 n2 met Hinv Hdomt Hmeet)
      as [Hmeet2 Hpost].
    rewrite Hmeet2.
    destruct met as [rm | rm env1]; cbn [erase_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpost rm env1 eq_refl) as [Hinv' Hnew].
      assert (Hinv1 : inv env1).
      { apply Hinv'. destruct Hunknown as [Hu | Hu]; split.
        - left. exact (unknown_type_no_alias _ Hu).
        - right. exact (unknown_type_flat _ Hu).
        - right. exact (unknown_type_flat _ Hu).
        - left. exact (unknown_type_no_alias _ Hu). }
      assert (Hnot_new : forall t : flambda_type, rm <> New_result t).
      { intros t ->.
        destruct (Hnew t eq_refl)
          as [e [_ [_ [_ [x1 [x2 [Hx1 [Hx2 [Hsort1 Hsort2]]]]]]]]].
        destruct Hunknown as [Hu | Hu].
        - unfold same_sort in Hsort1.
          rewrite (unknown_type_expanded _ _ Hu Hx1) in Hsort1. exact Hsort1.
        - unfold same_sort in Hsort2.
          rewrite (unknown_type_expanded _ _ Hu Hx2) in Hsort2. exact Hsort2. }
      unfold meet_alloc_mode in H |- *.
      destruct mode1, mode2; cbv beta iota in H |- *;
        destruct rm as [ | | | t];
        try (exfalso; exact (Hnot_new t eq_refl));
        cbn [combine_meet_return_values extract_value] in H |- *;
        injection H as <-; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinv1 | ]); cbn [extract_value];
        first [ exact Hfine1 | exact Hfine2 ].
Qed.

(* ----- Values. ----------------------------------------------------------- *)

Definition non_null_part_fine (strict : Prop)
    (non_null : or_unknown_or_bottom head_of_kind_value_non_null) : Prop :=
  match non_null with
  | Ok head => non_null_fine strict head
  | Unknown | Bottom => True
  end.

(* What is said of a head of kind value: it is mild, and flat if
   [strict] holds. *)
Definition value_fine (strict : Prop) (head : head_of_kind_value) : Prop :=
  mild_head_of_kind_value head = true
  /\ (strict -> flat_head_of_kind_value head = true).

Definition no_null_variable (i : is_null) : bool :=
  match i with
  | Maybe_null (Some _) => false
  | Not_null | Maybe_null None => true
  end.

Definition is_null_fine (strict : Prop) (i : is_null) : Prop :=
  strict -> no_null_variable i = true.

(* The two sides of the meet of two heads of kind value. *)
Definition non_null_side (j : join_scoped_envs) (mh : meet_expanded_head)
    : Meet_env.t ->
      or_unknown_or_bottom head_of_kind_value_non_null ->
      or_unknown_or_bottom head_of_kind_value_non_null ->
      option
        (Meet_result.t (or_unknown_or_bottom head_of_kind_value_non_null)) :=
  meet_or_unknown_or_bottom
    (fun env elt1 elt2 =>
       option_map
         (map_result
            (fun x : head_of_kind_value_non_null =>
               @Ok head_of_kind_value_non_null x))
         (meet_head_of_kind_value_non_null j choices mh env elt1 elt2)).

Definition is_null_side (mh : meet_expanded_head) (env : Meet_env.t)
    (is_null1 is_null2 : is_null) : option (Meet_result.t is_null) :=
  match is_null1, is_null2 with
  | Not_null, Not_null => Some (Meet_result.Bottom Both_inputs)
  | Not_null, Maybe_null _ => Some (Meet_result.Bottom Left_input)
  | Maybe_null _, Not_null => Some (Meet_result.Bottom Right_input)
  | Maybe_null is_null1, Maybe_null is_null2 =>
    option_map (map_result Maybe_null)
      (meet_relation mh env is_null1 is_null2)
  end.

Lemma value_fine_non_null (strict : Prop)
    (non_null : or_unknown_or_bottom head_of_kind_value_non_null)
    (i : is_null) :
  value_fine strict (Head_of_kind_value non_null i) ->
  non_null_part_fine strict non_null.
Proof.
  intros [Hmild Hflat].
  destruct non_null as [ | head | ]; [ exact I | | exact I ].
  split; [ exact Hmild | ].
  intros Hs. pose proof (Hflat Hs) as Hf.
  destruct i; [ exact Hf | discriminate Hf ].
Qed.

Lemma flat_no_null_variable
    (non_null : or_unknown_or_bottom head_of_kind_value_non_null)
    (i : is_null) :
  flat_head_of_kind_value (Head_of_kind_value non_null i) = true ->
  no_null_variable i = true.
Proof.
  destruct non_null as [ | head | ], i as [ | [x | ]]; cbn; intros H;
    try reflexivity; discriminate H.
Qed.

Lemma flat_value_fine (strict : Prop) (head : head_of_kind_value) :
  flat_head_of_kind_value head = true -> value_fine strict head.
Proof.
  intros H. split; [ | intros _; exact H ].
  exact (flat_head_of_kind_value_is_mild _ H).
Qed.

Lemma non_null_side_simulated (strict : Prop)
    (nn1 nn2 : or_unknown_or_bottom head_of_kind_value_non_null) :
  match nn1, nn2 with
  | Ok hd1, Ok hd2 =>
    (flat_non_null hd1 = true /\ non_null_fine strict hd2)
    \/ (non_null_fine strict hd1 /\ flat_non_null hd2 = true)
  | _, _ => True
  end ->
  non_null_part_fine strict nn1 -> non_null_part_fine strict nn2 ->
  side_simulated (non_null_side join mh1) (non_null_side forgetful_join mh2)
    (non_null_part_fine strict) nn1 nn2.
Proof.
  intros Hdom Hf1 Hf2 env answer Hinv H.
  unfold non_null_side, meet_or_unknown_or_bottom in H |- *.
  destruct nn1 as [ | hd1 | ], nn2 as [ | hd2 | ];
    try (injection H as <-; split; [ reflexivity | ];
         intros r env' Hr;
         first [ discriminate Hr
               | injection Hr as <- <-; split;
                 [ exact Hinv | assumption ] ]).
  unfold option_map in H |- *.
  destruct (meet_head_of_kind_value_non_null join choices mh1 env hd1 hd2)
    as [met | ] eqn:Hmeet; [ | discriminate H ].
  destruct (non_null_simulated strict hd1 hd2 Hdom env met Hinv Hmeet)
    as [Hmeet2 Hpost].
  rewrite Hmeet2. injection H as <-.
  destruct met as [r0 | r0 env1]; cbn [erase_result map_result].
  - split; [ reflexivity | ]. intros r env' Hr. discriminate Hr.
  - destruct (Hpost r0 env1 eq_refl) as [Hinv1 Hfine].
    destruct r0 as [ | | | hd]; cbn [map_result]; (split; [ reflexivity | ]);
      intros r env' Hr; injection Hr as <- <-; (split; [ exact Hinv1 | ]);
      cbn [extract_value] in Hfine |- *; assumption.
Qed.

Lemma is_null_side_simulated (strict : Prop) (in1 in2 : is_null) :
  no_null_variable in1 = true \/ no_null_variable in2 = true ->
  is_null_fine strict in1 -> is_null_fine strict in2 ->
  side_simulated (is_null_side mh1) (is_null_side mh2) (is_null_fine strict)
    in1 in2
  /\ forall (env env' : Meet_env.t) (r : meet_return_value is_null),
       is_null_side mh1 env in1 in2 = Some (Meet_result.Ok r env') ->
       env' = env
       /\ exists x1 x2 : option variable,
            in1 = Maybe_null x1 /\ in2 = Maybe_null x2.
Proof.
  intros Hno Hf1 Hf2.
  destruct in1 as [ | [v1 | ]], in2 as [ | [v2 | ]];
    try (destruct Hno as [Hno | Hno]; discriminate Hno);
    (split;
     [ intros env answer Hinv H; cbn in H |- *; injection H as <-;
       split; [ reflexivity | ];
       intros r env' Hr;
       first [ discriminate Hr
             | injection Hr as <- <-; split; [ exact Hinv | assumption ] ]
     | intros env env' r H; cbn in H;
       first [ discriminate H
             | injection H as <- <-; split; [ reflexivity | ];
               eexists; eexists; split; reflexivity ] ]).
Qed.

Lemma value_simulated (strict : Prop) (h1 h2 : head_of_kind_value) :
  (flat_head_of_kind_value h1 = true /\ value_fine strict h2)
  \/ (value_fine strict h1 /\ flat_head_of_kind_value h2 = true) ->
  side_simulated (meet_head_of_kind_value join choices mh1)
    (meet_head_of_kind_value forgetful_join choices mh2) (value_fine strict)
    h1 h2.
Proof.
  intros Hdom env answer Hinv H.
  assert (Hfine1 : value_fine strict h1)
    by (destruct Hdom as [[H1 _] | [H1 _]];
        [ exact (flat_value_fine _ _ H1) | exact H1 ]).
  assert (Hfine2 : value_fine strict h2)
    by (destruct Hdom as [[_ H2] | [_ H2]];
        [ exact H2 | exact (flat_value_fine _ _ H2) ]).
  destruct h1 as [nn1 in1], h2 as [nn2 in2].
  assert (Hdom_nn :
            match nn1, nn2 with
            | Ok hd1, Ok hd2 =>
              (flat_non_null hd1 = true /\ non_null_fine strict hd2)
              \/ (non_null_fine strict hd1 /\ flat_non_null hd2 = true)
            | _, _ => True
            end).
  { destruct nn1 as [ | hd1 | ], nn2 as [ | hd2 | ]; try exact I.
    destruct Hdom as [[Hflat _] | [_ Hflat]]; [ left | right ].
    - split; [ | exact (value_fine_non_null _ _ _ Hfine2) ].
      destruct in1; [ exact Hflat | discriminate Hflat ].
    - split; [ exact (value_fine_non_null _ _ _ Hfine1) | ].
      destruct in2; [ exact Hflat | discriminate Hflat ]. }
  pose proof (non_null_side_simulated strict nn1 nn2 Hdom_nn
                (value_fine_non_null _ _ _ Hfine1)
                (value_fine_non_null _ _ _ Hfine2)) as Ha.
  assert (Hno : no_null_variable in1 = true \/ no_null_variable in2 = true)
    by (destruct Hdom as [[Hflat _] | [_ Hflat]]; [ left | right ];
        exact (flat_no_null_variable _ _ Hflat)).
  destruct (is_null_side_simulated strict in1 in2 Hno
              (fun Hs => flat_no_null_variable _ _ (proj2 Hfine1 Hs))
              (fun Hs => flat_no_null_variable _ _ (proj2 Hfine2 Hs)))
    as [Hb Hbstill].
  cbn [meet_head_of_kind_value] in H |- *. cbv zeta in H |- *.
  unfold option_map in H |- *.
  destruct (meet_disjunction join choices mh1 _ _ _ _ env nn1 in1
              No_extensions nn2 in2 No_extensions) as [d | ] eqn:Hd in H;
    [ | discriminate H ].
  destruct (meet_disjunction_simulated join choices mh1 mh2
              (non_null_side join mh1) (non_null_side forgetful_join mh2)
              (is_null_side mh1) (is_null_side mh2) (fun _ => Bottom)
              (fun _ => Not_null) (non_null_part_fine strict)
              (is_null_fine strict)
              (fun non_null i =>
                 value_fine strict (Head_of_kind_value non_null i))
              env nn1 nn2 in1 in2 d Hjoin Hmh Hinv Ha Hb) as [Hd2 Hpost].
  - (* Only the value that is not null is left. *)
    intros env0 env_a ra Hinv0 Ha1.
    destruct (Ha env0 _ Hinv0 Ha1) as [_ Hposta].
    destruct (Hposta ra env_a eq_refl) as [_ Hnn].
    destruct (extract_value ra nn1 nn2) as [ | hd | ].
    + split; [ reflexivity | intros _; reflexivity ].
    + exact Hnn.
    + split; [ reflexivity | intros _; reflexivity ].
  - (* Only null is left. *)
    intros env0 env_b rb Hinv0 Hb1.
    destruct (Hb env0 _ Hinv0 Hb1) as [_ Hpostb].
    destruct (Hpostb rb env_b eq_refl) as [_ Hin].
    split; [ reflexivity | ]. intros Hs. pose proof (Hin Hs) as Hno'.
    destruct (extract_value rb in1 in2) as [ | [x | ]];
      [ reflexivity | discriminate Hno' | reflexivity ].
  - (* Both are left: the flat head has, for the value that is not
       null, unknown or bottom. *)
    intros env0 env_a env_b ra rb Hinv0 Ha1 Hb1.
    destruct (Hbstill _ _ _ Hb1) as [-> [x1 [x2 [-> ->]]]].
    unfold non_null_side, meet_or_unknown_or_bottom in Ha1.
    destruct nn1 as [ | hd1 | ], nn2 as [ | hd2 | ]; try discriminate Ha1;
      try (exfalso; destruct Hdom as [[Hf _] | [_ Hf]]; discriminate Hf);
      injection Ha1 as <- <-;
      (split; [ reflexivity | ]); (split; [ reflexivity | ]);
      unfold is_null_side, meet_relation in Hb1;
      destruct x1 as [v1 | ], x2 as [v2 | ];
      try (exfalso; destruct Hdom as [[Hf _] | [_ Hf]]; discriminate Hf);
      cbn in Hb1; injection Hb1 as <-; cbn [extract_value];
      (split;
       [ first [ reflexivity | exact (proj1 Hfine1) | exact (proj1 Hfine2) ]
       | intros Hs;
         first [ reflexivity | exact (proj2 Hfine1 Hs)
               | exact (proj2 Hfine2 Hs) ] ]).
  - exact Hd.
  - run2 Hd2.
    destruct d as [rd | rd envd]; cbn [erase_result map_result];
      cbv beta iota in H |- *.
    + injection H as <-. split; [ reflexivity | ].
      intros r env' Hr. discriminate Hr.
    + destruct (Hpost rd envd eq_refl) as [Hinvd Hnewd].
      destruct rd as [ | | | [[nn i] extensions]]; cbn [map_result] in H |- *;
        injection H as <-; (split; [ reflexivity | ]);
        intros r env' Hr; injection Hr as <- <-;
        (split; [ exact Hinvd | ]); cbn [extract_value]; try assumption.
      exact (proj1 (Hnewd nn i extensions eq_refl)).
Qed.

End Heads.
