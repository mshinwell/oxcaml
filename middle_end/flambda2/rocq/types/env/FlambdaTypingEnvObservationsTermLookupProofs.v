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




(* Proofs of the statements of FlambdaTypingEnvObservationsTermLookupSpec.v.
   Nothing here needs review.

   [Aliases.get_canonical_element_exn] answers the canonical element
   where it may be used, and otherwise an earliest alias at the least
   name mode that has one (earliest_alias and no_alias of
   FlambdaEnvAliasesProofs.v). The candidates and the order on them
   are the same in the two environments where [P] holds of the
   aliases; where no two candidates are equally early, the earliest
   is one name. The invariant and the order of the canonical elements
   give that premise. The statements about [tie_env], [inv_tie_env]
   and [symbol_mode_env] are proved by computation. *)

From Stdlib Require Import ZArith List Bool Lia Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaCodeAgeRelation
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvObservationsSpec
  FlambdaTypingEnvObservationsProofs FlambdaTypingEnvObservationsKeptProofs
  FlambdaMeetEnvObservationsProofs FlambdaTypingEnvObservationsTermLookupSpec.
Import ListNotations.

(* ======================================================================== *)
(* The candidates and the order, at an environment                          *)
(* ======================================================================== *)

Definition candidate (t : Typing_env.t) (ce : simple) (order : Name_mode.t)
    (n : name) : Prop :=
  alias_candidate (Typing_env.names_to_types t) (Typing_env.aliases t) ce
    (Typing_env.min_binding_time t) order n.

Definition earlier (t : Typing_env.t) (n n' : name) : bool :=
  Aliases.name_defined_earlier (Typing_env.binding_time_resolver t)
    (Typing_env.names_to_types t) n n'.

(* No two different candidates at one name mode, among the aliases of
   [ce], are equally early. *)
Definition no_tie (t : Typing_env.t) (ce : simple) : Prop :=
  ∀ (order : Name_mode.t) (n n' : name),
    candidate t ce order n -> candidate t ce order n' -> n <> n' ->
    earlier t n n' = true ∨ earlier t n' n = true.

(* The binding time of the entry of a name, if it has one. *)
Definition vbt (t : Typing_env.t) (n : name) : option Z :=
  option_map (fun e => Binding_time.With_name_mode.binding_time (snd e))
    (Keyed.lookup name_eqb n (Typing_env.names_to_types t)).


(* ======================================================================== *)
(* Facts on name modes, names and binding times                             *)
(* ======================================================================== *)

(* Whether a name mode is at least another is decided. *)
Lemma at_least_dec (a b : Name_mode.t) :
  name_mode_at_least a b ∨ ~ name_mode_at_least a b.
Proof.
  destruct a, b; unfold name_mode_at_least; cbn;
    first [ left; eexists; split; [ reflexivity | lia ]
          | right; intros (c & E & L); injection E as <-; lia ].
Qed.

(* Two name modes each at least the other are equal. *)
Lemma at_least_antisym (a b : Name_mode.t) :
  name_mode_at_least a b -> name_mode_at_least b a -> a = b.
Proof.
  destruct a, b; unfold name_mode_at_least; cbn;
    intros (c1 & E1 & L1) (c2 & E2 & L2);
    first [ reflexivity | injection E1 as <-; lia | injection E2 as <-; lia ].
Qed.

(* The normal name mode is at least every name mode. *)
Lemma at_least_normal (b : Name_mode.t) :
  name_mode_at_least Name_mode.Normal b.
Proof.
  destruct b; unfold name_mode_at_least; cbn; eexists; split;
    [ reflexivity | lia | reflexivity | lia | reflexivity | lia ].
Qed.

(* Equality of names is decided. *)
Lemma name_eq_dec (n n' : name) : n = n' ∨ n <> n'.
Proof.
  destruct n as [a | a], n' as [b | b];
    try (right; discriminate);
    (destruct (Pos.eq_dec a b) as [-> | Hne];
     [ left; reflexivity | right; intros Hsame; injection Hsame; exact Hne ]).
Qed.

(* The binding time and name mode of a variable, from its entry and
   the least binding time. *)
Lemma btm_var (t : Typing_env.t) (v : variable) :
  Typing_env.binding_time_and_mode t (Name_var v)
  = option_map
      (fun e =>
         Binding_time.With_name_mode.create
           (Binding_time.With_name_mode.binding_time (snd e))
           (Binding_time.With_name_mode.scoped_name_mode (snd e)
              (Typing_env.min_binding_time t)))
      (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t)).
Proof.
  unfold Typing_env.binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t))
    as [[ty b] | ]; cbn; [ destruct (Typing_env.is_bottom t) | ];
    reflexivity.
Qed.

(* The binding time of the entry of a variable that has [P] is the
   same on the two sides (part 4). *)
Lemma vbt_same (P : name -> Prop) (t1 t2 : Typing_env.t) (v : variable) :
  same_observations_on P t1 t2 -> P (Name_var v) ->
  vbt t1 (Name_var v) = vbt t2 (Name_var v).
Proof.
  intros Hsame Hv.
  unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & _ & Hpart4 & _).
  specialize (Hpart4 _ Hv). rewrite !btm_var in Hpart4. unfold vbt.
  destruct (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t1)),
    (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t2));
    exact Hpart4.
Qed.

(* The name mode in scope that the aliases compute for a name that has
   [P] is the same on the two sides (parts 3 and 18). *)
Lemma compute_mode_same (P : name -> Prop) (t1 t2 : Typing_env.t)
    (n : name) :
  same_observations_on P t1 t2 -> P n ->
  Aliases.compute_name_mode (Typing_env.names_to_types t1) (simple_of_name n)
    (Typing_env.min_binding_time t1)
  = Aliases.compute_name_mode (Typing_env.names_to_types t2)
      (simple_of_name n) (Typing_env.min_binding_time t2).
Proof.
  intros Hsame Hn. unfold_same_observations_in Hsame.
  destruct Hsame as (_ & _ & Hpart3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & Hpart18).
  destruct n as [v | m]; [ | reflexivity ].
  specialize (Hpart3 _ Hn). rewrite !btm_var in Hpart3.
  unfold Aliases.compute_name_mode, Aliases.binding_time_and_name_mode.
  cbn [simple_of_name].
  destruct (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t1))
    as [[ty1 b1] | ],
    (Keyed.lookup name_eqb (Name_var v) (Typing_env.names_to_types t2))
    as [[ty2 b2] | ];
    cbn in Hpart3; try discriminate Hpart3.
  - injection Hpart3 as Hpart3. exact Hpart3.
  - rewrite Hpart18. reflexivity.
Qed.

(* The order on two variables reads only the binding times of their
   entries. *)
Lemma earlier_var_same (t1 t2 : Typing_env.t) (a b : variable) :
  vbt t1 (Name_var a) = vbt t2 (Name_var a) ->
  vbt t1 (Name_var b) = vbt t2 (Name_var b) ->
  earlier t1 (Name_var a) (Name_var b) = earlier t2 (Name_var a) (Name_var b).
Proof.
  unfold vbt, earlier, Aliases.name_defined_earlier,
    Typing_env.binding_time_resolver.
  cbn.
  destruct (Pos.eqb a b); [ intros; reflexivity | ].
  cbn.
  destruct (Keyed.lookup name_eqb (Name_var a) (Typing_env.names_to_types t1))
    as [[ty1 b1] | ],
    (Keyed.lookup name_eqb (Name_var a) (Typing_env.names_to_types t2))
    as [[ty2 b2] | ],
    (Keyed.lookup name_eqb (Name_var b) (Typing_env.names_to_types t1))
    as [[ty3 b3] | ],
    (Keyed.lookup name_eqb (Name_var b) (Typing_env.names_to_types t2))
    as [[ty4 b4] | ];
    cbn; intros Ha Hb; try discriminate Ha; try discriminate Hb;
    try (injection Ha as Ha); try (injection Hb as Hb);
    rewrite ?Ha, ?Hb; reflexivity.
Qed.

(* The order on two names that have [P] is the same on the two sides. *)
Lemma earlier_same (P : name -> Prop) (t1 t2 : Typing_env.t) (n n' : name) :
  same_observations_on P t1 t2 -> P n -> P n' ->
  earlier t1 n n' = earlier t2 n n'.
Proof.
  intros Hsame Hn Hn'.
  destruct n as [a | s], n' as [b | s'].
  - apply earlier_var_same; [ exact (vbt_same P t1 t2 a Hsame Hn)
                            | exact (vbt_same P t1 t2 b Hsame Hn') ].
  - unfold earlier.
    rewrite (proj2 (symbol_earlier _ (Typing_env.binding_time_resolver t1)
                      (Typing_env.names_to_types t1) s' a (Name_var a))),
      (proj2 (symbol_earlier _ (Typing_env.binding_time_resolver t2)
                (Typing_env.names_to_types t2) s' a (Name_var a))).
    reflexivity.
  - unfold earlier.
    rewrite (proj1 (symbol_earlier _ (Typing_env.binding_time_resolver t1)
                      (Typing_env.names_to_types t1) s b (Name_var b))),
      (proj1 (symbol_earlier _ (Typing_env.binding_time_resolver t2)
                (Typing_env.names_to_types t2) s b (Name_var b))).
    reflexivity.
  - unfold earlier.
    rewrite (proj2 (symbol_earlier _ (Typing_env.binding_time_resolver t1)
                      (Typing_env.names_to_types t1) s' xH
                      (Name_symbol s))),
      (proj2 (symbol_earlier _ (Typing_env.binding_time_resolver t2)
                (Typing_env.names_to_types t2) s' xH (Name_symbol s))).
    reflexivity.
Qed.

(* A name with an entry in the aliases of an element is listed among
   them. *)
Lemma listed_of_lookup (a : Aliases.t) (ce : simple) (n : name)
    (order : Name_mode.t) :
  Keyed.lookup name_eqb n (Aliases.get_aliases_of_canonical_element a ce)
  = Some order ->
  listed_alias a ce n.
Proof.
  intros Hl. unfold listed_alias, Aliases.Aliases_of_canonical_element.mem,
    Keyed.is_bound.
  rewrite Hl. reflexivity.
Qed.

(* A candidate is listed among the aliases. *)
Lemma listed_of_candidate (t : Typing_env.t) (ce : simple)
    (order : Name_mode.t) (n : name) :
  candidate t ce order n -> listed_alias (Typing_env.aliases t) ce n.
Proof. intros [Hl _]. exact (listed_of_lookup _ _ _ _ Hl). Qed.

(* A name is a candidate in [t1] exactly when it is one in [t2], where
   [P] holds of every alias of [ce]. *)
Lemma candidate_same (P : name -> Prop) (t1 t2 : Typing_env.t) (ce : simple)
    (order : Name_mode.t) (n : name) :
  same_observations_on P t1 t2 ->
  (∀ n : name, listed_alias (Typing_env.aliases t1) ce n -> P n) ->
  candidate t1 ce order n <-> candidate t2 ce order n.
Proof.
  intros Hsame Hal.
  pose proof Hsame as Hsame'.
  unfold_same_observations_in Hsame'.
  destruct Hsame' as (_ & _ & _ & _ & _ & _ & Hpart7 & Hpart8 & _).
  pose proof (get_aliases_same _ _ Hpart7 Hpart8 ce n) as Hl.
  unfold candidate, alias_candidate. rewrite Hl.
  split; intros [Hlk Hm]; split; try exact Hlk.
  - assert (Hn : P n)
      by (apply Hal; apply (listed_of_lookup _ _ _ order); rewrite Hl;
          exact Hlk).
    destruct Hm as [Hm | Hm]; [ left; exact Hm | right ].
    rewrite <- (compute_mode_same P t1 t2 n Hsame Hn). exact Hm.
  - assert (Hn : P n)
      by (apply Hal; apply (listed_of_lookup _ _ _ order); rewrite Hl;
          exact Hlk).
    destruct Hm as [Hm | Hm]; [ left; exact Hm | right ].
    rewrite (compute_mode_same P t1 t2 n Hsame Hn). exact Hm.
Qed.

(* [Aliases.canonical] answers the same on the two sides (part 6). *)
Lemma canonical_same (t1 t2 : Typing_env.t) (s : simple) :
  same_lookups name_eqb (Aliases.canonical_elements (Typing_env.aliases t1))
    (Aliases.canonical_elements (Typing_env.aliases t2)) ->
  Aliases.canonical (Typing_env.aliases t1) s
  = Aliases.canonical (Typing_env.aliases t2) s.
Proof.
  intros Hpart6. unfold Aliases.canonical.
  destruct (name_of_simple s) as [n | ]; [ rewrite Hpart6 | ]; reflexivity.
Qed.


(* ======================================================================== *)
(* The choice of the canonical element                                      *)
(* ======================================================================== *)

(* [Aliases.get_canonical_element_exn] answers the same on the two
   environments. [P] is asked of the name of the canonical element of
   [s] (its name mode is read where [s] is not canonical) and of every
   alias of that canonical element (their name modes and binding times
   are read). The premise that no two candidates are equally early is
   asked of [t1] only, and only where the canonical element may not be
   used. *)
Lemma gce_same (P : name -> Prop) (t1 t2 : Typing_env.t) (s : simple)
    (nm mn : Name_mode.t) :
  same_observations_on P t1 t2 ->
  (∀ n : name,
     name_of_simple (canonical_element_of (Typing_env.aliases t1) s)
     = Some n ->
     P n) ->
  (∀ n : name,
     listed_alias (Typing_env.aliases t1)
       (canonical_element_of (Typing_env.aliases t1) s) n ->
     P n) ->
  (~ name_mode_at_least
       (canonical_name_mode (Typing_env.names_to_types t1)
          (Typing_env.aliases t1) s nm (Typing_env.min_binding_time t1))
       mn ->
   no_tie t1 (canonical_element_of (Typing_env.aliases t1) s)) ->
  Aliases.get_canonical_element_exn (Typing_env.binding_time_resolver t1)
    (Typing_env.names_to_types t1) (Typing_env.aliases t1) s nm mn
    (Typing_env.min_binding_time t1)
  = Aliases.get_canonical_element_exn (Typing_env.binding_time_resolver t2)
      (Typing_env.names_to_types t2) (Typing_env.aliases t2) s nm mn
      (Typing_env.min_binding_time t2).
Proof.
  intros Hsame Hce Hal Htie.
  pose proof Hsame as Hsame'.
  unfold_same_observations_in Hsame'.
  destruct Hsame' as (_ & _ & _ & _ & _ & Hpart6 & _).
  assert (Hce2 :
    canonical_element_of (Typing_env.aliases t2) s
    = canonical_element_of (Typing_env.aliases t1) s)
    by (symmetry; exact (canonical_element_of_same t1 t2 s Hpart6)).
  assert (Hcnm :
    canonical_name_mode (Typing_env.names_to_types t1)
      (Typing_env.aliases t1) s nm (Typing_env.min_binding_time t1)
    = canonical_name_mode (Typing_env.names_to_types t2)
        (Typing_env.aliases t2) s nm (Typing_env.min_binding_time t2)).
  { unfold canonical_name_mode. rewrite (canonical_same t1 t2 s Hpart6).
    destruct (Aliases.canonical (Typing_env.aliases t2) s) as [ | c ] eqn:Ec;
      [ reflexivity | ].
    assert (Hc : canonical_element_of (Typing_env.aliases t1) s = c)
      by (unfold canonical_element_of;
          rewrite (canonical_same t1 t2 s Hpart6), Ec; reflexivity).
    destruct c as [x | m | k]; [ | reflexivity | reflexivity ].
    exact (compute_mode_same P t1 t2 (Name_var x) Hsame
             (Hce _ (f_equal name_of_simple Hc))). }
  destruct (at_least_dec
              (canonical_name_mode (Typing_env.names_to_types t1)
                 (Typing_env.aliases t1) s nm
                 (Typing_env.min_binding_time t1))
              mn) as [Hat | Hnot].
  - rewrite (canonical_at_mode _ (Typing_env.binding_time_resolver t1) _ _ _ _
               _ _ Hat).
    rewrite Hcnm in Hat.
    rewrite (canonical_at_mode _ (Typing_env.binding_time_resolver t2) _ _ _ _
               _ _ Hat).
    rewrite Hce2. reflexivity.
  - assert (Hnot2 :
      ~ name_mode_at_least
          (canonical_name_mode (Typing_env.names_to_types t2)
             (Typing_env.aliases t2) s nm (Typing_env.min_binding_time t2))
          mn)
      by (rewrite <- Hcnm; exact Hnot).
    specialize (Htie Hnot).
    destruct (Aliases.get_canonical_element_exn
                (Typing_env.binding_time_resolver t1)
                (Typing_env.names_to_types t1) (Typing_env.aliases t1) s nm mn
                (Typing_env.min_binding_time t1)) as [a1 | ] eqn:E1,
      (Aliases.get_canonical_element_exn
         (Typing_env.binding_time_resolver t2)
         (Typing_env.names_to_types t2) (Typing_env.aliases t2) s nm mn
         (Typing_env.min_binding_time t2)) as [a2 | ] eqn:E2.
    + destruct (earliest_alias _ _ _ _ _ _ _ _ _ Hnot E1)
        as (n1 & o1 & -> & Ho1 & C1 & M1).
      destruct (earliest_alias _ _ _ _ _ _ _ _ _ Hnot2 E2)
        as (n2 & o2 & -> & Ho2 & C2 & M2).
      rewrite Hce2 in C2, M2.
      assert (C2' :
        candidate t1 (canonical_element_of (Typing_env.aliases t1) s) o2 n2)
        by (apply (candidate_same P t1 t2 _ _ _ Hsame Hal); exact C2).
      assert (C1' :
        candidate t2 (canonical_element_of (Typing_env.aliases t1) s) o1 n1)
        by (apply (candidate_same P t1 t2 _ _ _ Hsame Hal); exact C1).
      destruct (M1 n2 o2 Ho2 C2') as [Ho21 Hne21].
      destruct (M2 n1 o1 Ho1 C1') as [Ho12 Hne12].
      assert (Eo : o1 = o2) by (apply at_least_antisym; assumption).
      subst o2.
      specialize (Hne21 eq_refl). specialize (Hne12 eq_refl).
      destruct (name_eq_dec n1 n2) as [-> | Hn]; [ reflexivity | exfalso ].
      assert (P1 : P n1) by (apply Hal; exact (listed_of_candidate _ _ _ _ C1)).
      assert (P2 : P n2)
        by (apply Hal; exact (listed_of_candidate _ _ _ _ C2')).
      change (earlier t2 n1 n2 = false) in Hne12.
      change (earlier t1 n2 n1 = false) in Hne21.
      rewrite <- (earlier_same P t1 t2 n1 n2 Hsame P1 P2) in Hne12.
      destruct (Htie o1 n1 n2 C1 C2' Hn) as [E | E]; congruence.
    + exfalso.
      destruct (earliest_alias _ _ _ _ _ _ _ _ _ Hnot E1)
        as (n1 & o1 & _ & Ho1 & C1 & _).
      apply (proj1 (no_alias _ _ _ _ _ _ _ _ Hnot2) E2 n1 o1 Ho1).
      rewrite Hce2.
      apply (candidate_same P t1 t2 _ _ _ Hsame Hal). exact C1.
    + exfalso.
      destruct (earliest_alias _ _ _ _ _ _ _ _ _ Hnot2 E2)
        as (n2 & o2 & _ & Ho2 & C2 & _).
      rewrite Hce2 in C2.
      apply (proj1 (no_alias _ _ _ _ _ _ _ _ Hnot) E1 n2 o2 Ho2).
      apply (candidate_same P t1 t2 _ _ _ Hsame Hal). exact C2.
    + reflexivity.
Qed.


(* ======================================================================== *)
(* The type and the name mode of the simple                                 *)
(* ======================================================================== *)

(* The entry of the symbol [m], if it has one, has the binding time and
   the name mode of symbols: [symbols_recorded] at one symbol. *)
Definition symbol_entry_recorded (t : Typing_env.t) (m : symbol) : Prop :=
  ∀ e : flambda_type * Binding_time.With_name_mode.t,
    Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types t)
    = Some e ->
    snd e = Binding_time.With_name_mode.symbols.

(* [symbols_recorded] gives [symbol_entry_recorded] at every symbol. *)
Lemma symbol_entry_recorded_of (t : Typing_env.t) (m : symbol) :
  symbols_recorded t -> symbol_entry_recorded t m.
Proof. intros Hsame [ty b] E. exact (Hsame m ty b E). Qed.

(* The type and the binding time and name mode that
   [Typing_env.type_simple_in_term_exn] starts from. *)
Definition source (t : Typing_env.t) (s : simple)
    : option (flambda_type * Binding_time.With_name_mode.t) :=
  match s with
  | Var x => Typing_env.find_with_binding_time_and_mode t (Name_var x) None
  | Symbol m =>
    Typing_env.find_with_binding_time_and_mode t (Name_symbol m) None
  | Const c => Some (type_for_const c, Binding_time.With_name_mode.consts)
  end.

(* [Typing_env.type_simple_in_term_exn] from [source] and
   [Aliases.get_canonical_element_exn]. *)
Lemma type_simple_eq (t : Typing_env.t) (mm : option Name_mode.t)
    (s : simple) :
  Typing_env.type_simple_in_term_exn t mm s
  = match source t s with
    | None => None
    | Some (ty, b) =>
      Some
        (match
           Aliases.get_canonical_element_exn
             (Typing_env.binding_time_resolver t)
             (Typing_env.names_to_types t) (Typing_env.aliases t) s
             (Binding_time.With_name_mode.name_mode b)
             (match mm with
              | None => Binding_time.With_name_mode.name_mode b
              | Some name_mode => name_mode
              end)
             (Typing_env.min_binding_time t)
         with
         | None => None
         | Some alias => Some (alias_type_of (kind ty) alias, alias)
         end)
    end.
Proof.
  unfold Typing_env.type_simple_in_term_exn, source.
  destruct s as [x | m | c].
  - destruct (Typing_env.find_with_binding_time_and_mode t (Name_var x) None)
      as [[ty b] | ]; reflexivity.
  - destruct (Typing_env.find_with_binding_time_and_mode t (Name_symbol m)
                None) as [[ty b] | ]; reflexivity.
  - reflexivity.
Qed.

(* [Typing_env.find] is the type of
   [Typing_env.find_with_binding_time_and_mode]. *)
Lemma find_fst (t : Typing_env.t) (n : name) :
  Typing_env.find t n None
  = option_map fst (Typing_env.find_with_binding_time_and_mode t n None).
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode.
  destruct (Typing_env.find_with_binding_time_and_mode' t n None)
    as [[ty b] | ]; reflexivity.
Qed.

(* Where the entry of a symbol is recorded, the binding time and name
   mode found for it are those of symbols. *)
Lemma find_btm_symbol (t : Typing_env.t) (m : symbol) :
  symbol_entry_recorded t m ->
  option_map snd
    (Typing_env.find_with_binding_time_and_mode t (Name_symbol m) None)
  = option_map (fun _ => Binding_time.With_name_mode.symbols)
      (Typing_env.find_with_binding_time_and_mode t (Name_symbol m) None).
Proof.
  intros Hrec.
  unfold Typing_env.find_with_binding_time_and_mode,
    Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb (Name_symbol m)
              (Typing_env.names_to_types t)) as [[ty b] | ] eqn:E.
  - specialize (Hrec _ E). cbn in Hrec. subst b.
    destruct (Typing_env.is_bottom t); reflexivity.
  - destruct (among m (Typing_env.defined_symbols t)
              && Typing_env.check_optional_kind_matches
                   (fst Typing_env.initial_symbol_type) None);
      reflexivity.
Qed.

(* The type and the binding time and name mode of the simple are the
   same: [P] at the name of [s] (parts 1, 3 and 4); for a symbol, its
   entry is recorded on both sides (the observations do not see the
   binding time and name mode stored for a symbol). *)
Lemma source_same (P : name -> Prop) (t1 t2 : Typing_env.t) (s : simple) :
  same_observations_on P t1 t2 ->
  (∀ n : name, name_of_simple s = Some n -> P n) ->
  (∀ m : symbol,
     s = Symbol m -> symbol_entry_recorded t1 m ∧ symbol_entry_recorded t2 m) ->
  source t1 s = source t2 s.
Proof.
  intros Hsame Hs Hrec. unfold_same_observations_in Hsame.
  destruct Hsame as (Hpart1 & _ & Hpart3 & Hpart4 & _).
  destruct s as [x | m | c]; [ | | reflexivity ]; unfold source.
  - specialize (Hpart1 _ (Hs _ eq_refl)). specialize (Hpart3 _ (Hs _ eq_refl)).
    specialize (Hpart4 _ (Hs _ eq_refl)).
    rewrite !find_fst in Hpart1.
    cbn [Typing_env.binding_time_and_mode] in Hpart3, Hpart4.
    destruct (Typing_env.find_with_binding_time_and_mode t1 (Name_var x) None)
      as [[ty1 b1] | ],
      (Typing_env.find_with_binding_time_and_mode t2 (Name_var x) None)
      as [[ty2 b2] | ];
      cbn in Hpart1, Hpart3, Hpart4; try discriminate Hpart1; [ | reflexivity ].
    injection Hpart1 as ->.
    injection Hpart3 as Hpart3.
    injection Hpart4 as Hpart4.
    destruct b1, b2; cbn in Hpart3, Hpart4; subst; reflexivity.
  - specialize (Hpart1 _ (Hs _ eq_refl)).
    destruct (Hrec m eq_refl) as [R1 R2].
    pose proof (find_btm_symbol t1 m R1) as B1.
    pose proof (find_btm_symbol t2 m R2) as B2.
    rewrite !find_fst in Hpart1.
    destruct (Typing_env.find_with_binding_time_and_mode t1 (Name_symbol m)
                None) as [[ty1 b1] | ],
      (Typing_env.find_with_binding_time_and_mode t2 (Name_symbol m) None)
      as [[ty2 b2] | ];
      cbn in Hpart1, B1, B2; try discriminate Hpart1; [ | reflexivity ].
    injection Hpart1 as ->. injection B1 as ->. injection B2 as ->.
    reflexivity.
Qed.


(* ======================================================================== *)
(* The law under the premise that no two candidates are equally early       *)
(* ======================================================================== *)

(* [Typing_env.type_simple_in_term_exn] answers the same on the two
   environments. [P] is asked of: the name of [s]; the name of its
   canonical element in [t1]; every alias of that canonical element in
   [t1]. For a symbol [s], its entry is recorded on both sides. No two
   candidates are equally early among the aliases of the canonical
   element in [t1], where that canonical element is a variable; nothing
   is asked of [t2] there. *)
Lemma type_simple_in_term_exn_same_observations_no_tie (P : name -> Prop)
    (t1 t2 : Typing_env.t) (mm : option Name_mode.t) (s : simple) :
  same_observations_on P t1 t2 ->
  (∀ n : name, name_of_simple s = Some n -> P n) ->
  (∀ n : name,
     name_of_simple (canonical_element_of (Typing_env.aliases t1) s)
     = Some n ->
     P n) ->
  (∀ n : name,
     listed_alias (Typing_env.aliases t1)
       (canonical_element_of (Typing_env.aliases t1) s) n ->
     P n) ->
  (∀ m : symbol,
     s = Symbol m -> symbol_entry_recorded t1 m ∧ symbol_entry_recorded t2 m) ->
  (∀ x : variable,
     canonical_element_of (Typing_env.aliases t1) s = Var x ->
     no_tie t1 (Var x)) ->
  Typing_env.type_simple_in_term_exn t1 mm s
  = Typing_env.type_simple_in_term_exn t2 mm s.
Proof.
  intros Hsame Hs Hce Hal Hrec Htie.
  rewrite !type_simple_eq, (source_same P t1 t2 s Hsame Hs Hrec).
  destruct (source t2 s) as [[ty b] | ] eqn:Esrc; [ | reflexivity ].
  f_equal.
  rewrite (gce_same P t1 t2 s _ _ Hsame Hce Hal); [ reflexivity | ].
  intros Hnot.
  destruct (canonical_element_of (Typing_env.aliases t1) s)
    as [x | m | c] eqn:Ece;
    [ exact (Htie x eq_refl) | exfalso; apply Hnot | exfalso; apply Hnot ].
  - unfold canonical_name_mode.
    destruct (Aliases.canonical (Typing_env.aliases t1) s) as [ | c' ] eqn:Ec.
    + unfold canonical_element_of in Ece. rewrite Ec in Ece. subst s.
      destruct (Hrec m eq_refl) as [_ R2].
      pose proof (find_btm_symbol t2 m R2) as B2.
      unfold source in Esrc. rewrite Esrc in B2. cbn in B2.
      injection B2 as ->. exact (at_least_normal _).
    + unfold canonical_element_of in Ece. rewrite Ec in Ece. subst c'.
      exact (at_least_normal _).
  - unfold canonical_name_mode.
    destruct (Aliases.canonical (Typing_env.aliases t1) s) as [ | c' ] eqn:Ec.
    + unfold canonical_element_of in Ece. rewrite Ec in Ece. subst s.
      unfold source in Esrc. injection Esrc as _ <-.
      exact (at_least_normal _).
    + unfold canonical_element_of in Ece. rewrite Ec in Ece. subst c'.
      exact (at_least_normal _).
Qed.


(* ======================================================================== *)
(* What the invariant gives                                                 *)
(* ======================================================================== *)

(* In a well-formed environment two different variables that are
   candidates are ordered: the invariant has [binding_times_distinct],
   and every alias is bound. So [no_tie] holds where at most one
   candidate at a name mode is a symbol. *)
Lemma no_tie_of_well_formed (t : Typing_env.t) (ce : simple) :
  typing_env_well_formed t = true ->
  (∀ (order : Name_mode.t) (s s' : symbol),
     candidate t ce order (Name_symbol s) ->
     candidate t ce order (Name_symbol s') -> s = s') ->
  no_tie t ce.
Proof.
  intros Hwf Hsym order n n' C C' Hne.
  destruct n as [x | s], n' as [y | s'].
  - assert (Mx : Typing_env.mem None t (Name_var x) = true).
    { apply (well_formed_mentioned_known t _ Hwf).
      right. right. left. exists ce. exact (listed_of_candidate _ _ _ _ C). }
    assert (My : Typing_env.mem None t (Name_var y) = true).
    { apply (well_formed_mentioned_known t _ Hwf).
      right. right. left. exists ce. exact (listed_of_candidate _ _ _ _ C'). }
    assert (Hbt :
      binding_time_in (Typing_env.names_to_types t) x
      <> binding_time_in (Typing_env.names_to_types t) y).
    { intros E. apply Hne. f_equal.
      exact (well_formed_binding_times_distinct t x y Hwf Mx My E). }
    destruct (Z.lt_total (binding_time_in (Typing_env.names_to_types t) x)
                (binding_time_in (Typing_env.names_to_types t) y))
      as [L | [L | L]]; [ left | contradiction | right ];
      apply (proj2 (variable_earlier _ _ _ _ _)); left; exact L.
  - right. exact (proj1 (symbol_earlier _ _ _ s' x (Name_var x))).
  - left. exact (proj1 (symbol_earlier _ _ _ s y (Name_var y))).
  - exfalso. apply Hne. f_equal. exact (Hsym order s s' C C').
Qed.

(* Where every canonical element is earlier than the names demoted to it
   ([canonical_elements_earliest], which is not a part of
   [typing_env_invariant]), no symbol is a candidate among the aliases
   of a variable. *)
Lemma no_symbol_candidate_of_variable (t : Typing_env.t) (x : variable)
    (order : Name_mode.t) (s : symbol) :
  typing_env_well_formed t = true ->
  canonical_elements_earliest (Typing_env.binding_time_resolver t)
    (Typing_env.names_to_types t) (Typing_env.aliases t) ->
  ~ candidate t (Var x) order (Name_symbol s).
Proof.
  intros Hwf Hearliest C.
  apply typing_env_well_formed_iff in Hwf.
  destruct Hwf as (_ & _ & (_ & Hlisted) & _).
  apply listed_of_candidate in C. apply Hlisted in C.
  specialize (Hearliest _ _ C).
  change (Aliases.name_defined_earlier (Typing_env.binding_time_resolver t)
            (Typing_env.names_to_types t) (Name_var x) (Name_symbol s) = true)
    in Hearliest.
  rewrite (proj2 (symbol_earlier _ _ _ s x (Name_var x))) in Hearliest.
  discriminate Hearliest.
Qed.

(* The law at the invariant: [typing_env_invariant] of [t1],
   [canonical_elements_earliest] of the aliases of [t1], and
   [symbols_recorded] of [t2] (the observations do not see what is
   stored for a symbol). *)
Theorem type_simple_in_term_exn_same_observations :
  type_simple_in_term_exn_same_observations_statement.
Proof.
  intros P t1 t2 mm s Hsame [Hwf _] Hearliest Hrec2 Hs Hce Hal.
  assert (Hrec1 : symbols_recorded t1).
  { pose proof Hwf as Hc. apply typing_env_well_formed_iff in Hc.
    destruct Hc as ((_ & _ & _ & _ & _ & Hr) & _). exact Hr. }
  apply (type_simple_in_term_exn_same_observations_no_tie P t1 t2 mm s Hsame
           Hs Hce Hal).
  - intros m _. split; apply symbol_entry_recorded_of; assumption.
  - intros x _. apply (no_tie_of_well_formed t1 (Var x) Hwf).
    intros order s' s'' C _. exfalso.
    exact (no_symbol_candidate_of_variable t1 x order s' Hwf Hearliest C).
Qed.


(* ======================================================================== *)
(* Two aliases with one binding time                                        *)
(* ======================================================================== *)

Theorem tie_same_observations : tie_same_observations_statement.
Proof.
  assert (Hpart2 :
    ∀ n : name,
      Typing_env.get_canonical_simple_ignoring_name_mode (tie_env order_2_3)
        (simple_of_name n)
      = Typing_env.get_canonical_simple_ignoring_name_mode
          (tie_env order_3_2) (simple_of_name n))
    by (intros n; reflexivity).
  assert (Hpart7 :
    same_alias_sets_by_key name_eqb
      (Aliases.aliases_of_canonical_names
         (Typing_env.aliases (tie_env order_2_3)))
      (Aliases.aliases_of_canonical_names
         (Typing_env.aliases (tie_env order_3_2)))).
  { intros [[[k | k | ] | [k | k | ] | ] | s]; cbn; try exact I.
    intros [[[w | w | ] | [w | w | ] | ] | s']; reflexivity. }
  assert (Hpart8 :
    same_alias_sets_by_key const_eqb
      (Aliases.aliases_of_consts (Typing_env.aliases (tie_env order_2_3)))
      (Aliases.aliases_of_consts (Typing_env.aliases (tie_env order_3_2))))
    by (intros c; exact I).
  split_same_observations.
  all: try first [ reflexivity | intros; reflexivity
                 | apply Permutation_refl
                 | intros n _; exact (Hpart2 n) | exact Hpart7 | exact Hpart8
                 | intros n _;
                   exact (aliases_of_canonical_element_of_same _ _ Hpart2
                            Hpart7 Hpart8 n)
                 | intros k; cbn; reflexivity ].
Qed.

Theorem tie_type_simple_in_term_differs :
  tie_type_simple_in_term_differs_statement.
Proof. split; vm_compute; reflexivity. Qed.


(* ======================================================================== *)
(* The invariant alone                                                      *)
(* ======================================================================== *)

Theorem invariant_tie_refutes : invariant_tie_refutes_statement.
Proof.
  split; [ | split; [ | split; [ | split ] ] ].
  - split; [ vm_compute; reflexivity | ].
    intros n ty Hl. vm_compute in Hl. discriminate Hl.
  - split; [ vm_compute; reflexivity | ].
    intros n ty Hl. vm_compute in Hl. discriminate Hl.
  - assert (Hpart2 :
      ∀ n : name,
        Typing_env.get_canonical_simple_ignoring_name_mode
          (inv_tie_env symbols_1_2) (simple_of_name n)
        = Typing_env.get_canonical_simple_ignoring_name_mode
            (inv_tie_env symbols_2_1) (simple_of_name n))
      by (intros n; reflexivity).
    assert (Hpart7 :
      same_alias_sets_by_key name_eqb
        (Aliases.aliases_of_canonical_names
           (Typing_env.aliases (inv_tie_env symbols_1_2)))
        (Aliases.aliases_of_canonical_names
           (Typing_env.aliases (inv_tie_env symbols_2_1)))).
    { intros [[k | k | ] | s]; cbn; try exact I.
      intros [v | [w | w | ]]; reflexivity. }
    assert (Hpart8 :
      same_alias_sets_by_key const_eqb
        (Aliases.aliases_of_consts
           (Typing_env.aliases (inv_tie_env symbols_1_2)))
        (Aliases.aliases_of_consts
           (Typing_env.aliases (inv_tie_env symbols_2_1))))
      by (intros c; exact I).
    split_same_observations.
    all: try first [ reflexivity | intros; reflexivity
                   | apply Permutation_refl
                   | intros n _; exact (Hpart2 n) | exact Hpart7 | exact Hpart8
                   | intros n _;
                     exact (aliases_of_canonical_element_of_same _ _ Hpart2
                              Hpart7 Hpart8 n)
                   | intros k; cbn; reflexivity ].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.


(* ======================================================================== *)
(* The entry of a symbol                                                    *)
(* ======================================================================== *)

Theorem symbol_entry_premise_needed : symbol_entry_premise_needed_statement.
Proof.
  split; [ | split; vm_compute; reflexivity ].
  split_same_observations.
  all: try first [ reflexivity | apply Permutation_refl
                 | apply same_lookups_refl | apply same_alias_sets_refl
                 | intros k; reflexivity ].
  all: intros [v | [s | s | ]] _; try reflexivity; intros k; reflexivity.
Qed.

