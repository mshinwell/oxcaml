#!/usr/bin/env python3
# make_c.py IN.v OUT.v : piece C of the wide range witness, from the
# file of piece B. Each change is one exact text replaced once.
import sys
s = open(sys.argv[1]).read()
def rep(old, new, count=1):
    global s
    assert s.count(old) == count, (old[:70], s.count(old))
    s = s.replace(old, new)

# ---- the header
rep('''   gives for a value ([binder_value]), a value of which nothing is
   known and which may be null. A type has its numbers in range
''', '''   gives for a value ([binder_value]), a value of which nothing is
   known and which may be null. THE WIDE WITNESS HAS ONE FORM MORE:
   the tagged immediate whose number a simple in range holds, which is
   [tag_immediate] of the alias type of that simple. It is the shape
   of [%untag_imm], and the type that [%tag_imm] gives for a simple. A
   type has its numbers in range
''')
rep('''   meet is the one above ([sets_meet]).

   THE JOIN.''', '''   meet is the one above ([sets_meet]).

   THE MEETS THAT CHANGE THE ENVIRONMENT. With the form more, a meet
   of two heads of values may go to the meet of two types of which
   one is an alias type: the type of the other goes to the canonical
   element of the alias, or two canonical elements are made aliases.
   So the meet of expanded types does not keep the typing environment.
   What it keeps is [keeps_ranged]: the invariant, and that each
   equation that it adds to the current level has a type whose numbers
   are in range ([adds_in_range]). The second is needed where a meet
   of two heads cuts the level that one alternative added and adds its
   equations again ([disjunction_first_left],
   [meet_tagged_heads_added]). The law is by induction on the fuel
   ([meet_expanded_head_keeps_ranged]). The pairs of heads of the
   forms of draft 29 keep the typing environment as before
   ([meet_expanded_head_steady]), and so do the form with
   [any_tagged_immediate], with the binder's type and with null
   ([meet_alias_head_kept]).

   THE JOIN.''')
rep('''   and WITH THE FLAG for a join that has the premise
   ([meet_expanded_head_keeps_shapes]).
''', '''   and WITH THE FLAG for a join that has the premise
   ([meet_expanded_head_keeps_ranged]).
''')

# ---- the forms
rep('''  \\/ (with_binder = true /\\ ty = binder_value).

(* The numbers of a type are in range: it may be stored, or it is an
''', '''  \\/ (with_binder = true /\\ ty = binder_value)
  \\/ (exists s : simple,
        ty = tag_immediate (alias_type_of (Naked_number Kind_naked_immediate) s)
        /\\ simple_in_range s = true).

(* The numbers of a type are in range: it may be stored, or it is an
''')
rep('''  intros [Hnone | [-> | [(imms & -> & _) | [(imms & -> & _) | (_ & ->)]]]];
    [ exact (no_number_no_alias ty Hnone) | reflexivity | reflexivity
    | reflexivity | reflexivity ].
''', '''  intros [Hnone
         | [->
           | [(imms & -> & _)
             | [(imms & -> & _) | [(_ & ->) | (s & -> & _)]]]]];
    [ exact (no_number_no_alias ty Hnone) | reflexivity | reflexivity
    | reflexivity | reflexivity | reflexivity ].
''')
rep('''(* The head of the type that the binder gives for a value. *)
Definition binder_value_head : head_of_kind_value :=
  Head_of_kind_value Unknown (Maybe_null None).
''', '''(* The head of the type that the binder gives for a value. *)
Definition binder_value_head : head_of_kind_value :=
  Head_of_kind_value Unknown (Maybe_null None).

(* The head of [tag_immediate t]. *)
Definition tagged_head (t : flambda_type) : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None (Or_unknown.Known t) None
          (Or_unknown.Known row_like_for_blocks_bottom) No_extensions false))
    Not_null.

(* The head of the tagged immediate whose number a simple holds. *)
Definition tagged_alias_head (s : simple) : head_of_kind_value :=
  tagged_head (alias_type_of (Naked_number Kind_naked_immediate) s).

(* An alias type is an alias. *)
Lemma alias_type_is_alias (k : flambda_kind) (s : simple) :
  get_alias_opt (alias_type_of k s) <> None.
Proof. destruct k as [ | [] | | ]; cbn; discriminate. Qed.
''')
rep('''
(* The head of [tag_immediate t]. *)
Definition tagged_head (t : flambda_type) : head_of_kind_value :=
  Head_of_kind_value
    (Ok
       (Variant None (Or_unknown.Known t) None
          (Or_unknown.Known row_like_for_blocks_bottom) No_extensions false))
    Not_null.

(* The meet of the immediates of two such heads, where one of the two
''', '''
(* The meet of the immediates of two heads of [tag_immediate], where
   one of the two
''')
rep('''(* The meet of the immediates of two heads of [tag_immediate], where
   one of the two
   types is an alias type: it adds in range, and answers an input. *)
''', '''(* The meet of the immediates of two heads of [tag_immediate], where
   one of the two types is an alias type: it adds in range, and answers
   an input. *)
''')

# ---- shape_cases
i = s.index('Lemma shape_cases (e : Expanded_type.t) :')
j = s.index('Qed.\n', i) + len('Qed.\n')
s = s[:i] + '''(* The expansion of one of the forms of draft 29. *)
Definition steady_left (e : Expanded_type.t) : Prop :=
  settled e
  \\/ e = Expanded_type.create_value any_tagged_immediate_head
  \\/ (exists imms : list Z,
        e = Expanded_type.create_naked_immediate (naked_immediates_head imms)
        /\\ immediates_in_range imms)
  \\/ (exists imms : list Z,
        e = Expanded_type.create_value (tagged_set_head imms)
        /\\ immediates_in_range imms)
  \\/ (with_binder = true
      /\\ e = Expanded_type.create_value binder_value_head).

(* The expansion of a type that may be stored: that of a form of draft
   29, or the head of the tagged immediate whose number a simple in
   range holds. *)
Lemma shape_cases (e : Expanded_type.t) :
  shape e ->
  steady_left e
  \\/ exists s : simple,
       e = Expanded_type.create_value (tagged_alias_head s)
       /\\ simple_in_range s = true.
Proof.
  intros (ty
          & [Hnone
            | [->
              | [(imms & -> & Hrange)
                | [(imms & -> & Hrange) | [(Hb & ->) | (s & -> & Hs)]]]]]
          & He).
  - left. left. exact (non_alias_settled ty e Hnone He).
  - left. right. left. injection He as <-. reflexivity.
  - left. right. right. left. exists imms. injection He as <-.
    split; [ reflexivity | exact Hrange ].
  - left. right. right. right. left. exists imms. injection He as <-.
    split; [ reflexivity | exact Hrange ].
  - left. right. right. right. right. injection He as <-.
    split; [ exact Hb | reflexivity ].
  - right. exists s. injection He as <-.
    split; [ reflexivity | exact Hs ].
Qed.
''' + s[j:]

# ---- to_type_storable
rep('''  destruct (shape_cases e Hshape)
    as [[Hdescr | Hdescr]
       | [-> | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (Hb & ->)]]]].
  - left. left. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_unknown_unknown.
  - left. right. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_bottom_bottom.
  - right. left. reflexivity.
  - right. right. left. exists imms. split; [ reflexivity | exact Hrange ].
  - right. right. right. left. exists imms.
    split; [ reflexivity | exact Hrange ].
  - right. right. right. right. split; [ exact Hb | reflexivity ].
Qed.
''', '''  destruct (shape_cases e Hshape)
    as [[[Hdescr | Hdescr]
        | [->
          | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (Hb & ->)]]]]
       | (s & -> & Hs)].
  - left. left. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_unknown_unknown.
  - left. right. unfold Expanded_type.to_type. rewrite Hdescr.
    apply obviously_bottom_bottom.
  - right. left. reflexivity.
  - right. right. left. exists imms. split; [ reflexivity | exact Hrange ].
  - right. right. right. left. exists imms.
    split; [ reflexivity | exact Hrange ].
  - right. right. right. right. left. split; [ exact Hb | reflexivity ].
  - right. right. right. right. right. exists s.
    split; [ reflexivity | exact Hs ].
Qed.
''')

# ---- singleton_in_range
rep('''  intros [Hnone
         | [-> | [(imms & -> & Hrange) | [(imms & -> & Hrange) | (_ & ->)]]]].
  - destruct ty as [d | d | k d | d | d]; try discriminate;
''', '''  intros [Hnone
         | [->
           | [(imms & -> & Hrange)
             | [(imms & -> & Hrange) | [(_ & ->) | (s & -> & Hs)]]]]].
  - destruct ty as [d | d | k d | d | d]; try discriminate;
''')
rep('''    cbn. intros [= <-].
    exact (Hrange i (get_singleton_in imms i Hsingle)).
  - discriminate.
Qed.
''', '''    cbn. intros [= <-].
    exact (Hrange i (get_singleton_in imms i Hsingle)).
  - discriminate.
  - destruct s as [x | sym | c0]; cbn; try discriminate.
    destruct c0 as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                   | | k];
      cbn; try discriminate.
    + intros [= <-]. exact Hs.
    + destruct k as [ | [] | | ]; cbn; try discriminate.
      intros [= <-]. reflexivity.
Qed.
''')

# ---- the pairs with the form that keep the environment
rep('''(* ======================================================================== *)
(* The meet of expanded types, on the types that may be stored              *)
(* ======================================================================== *)
''', '''(* The meet of the head of the tagged immediate whose number a simple
   holds with the head of [any_tagged_immediate], of the binder's type
   or of null, and the meet of the first two of these with that head:
   it keeps the typing environment, and answers an input. No meet of
   two types is called. *)
Lemma meet_alias_head_kept (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head) (env env' : Meet_env.t) (s : simple)
    (head1 head2 : head_of_kind_value)
    (r : meet_return_value head_of_kind_value) :
  (head1 = tagged_alias_head s
   /\\ (head2 = any_tagged_immediate_head \\/ head2 = binder_value_head
       \\/ head2 = head_of_kind_value_null))
  \\/ (head2 = tagged_alias_head s
      /\\ (head1 = any_tagged_immediate_head \\/ head1 = binder_value_head)) ->
  meet_head_of_kind_value join choices mh env head1 head2
  = Some (Meet_result.Ok r env') ->
  Meet_env.typing_env env' = Meet_env.typing_env env
  /\\ forall head : head_of_kind_value, r <> New_result head.
Proof.
  intros Hheads Hmeet.
  destruct Hheads as [[-> [-> | [-> | ->]]] | [-> [-> | ->]]];
    unfold tagged_alias_head, tagged_head, any_tagged_immediate_head,
      head_of_kind_value_null, binder_value_head in Hmeet;
    cbn in Hmeet.
  all: read_disjunction Hmeet.
  all: try discriminate Hmeet.
  all: injection Hmeet as <- <-; split;
    [ reflexivity | intros head; discriminate ].
Qed.

(* ======================================================================== *)
(* The meet of expanded types, on the types that may be stored              *)
(* ======================================================================== *)
''')

# ---- right_cases
i = s.index('''(* What the second expanded type may be: unknown, bottom, one of the
   heads of values above, a set of naked immediates with no relation,
   or a head of another kind. *)
Lemma right_cases (e2 : Expanded_type.t) :''')
j = s.index('Qed.\n', i) + len('Qed.\n')
s = s[:i] + '''(* What the second expanded type may be, where it is not the form of
   the wide witness: unknown, bottom, one of the heads of values
   above, a set of naked immediates with no relation, or a head of
   another kind. *)
Definition steady_right (e2 : Expanded_type.t) : Prop :=
  settled e2
  \\/ (exists head2 : head_of_kind_value,
        Expanded_type.descr e2 = Ok (Expanded_type.Head_value head2)
        /\\ right_value_head head2)
  \\/ (exists b : list Z,
        Expanded_type.descr e2
        = Ok (Expanded_type.Head_naked_immediate (naked_immediates_head b)))
  \\/ (exists (k : naked_number_kind) (numbers : list Z),
        Expanded_type.descr e2
        = Ok (Expanded_type.Head_naked_number k numbers)).

(* The second expanded type is one of these, or the head of the tagged
   immediate whose number a simple in range holds. The type of one
   tagged immediate in range is of the second sort. *)
Lemma right_cases (e2 : Expanded_type.t) :
  shape e2
  \\/ (exists c : const,
        e2 = Expanded_type.create_const c /\\ const_in_range c = true) ->
  steady_right e2
  \\/ exists s : simple,
       e2 = Expanded_type.create_value (tagged_alias_head s)
       /\\ simple_in_range s = true.
Proof.
  intros [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e2 Hshape)
      as [[Hsettled | [-> | [(b & -> & _) | [(b & -> & _) | (_ & ->)]]]]
         | Hwide].
    + left. left. exact Hsettled.
    + left. right. left. eexists.
      split; [ reflexivity | left; reflexivity ].
    + left. right. right. left. exists b. reflexivity.
    + left. right. left. eexists.
      split; [ reflexivity | right; left; exists b; reflexivity ].
    + left. right. left. eexists.
      split; [ reflexivity | right; right; right; right; reflexivity ].
    + right. exact Hwide.
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      try (left; right; right; right; eexists; eexists; reflexivity).
    + left. right. right. left. exists [i]. reflexivity.
    + right. exists (Const (Naked_immediate i)).
      split; [ reflexivity | exact Hc ].
    + left. right. left. eexists.
      split; [ reflexivity | right; right; right; left; reflexivity ].
    + left. left. left. reflexivity.
Qed.
''' + s[j:]

# ---- the pairs of draft 29
rep('''(* Without the flag: for any join. With the flag: for a join that
   answers the typing environment that it was given, where it is given
   two environments to which nothing was added. *)
Lemma meet_expanded_head_keeps_shapes (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  (with_binder = true -> joins_two_of_nothing join) ->
  keeps_shapes (Meet.meet_expanded_head join choices fuel).
Proof.
  intros Hjoins env e1 e2 result Hshape1 Hright Hmeet.
  destruct fuel as [ | fuel]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step in Hmeet.
  destruct (shape_cases e1 Hshape1)
    as [[Hleft | Hleft]
       | [-> | [(a & -> & Hrange) | [(a & -> & Hrange) | (Hb & ->)]]]].
''', '''(* The meet of expanded types on two of the forms of draft 29: it
   answers bottom, or it keeps the typing environment, and a new type
   that it answers may be stored. Without the flag: for any join. With
   the flag: for a join that answers the typing environment that it
   was given, where it is given two environments to which nothing was
   added. *)
Lemma meet_expanded_head_steady (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t)
    (e1 e2 : Expanded_type.t) (result : Meet_result.t Expanded_type.t) :
  (with_binder = true -> joins_two_of_nothing join) ->
  steady_left e1 ->
  steady_right e2 ->
  Meet.meet_expanded_head join choices fuel env e1 e2 = Some result ->
  match result with
  | Meet_result.Bottom _ => True
  | Meet_result.Ok r env' =>
    Meet_env.typing_env env' = Meet_env.typing_env env
    /\\ match r with
       | New_result e' => shape e'
       | Left_input | Right_input | Both_inputs => True
       end
  end.
Proof.
  intros Hjoins Hsteady1 Hright Hmeet.
  destruct fuel as [ | fuel]; [ discriminate Hmeet | ].
  cbn [Meet.meet_expanded_head] in Hmeet.
  unfold meet_expanded_head_step in Hmeet.
  destruct Hsteady1
    as [[Hleft | Hleft]
       | [-> | [(a & -> & Hrange) | [(a & -> & Hrange) | (Hb & ->)]]]].
''')
rep('''    destruct (right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & Hhead2) | [(b & Hdescr) | (k & ns & Hdescr)]]];
''', '''    destruct Hright
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & Hhead2) | [(b & Hdescr) | (k & ns & Hdescr)]]];
''', 3)
rep('''    destruct (right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & _) | [(b & Hdescr) | (k & ns & Hdescr)]]];
''', '''    destruct Hright
      as [[Hdescr | Hdescr]
         | [(head2 & Hdescr & _) | [(b & Hdescr) | (k & ns & Hdescr)]]];
''')

# ---- the induction on the fuel
rep('''
End Disjunction.
''', '''
End Disjunction.

(* ======================================================================== *)
(* The meet of expanded types keeps the range                               *)
(* ======================================================================== *)

(* What the second expanded type may be, where the first is the form of
   the wide witness: unknown or bottom; the head of
   [any_tagged_immediate], of the binder's type or of null; the head of
   [tag_immediate] of a type whose numbers are in range (a set, the
   alias type of a simple, the type of one naked immediate); or a head
   of another kind. *)
Lemma wide_right_cases (e2 : Expanded_type.t) :
  shape e2
  \\/ (exists c : const,
        e2 = Expanded_type.create_const c /\\ const_in_range c = true) ->
  settled e2
  \\/ (exists head2 : head_of_kind_value,
        e2 = Expanded_type.create_value head2
        /\\ (head2 = any_tagged_immediate_head \\/ head2 = binder_value_head
            \\/ head2 = head_of_kind_value_null))
  \\/ (exists t2 : flambda_type,
        e2 = Expanded_type.create_value (tagged_head t2)
        /\\ type_numbers_in_range t2)
  \\/ (exists head : head_of_kind_naked_immediate,
        Expanded_type.descr e2 = Ok (Expanded_type.Head_naked_immediate head))
  \\/ (exists (k : naked_number_kind) (numbers : list Z),
        Expanded_type.descr e2
        = Ok (Expanded_type.Head_naked_number k numbers)).
Proof.
  intros [Hshape | (c & -> & Hc)].
  - destruct (shape_cases e2 Hshape)
      as [[Hsettled
          | [-> | [(b & -> & Hset) | [(b & -> & Hset) | (_ & ->)]]]]
         | (s & -> & Hs)].
    + left. exact Hsettled.
    + right. left. eexists. split; [ reflexivity | left; reflexivity ].
    + right. right. right. left. eexists. reflexivity.
    + right. right. left. exists (naked_immediates_set b).
      split; [ reflexivity | ].
      left. right. right. left. exists b. split; [ reflexivity | exact Hset ].
    + right. left. eexists.
      split; [ reflexivity | right; left; reflexivity ].
    + right. right. left. eexists.
      split; [ reflexivity | exact (alias_in_range _ s Hs) ].
  - destruct c as [i | i | f | f | i | i | i | i | i | bits | bits | bits | i
                  | | k];
      try (right; right; right; right; eexists; eexists; reflexivity).
    + right. right. right. left. eexists. reflexivity.
    + right. right. left. exists (this_naked_immediate i).
      split; [ reflexivity | ].
      exact (alias_in_range (Naked_number Kind_naked_immediate)
               (Const (Naked_immediate i)) Hc).
    + right. left. eexists.
      split; [ reflexivity | right; right; reflexivity ].
    + left. left. reflexivity.
Qed.

(* An answer of the meet of two heads of values that has the invariant,
   adds in range and is an input, as an answer of the meet of expanded
   types. *)
Lemma value_answer_added (env : Meet_env.t)
    (x : option (Meet_result.t head_of_kind_value))
    (result : Meet_result.t Expanded_type.t) :
  (forall (r : meet_return_value head_of_kind_value) (env' : Meet_env.t),
     x = Some (Meet_result.Ok r env') ->
     ranged (Meet_env.typing_env env')
     /\\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
     /\\ forall head : head_of_kind_value, r <> New_result head) ->
  option_map (map_result Expanded_type.create_value) x = Some result ->
  match result with
  | Meet_result.Bottom _ => True
  | Meet_result.Ok r env' =>
    ranged (Meet_env.typing_env env')
    /\\ adds_in_range (Meet_env.typing_env env) (Meet_env.typing_env env')
    /\\ match r with
       | New_result e' => shape e'
       | Left_input | Right_input | Both_inputs => True
       end
  end.
Proof.
  intros Hanswer.
  destruct x as [[rb | r env'] | ]; cbn [option_map map_result];
    [ | | discriminate ].
  - intros [= <-]. exact I.
  - destruct (Hanswer r env' eq_refl) as (Hranged' & Hadds' & Hnew).
    destruct r as [ | | | head]; intros [= <-];
      [ exact (conj Hranged' (conj Hadds' I)) ..
      | exfalso; exact (Hnew head eq_refl) ].
Qed.

(* The model's meet of expanded types keeps the range, by induction on
   the fuel. Without the flag: for any join. With the flag: for a join
   that answers the typing environment that it was given, where it is
   given two environments to which nothing was added. *)
Lemma meet_expanded_head_keeps_ranged (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) :
  (with_binder = true -> joins_two_of_nothing join) ->
  keeps_ranged (Meet.meet_expanded_head join choices fuel).
Proof.
  intros Hjoins. induction fuel as [ | fuel IH];
    intros env e1 e2 result Hranged Hshape1 Hright Hmeet;
    [ discriminate Hmeet | ].
  destruct (shape_cases e1 Hshape1) as [Hsteady1 | (s & -> & Hs)].
  - destruct (right_cases e2 Hright) as [Hsteady2 | (s' & -> & Hs')].
    + (* Two forms of draft 29: the typing environment is kept. *)
      pose proof (meet_expanded_head_steady join choices (S fuel) env e1 e2
                    result Hjoins Hsteady1 Hsteady2 Hmeet) as Hanswer.
      destruct result as [rb | r env']; [ exact I | ].
      destruct Hanswer as [Henv Hnew]. rewrite Henv.
      exact (conj Hranged (conj (adds_refl _) Hnew)).
    + (* A form of draft 29 on the left, the form more on the right. *)
      cbn [Meet.meet_expanded_head] in Hmeet.
      unfold meet_expanded_head_step in Hmeet.
      destruct Hsteady1
        as [[Hleft | Hleft]
           | [-> | [(a & -> & Hrange) | [(a & -> & Hrange) | (Hb & ->)]]]].
      * rewrite Hleft in Hmeet.
        cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom] in Hmeet.
        injection Hmeet as <-. exact (conj Hranged (conj (adds_refl _) I)).
      * rewrite Hleft in Hmeet.
        cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom] in Hmeet.
        injection Hmeet as <-. exact I.
      * cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
        refine (value_answer_added env _ result _ Hmeet).
        intros r env' Hvalue.
        destruct (meet_alias_head_kept join choices _ env env' s' _ _ r
                    (or_intror (conj eq_refl (or_introl eq_refl))) Hvalue)
          as [Henv Hnew].
        rewrite Henv. exact (conj Hranged (conj (adds_refl _) Hnew)).
      * cbn [Expanded_type.descr Expanded_type.create_value
             Expanded_type.create_naked_immediate meet_or_unknown_or_bottom
             meet_expanded_head0] in Hmeet.
        discriminate Hmeet.
      * cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
        refine (value_answer_added env _ result _ Hmeet).
        intros r env' Hvalue.
        exact (meet_tagged_heads_added join choices _ IH env env'
                 (naked_immediates_set a)
                 (alias_type_of (Naked_number Kind_naked_immediate) s') r
                 Hranged
                 (or_introl
                    (or_intror
                       (or_intror
                          (or_introl (ex_intro _ a (conj eq_refl Hrange))))))
                 (alias_in_range _ s' Hs')
                 (or_intror (alias_type_is_alias _ s')) Hvalue).
      * cbn [Expanded_type.descr Expanded_type.create_value
             meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
        refine (value_answer_added env _ result _ Hmeet).
        intros r env' Hvalue.
        destruct (meet_alias_head_kept join choices _ env env' s' _ _ r
                    (or_intror (conj eq_refl (or_intror eq_refl))) Hvalue)
          as [Henv Hnew].
        rewrite Henv. exact (conj Hranged (conj (adds_refl _) Hnew)).
  - (* The form more on the left. *)
    cbn [Meet.meet_expanded_head] in Hmeet.
    unfold meet_expanded_head_step in Hmeet.
    destruct (wide_right_cases e2 Hright)
      as [[Hdescr | Hdescr]
         | [(head2 & -> & Hhead2)
           | [(t2 & -> & Ht2) | [(head & Hdescr) | (k & ns & Hdescr)]]]].
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom] in Hmeet.
      injection Hmeet as <-. exact (conj Hranged (conj (adds_refl _) I)).
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom] in Hmeet.
      injection Hmeet as <-. exact I.
    + cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      refine (value_answer_added env _ result _ Hmeet).
      intros r env' Hvalue.
      destruct (meet_alias_head_kept join choices _ env env' s _ _ r
                  (or_introl (conj eq_refl Hhead2)) Hvalue)
        as [Henv Hnew].
      rewrite Henv. exact (conj Hranged (conj (adds_refl _) Hnew)).
    + cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      refine (value_answer_added env _ result _ Hmeet).
      intros r env' Hvalue.
      exact (meet_tagged_heads_added join choices _ IH env env'
               (alias_type_of (Naked_number Kind_naked_immediate) s) t2 r
               Hranged (alias_in_range _ s Hs) Ht2
               (or_introl (alias_type_is_alias _ s)) Hvalue).
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      discriminate Hmeet.
    + rewrite Hdescr in Hmeet.
      cbn [Expanded_type.descr Expanded_type.create_value
           meet_or_unknown_or_bottom meet_expanded_head0] in Hmeet.
      discriminate Hmeet.
Qed.
''')

# ---- the two theorems
rep('''              (keeps_shapes_keeps_ranged _
                 (meet_expanded_head_keeps_shapes join choices fuel Hjoins))
              te te' n t (conj Hconsistent Henv) Htype Hadd)).''',
    '''              (meet_expanded_head_keeps_ranged join choices fuel Hjoins) te
              te' n t (conj Hconsistent Henv) Htype Hadd)).''')
rep('''  destruct (meet_answer _
              (keeps_shapes_keeps_ranged _
                 (meet_expanded_head_keeps_shapes join choices fuel Hjoins))
              (Meet_env.create te) env' t1 t2 r (conj Hconsistent Henv) Ht1
              Ht2 Hmeet)''', '''  destruct (meet_answer _
              (meet_expanded_head_keeps_ranged join choices fuel Hjoins)
              (Meet_env.create te) env' t1 t2 r (conj Hconsistent Henv) Ht1
              Ht2 Hmeet)''')

# ---- the provers
rep('''  - destruct (shape_cases e Hshape)
      as [Hsettled
         | [-> | [(set & -> & Hset) | [(set & -> & _) | (_ & ->)]]]].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. unfold Provers.these_immediates.
      destruct (Keyed.is_empty set); [ discriminate | ].
      intros [= <-]. exact Hset.
    + cbn. discriminate.
    + cbn. discriminate.
''', '''  - destruct (shape_cases e Hshape)
      as [[Hsettled
          | [-> | [(set & -> & Hset) | [(set & -> & _) | (_ & ->)]]]]
         | (s & -> & _)].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. unfold Provers.these_immediates.
      destruct (Keyed.is_empty set); [ discriminate | ].
      intros [= <-]. exact Hset.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
''')
rep('''  - destruct (shape_cases e Hshape)
      as [Hsettled
         | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (set_in_range set Hset) Hproved).
    + cbn. discriminate.
''', '''  - destruct (shape_cases e Hshape)
      as [[Hsettled
          | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]]
         | (s & -> & Hs)].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (set_in_range set Hset) Hproved).
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      intros [= <-].
      exact (prove_naked_immediates_in_range te _ proved Henv
               (alias_in_range (Naked_number Kind_naked_immediate) s Hs)
               Hproved).
''')
rep('''  - destruct (shape_cases e Hshape)
      as [Hsettled
         | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      * intros [= <-].
        exact (prove_naked_immediates_in_range te _ proved Henv
                 (set_in_range set Hset) Hproved).
      * intros [= <-]. intros j [].
    + cbn. discriminate.
''', '''  - destruct (shape_cases e Hshape)
      as [[Hsettled
          | [-> | [(set & -> & _) | [(set & -> & Hset) | (_ & ->)]]]]
         | (s & -> & Hs)].
    + destruct e as [k d]. unfold settled in Hsettled. cbn in Hsettled.
      destruct Hsettled as [-> | ->]; destruct k as [ | [] | | ]; cbn;
        discriminate.
    + cbn. discriminate.
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      * intros [= <-].
        exact (prove_naked_immediates_in_range te _ proved Henv
                 (set_in_range set Hset) Hproved).
      * intros [= <-]. intros j [].
    + cbn. discriminate.
    + cbn.
      match goal with
      | |- context [Provers.prove_naked_immediates_generic te ?t] =>
        destruct (Provers.prove_naked_immediates_generic te t)
          as [[proved | | ] | ] eqn:Hproved
      end;
        cbn; try discriminate.
      * intros [= <-].
        exact (prove_naked_immediates_in_range te _ proved Henv
                 (alias_in_range (Naked_number Kind_naked_immediate) s Hs)
                 Hproved).
      * intros [= <-]. intros j [].
''')

# ---- the creators
rep('''  left. right. right. right. right. split; [ exact Hb | reflexivity ].
Qed.

End Shapes.
''', '''  left. right. right. right. right. left.
  split; [ exact Hb | reflexivity ].
Qed.

(* The form of the wide witness: [tag_immediate] of the alias type of
   a simple in range, and the shape that [%untag_imm] gives for a
   variable. *)
Theorem tag_immediate_of_alias_numbers_in_range (s : simple) :
  simple_in_range s = true ->
  type_numbers_in_range
    (tag_immediate (alias_type_of (Naked_number Kind_naked_immediate) s)).
Proof.
  intros Hs. left. right. right. right. right. right. exists s.
  split; [ reflexivity | exact Hs ].
Qed.

Theorem tagged_immediate_alias_to_numbers_in_range (u : variable) :
  type_numbers_in_range (tagged_immediate_alias_to u).
Proof.
  exact (tag_immediate_of_alias_numbers_in_range (Var u) eq_refl).
Qed.

End Shapes.
''')
assert 'meet_expanded_head_keeps_shapes' not in s
long = [l for l in s.splitlines() if len(l) > 80]
assert not long, long[:3]
open(sys.argv[2], 'w').write(s)
print('ok', len(s.splitlines()), 'lines')
