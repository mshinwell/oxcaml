# The Spec for draft 32, from the sealed Spec of draft 31. EVERY NAME OF
# DRAFT 31 KEEPS ITS STATEMENT. New: six laws [law_guarded_X], each the
# statement of [law_X] under [resolves_nothing M]; four records
# [guarded_...], which are the contract; the lemmas between the two
# families of records; [guarded_witness]. And words: the six old
# statements and the four old records are what a client with a quiet
# loader has.
import re
s=open('Spec.orig.v').read()
def rep(old,new,count=1):
    global s
    assert s.count(old)==count,(old[:60],s.count(old))
    s=s.replace(old,new)

# ----- The head. ---------------------------------------------------------
rep('(* A DRAFT, in scratch, number 31, of the contract',
    '(* A DRAFT, in scratch, number 32, of the contract')
rep('''   WITNESS-MODEL-26.md (with draft 29), WITNESS-MODEL-27.md (with
   draft 30) and WITNESS-MODEL-28.md, beside this file, say which laws
   the model's library has.
''','''   WITNESS-MODEL-26.md (with draft 29), WITNESS-MODEL-27.md (with
   draft 30), WITNESS-MODEL-28.md (with draft 31) and
   WITNESS-MODEL-29.md, beside this file, say which laws the model's
   library has.
''')
rep('''   say that no value is lost; no law says how exact an answer is.

   THE DOMAINS. The compiler's n-way meet drops a case that holds the
''','''   say that no value is lost; no law says how exact an answer is.

   THE CONTRACT IS THE GUARDED RECORDS: [guarded_first_slice],
   [guarded_join_slice], [guarded_first_class_slice] and
   [guarded_second_class_slice]. They are what a witness is asked for
   ([guarded_witness]). In them six laws have the premise
   [resolves_nothing]: the library was given a resolver that answers
   no type for a name of another unit. THE RECORDS WITH THE NAMES OF
   THE DRAFTS BEFORE ([first_slice], [join_slice],
   [first_class_slice], [second_class_slice]) ARE WHAT A CLIENT WITH A
   QUIET LOADER HAS: under that premise each follows from its guarded
   record ([first_slice_of_guarded] and the three lemmas beside it).
   SIX OF THEIR LAWS ARE FALSE OF THE COMPILER WHERE THE LOADER
   ANSWERS TYPES: [law_add_equation_keeps], [law_meet_keeps],
   [law_add_env_extension_keeps], [law_add_is_int_relation_keeps],
   [law_add_get_tag_relation_keeps] and [law_join_keeps]. The comment
   of the first says why. THE RULE FOR A CLIENT: a theorem that is
   shown as a result about the compiler takes the GUARDED record, and
   [resolves_nothing] as a premise with its own name. It never takes a
   record of the drafts before alone: a theorem that takes such a
   record, and not [resolves_nothing], says nothing of the compiler.
   [resolves_nothing] is one premise on the meaning, the same in the
   six laws and in the four lemmas, so a theorem states it once.

   THE DOMAINS. The compiler's n-way meet drops a case that holds the
''')
rep('''   - TWO LAWS ARE NOT SETTLED, for [fits] of the answer only:
     [law_add_equation_keeps] and [law_meet_keeps]. The meet can write
     for a name of another unit, narrowed, the type that the resolver
     answered.
''','''   - SIX LAWS HAVE IT AS A PREMISE IN THE CONTRACT, for [fits] of the
     answer: the six of the paragraph THE CONTRACT IS THE GUARDED
     RECORDS. Where the resolver answers the environment of another
     unit, an alias of two variables of that unit breaks the order of
     the aliases (tmp/PLAN/rearr/types-contract/
     alias-of-two-imported-1/ALIAS-OF-TWO-IMPORTED-1.md).
''')

# ----- The reading of [fits]. ----------------------------------------------
rep('''     invariant, and no law says that it has. AN EIGHTH CONDITION: NO
     TYPE THAT THE MAP STORES IS THE BOTTOM TYPE.
''','''     invariant, and no law says that it has. THE FOURTH OF THE SIX IS
     WHOLE: a canonical element is earlier than each of its aliases,
     two variables of one other unit not left out. An alias of two
     such variables breaks it (the comment of
     [law_add_equation_keeps]). AN EIGHTH CONDITION: NO
     TYPE THAT THE MAP STORES IS THE BOTTOM TYPE.
''')

# ----- The six statements, and the six laws of the contract. ---------------
NOT_A_LAW='''   THIS STATEMENT IS NOT A LAW OF THE COMPILER'S LIBRARY WHERE TYPES OF
   ANOTHER UNIT ARE LOADED (B4's input, reached from a source). IT IS
   WHAT A CLIENT WITH A QUIET LOADER HAS. The law of the contract is
'''
def guarded(name, why):
    return ('''
(* THE LAW OF THE CONTRACT: the statement above, where the library was
   given a resolver that answers no type for a name of another unit.
'''+why+''' *)
Definition law_guarded_%s : Prop :=
  resolves_nothing M -> law_%s.
''') % (name,name)

rep('''(* It keeps the invariant and the names. The type is of the kind at
   which the environment has the name. *)
Definition law_add_equation_keeps : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    fits M te'
    /\\ (forall n' : name, knows M te n' -> knows M te' n')
    /\\ forall (n' : name) (k' : flambda_kind),
         kind_in M te n' k' -> kind_in M te' n' k'.
''','''(* It keeps the invariant and the names. The type is of the kind at
   which the environment has the name.
'''+NOT_A_LAW+'''   [law_guarded_add_equation_keeps], below.
   THE INPUT THAT MAKES IT FALSE: the first environment, with a loader
   that answers the environment of another unit which holds two
   variables; an equation that gives one the alias type of the other.
   Neither variable is earlier than the other: each variable of an
   exported environment has one binding time
   (types/env/cached_level.ml, lines 96 to 100; types/env/aliases.ml,
   lines 385 to 430). The compiler makes the second canonical (lines
   698 to 704), and the answer breaks the fourth condition of [fits]:
   a canonical element is earlier than each of its aliases. With its
   heavy checks the compiler stops there, and has no answer (lines
   464 to 482, 691). B4 ran the call, and reached the stop from a
   source of two files (overnight-8dec/stream-b/b4/
   RUNS-FOR-B1-GROUP-1.md and HEAVY-CHECK-ALIAS-ONE-UNIT-B4-1.md); the
   reading is tmp/PLAN/rearr/types-contract/alias-of-two-imported-1/
   ALIAS-OF-TWO-IMPORTED-1.md. Where the loader answers no type for a
   name of another unit, an alias of two such variables is dropped
   (types/env/typing_env.ml, lines 884 to 893), and the invariant is
   kept. *)
Definition law_add_equation_keeps : Prop :=
  forall (te te' : tenv F) (n : name) (t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t ->
    kind F t k ->
    kind_in M te n k ->
    add_equation F te n t te' ->
    fits M te'
    /\\ (forall n' : name, knows M te n' -> knows M te' n')
    /\\ forall (n' : name) (k' : flambda_kind),
         kind_in M te n' k' -> kind_in M te' n' k'.
'''+guarded('add_equation_keeps','''   B4 ran the input that makes the statement false with another
   loader.'''))

rep('''Definition law_add_get_tag_relation_keeps : Prop :=
  relation_keeps (add_get_tag_relation F).

Definition law_add_is_int_relation_keeps : Prop :=
  relation_keeps (add_is_int_relation F).
''','''(* The two statements of the relations.
'''+NOT_A_LAW.replace('THIS STATEMENT IS NOT A LAW','EACH IS NOT A LAW')+'''   [law_guarded_add_get_tag_relation_keeps] and
   [law_guarded_add_is_int_relation_keeps], below. Two calls on one
   scrutinee, for two variables of one other unit, meet two variants
   that name the two variables, and that meet makes the two aliases
   (types/flambda2_types.ml, lines 46 to 68 and 70 to 93;
   types/meet_and_n_way_join.ml, lines 1430 to 1440). A reading; not
   run. *)
Definition law_add_get_tag_relation_keeps : Prop :=
  relation_keeps (add_get_tag_relation F).

Definition law_add_is_int_relation_keeps : Prop :=
  relation_keeps (add_is_int_relation F).

(* THE TWO LAWS OF THE CONTRACT: the two statements above, where the
   library was given a resolver that answers no type for a name of
   another unit. *)
Definition law_guarded_add_get_tag_relation_keeps : Prop :=
  resolves_nothing M -> law_add_get_tag_relation_keeps.

Definition law_guarded_add_is_int_relation_keeps : Prop :=
  resolves_nothing M -> law_add_is_int_relation_keeps.
''')

rep('''(* The types met are of one kind. What the meet answers may be met
   again, and no name is lost. *)
Definition law_meet_keeps : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    kind F t1 k ->
    kind F t2 k ->
    meet F te t1 t2 (Ok (t, te')) ->
    fits M te'
    /\\ type_fits M te' t
    /\\ kind F t k
    /\\ forall n : name, knows M te n -> knows M te' n.
''','''(* The types met are of one kind. What the meet answers may be met
   again, and no name is lost.
'''+NOT_A_LAW+'''   [law_guarded_meet_keeps], below. The meet of the alias types of two
   variables of one other unit makes the alias of the comment of
   [law_add_equation_keeps], by the same function
   (types/env/meet_env.ml, lines 525 to 543). A reading; not run. *)
Definition law_meet_keeps : Prop :=
  forall (te te' : tenv F) (t1 t2 t : ty F) (k : flambda_kind),
    fits M te ->
    type_fits M te t1 ->
    type_fits M te t2 ->
    kind F t1 k ->
    kind F t2 k ->
    meet F te t1 t2 (Ok (t, te')) ->
    fits M te'
    /\\ type_fits M te' t
    /\\ kind F t k
    /\\ forall n : name, knows M te n -> knows M te' n.
'''+guarded('meet_keeps','''   [law_meet_shape] says that [meet_shape] is the meet, so this law
   is the law of [meet_shape] too.'''))

rep('''(* It keeps the invariant, the names, their kinds and the variables
   that may occur in terms, and there is no new symbol. The type of each
   equation is of the kind at which the environment has the name. *)
Definition law_add_env_extension_keeps : Prop :=
''','''(* It keeps the invariant, the names, their kinds and the variables
   that may occur in terms, and there is no new symbol. The type of each
   equation is of the kind at which the environment has the name.
'''+NOT_A_LAW+'''   [law_guarded_add_env_extension_keeps], below. An extension is added
   equation by equation (types/env/meet_env.ml, lines 320 to 322), so
   the input of the comment of [law_add_equation_keeps] is an input of
   this call. A reading; not run. *)
Definition law_add_env_extension_keeps : Prop :=
''')
rep('''    /\\ (forall x : variable, in_terms M te' x <-> in_terms M te x)
    /\\ no_new_symbol te te'.

(* The canonical simple at the normal name mode has the value of the
''','''    /\\ (forall x : variable, in_terms M te' x <-> in_terms M te x)
    /\\ no_new_symbol te te'.
'''+guarded('add_env_extension_keeps','''   The extension with no equation needs no premise
   ([law_add_env_extension_empty]).''')+'''
(* The canonical simple at the normal name mode has the value of the
''')

rep('''(* The answer has the invariant, every name of the fork at its kind, and
   each reported variable that has a definition at some use, at the kind
   that the analysis says. *)
Definition law_join_keeps : Prop :=
''','''(* The answer has the invariant, every name of the fork at its kind, and
   each reported variable that has a definition at some use, at the kind
   that the analysis says.
   THIS STATEMENT IS NOT SHOWN TO BE A LAW OF THE COMPILER'S LIBRARY
   WHERE TYPES OF ANOTHER UNIT ARE LOADED (B4's input, reached from a
   source). IT IS WHAT A CLIENT WITH A QUIET LOADER HAS. The law of
   the contract is [law_guarded_join_keeps], below. *)
Definition law_join_keeps : Prop :=
''')
rep('''         In (n, k, definitions) created ->
         definitions <> [] ->
         knows M te' n /\\ kind_in M te' n k.

(* The definition of a reported variable at a use is a simple that the
''','''         In (n, k, definitions) created ->
         definitions <> [] ->
         knows M te' n /\\ kind_in M te' n k.
'''+guarded('join_keeps','''   IT IS GUARDED BECAUSE THE JOIN WAS NOT READ LINE BY LINE: the join
   adds the equations of the uses to the fork as an extension
   (types/env/join_env.ml, lines 1798 to 1803), and it is not shown
   that it cannot make the alias of the comment of
   [law_add_equation_keeps].''')+'''
(* The definition of a reported variable at a use is a simple that the
''')

# ----- The records. ---------------------------------------------------------
NOT_THE_CONTRACT='''   THIS RECORD IS NOT THE CONTRACT. IT IS WHAT A CLIENT WITH A QUIET
   LOADER HAS: %s
   not laws of the compiler's library where types of another unit are
   loaded (B4's input, reached from a source). The contract is
   [guarded_%s]. A theorem that takes this record as a
   premise, and not [resolves_nothing], says nothing of the
   compiler.'''
rep('''(* A statement of Simplify's proofs takes the law that it needs, and not
   these records. The records are what a witness is asked for. The
   laws of the values of the calls that go through the meet are in
   [first_slice] and [join_slice] in their domains only. *)
Record first_slice (F : functions) (M : meaning F) : Prop := {
''','''(* A statement of Simplify's proofs takes the law that it needs, and not
   these records. THE RECORDS THAT A WITNESS IS ASKED FOR ARE THE
   GUARDED RECORDS, after these four. The laws of the values of the
   calls that go through the meet are in [first_slice] and
   [join_slice] in their domains only.
'''+(NOT_THE_CONTRACT % ('five of its laws are','first_slice'))+''' *)
Record first_slice (F : functions) (M : meaning F) : Prop := {
''')
rep('''Record join_slice (F : functions) (M : meaning F) : Prop := {
''','''(* The laws of the join.
'''+(NOT_THE_CONTRACT % ('[law_join_keeps] is','join_slice')).replace('''   not laws of the compiler's library where types of another unit are
   loaded''','''   not shown to be a law of the compiler's library where types of
   another unit are loaded''')+''' *)
Record join_slice (F : functions) (M : meaning F) : Prop := {
''')
rep('''   of [%untag_imm], and of [tag_immediate], for the [Let] of
   [%tag_imm]. *)
Record first_class_slice (F : functions) (M : meaning F) : Prop := {
''','''   of [%untag_imm], and of [tag_immediate], for the [Let] of
   [%tag_imm].
'''+(NOT_THE_CONTRACT % ('two of its laws are','first_class_slice'))+''' *)
Record first_class_slice (F : functions) (M : meaning F) : Prop := {
''')
rep('''   result of [Opaque_identity] (simplify/simplify_unary_primitive.ml,
   lines 729 to 731). *)
Record second_class_slice (F : functions) (M : meaning F) : Prop := {
''','''   result of [Opaque_identity] (simplify/simplify_unary_primitive.ml,
   lines 729 to 731).
'''+(NOT_THE_CONTRACT % ('four of its laws are','second_class_slice'))+''' *)
Record second_class_slice (F : functions) (M : meaning F) : Prop := {
''')

SIX=['add_equation_keeps','meet_keeps','add_env_extension_keeps','join_keeps',
     'add_get_tag_relation_keeps','add_is_int_relation_keeps']
def record(name):
    m=re.search(r'^Record '+name+r' \(F : functions\) \(M : meaning F\) : Prop := \{\n(.*?)\n\}\.\n',s,re.S|re.M)
    assert m, name
    fields=[' '.join(f.split()) for f in m.group(1).split(';')]
    out=[]; changed=[]
    for f in fields:
        fname,ftype=[x.strip() for x in f.split(':',1)]
        for l in SIX:
            if ftype=='law_%s F M' % l:
                ftype='law_guarded_%s F M' % l; changed.append(l)
        if ftype=='first_class_slice F M': ftype='guarded_first_class_slice F M'
        one='  guarded_%s : %s' % (fname,ftype)
        out.append(one if len(one)<=79 else '  guarded_%s :\n    %s' % (fname,ftype))
    text='Record guarded_%s (F : functions) (M : meaning F) : Prop := {\n' % name
    text+=';\n'.join(out)+'\n}.\n'
    return text,len(fields),changed
texts={}
for name in ['first_slice','join_slice','first_class_slice','second_class_slice']:
    texts[name]=record(name)
    print('guarded_%s: %d fields; guarded: %s' % (name,texts[name][1],texts[name][2]))
assert sorted(texts['first_slice'][2])==sorted(['add_equation_keeps','meet_keeps',
  'add_env_extension_keeps','add_get_tag_relation_keeps','add_is_int_relation_keeps'])
assert texts['join_slice'][2]==['join_keeps']
assert sorted(texts['first_class_slice'][2])==['add_equation_keeps','meet_keeps']
assert sorted(texts['second_class_slice'][2])==['add_env_extension_keeps','join_keeps']

rep('''(* A witness: an implementation, with a meaning of its graph that has
   the laws. *)
Definition witness {C : calls} (I : implementation C) : Prop :=
''','''(* ======================================================================== *)
(* The contract: the guarded records                                        *)
(* ======================================================================== *)

(* THE CONTRACT. Each record has the laws of its record above, field
   for field, with the six statements that are false of the compiler
   where the loader answers types replaced by the six laws
   [law_guarded_...]. [guarded_first_slice] has five of them,
   [guarded_join_slice] one ([law_guarded_join_keeps]),
   [guarded_first_class_slice] two (the equation and the meet), and
   [guarded_second_class_slice] those two and two more (the extension
   and the join). The records of the range have none of the six. *)
'''+texts['first_slice'][0]+'\n'+texts['join_slice'][0]+'\n'
   +texts['first_class_slice'][0]+'\n'+texts['second_class_slice'][0]+'''
(* A witness of the laws as a client with a quiet loader has them: an
   implementation, with a meaning of its graph that has the records of
   the drafts before. THIS IS NOT A WITNESS OF THE CONTRACT; that is
   [guarded_witness], below. The compiler's library is not such a
   witness where types of another unit are loaded (B4's input, reached
   from a source). *)
Definition witness {C : calls} (I : implementation C) : Prop :=
''')

rep('''(* A witness has the laws of the second class. *)
Lemma witness_has_the_second_class {C : calls} (I : implementation C) :
  witness I -> exists M : meaning (graph I), second_class_slice (graph I) M.
Proof.
  intros (M & Hfirst & Hjoin). exists M.
  exact (second_class_of_slices (graph I) M Hfirst Hjoin).
Qed.
''','''(* A witness has the laws of the second class. *)
Lemma witness_has_the_second_class {C : calls} (I : implementation C) :
  witness I -> exists M : meaning (graph I), second_class_slice (graph I) M.
Proof.
  intros (M & Hfirst & Hjoin). exists M.
  exact (second_class_of_slices (graph I) M Hfirst Hjoin).
Qed.

(* ----- The guarded records and the records of the drafts before. --------- *)

(* THE BRIDGE, FOR A CLIENT WITH A QUIET LOADER. Where the library was
   given a resolver that answers no type for a name of another unit,
   a guarded record gives its record of the drafts before, whole. A
   client applies it once, where it takes the record, and its proofs
   below use the laws as the drafts before state them. *)
Lemma first_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M -> guarded_first_slice F M -> first_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

Lemma join_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M -> guarded_join_slice F M -> join_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

Lemma first_class_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M -> guarded_first_class_slice F M -> first_class_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

Lemma second_class_slice_of_guarded (F : functions) (M : meaning F) :
  resolves_nothing M ->
  guarded_second_class_slice F M ->
  second_class_slice F M.
Proof.
  intros Hquiet Hguarded. destruct Hguarded.
  constructor;
    first
      [ assumption
      | match goal with
        | H : guarded_first_class_slice F M |- _ =>
          exact (first_class_slice_of_guarded F M Hquiet H)
        end
      | match goal with H : _ |- _ => exact (H Hquiet) end ].
Qed.

(* THE OTHER WAY, with no premise: a record of the drafts before gives
   its guarded record. So a witness that has the laws with no premise
   on the resolver has the contract by one line for each record. *)
Lemma guarded_of_first_slice (F : functions) (M : meaning F) :
  first_slice F M -> guarded_first_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor; first [ assumption | intros _; assumption ].
Qed.

Lemma guarded_of_join_slice (F : functions) (M : meaning F) :
  join_slice F M -> guarded_join_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor; first [ assumption | intros _; assumption ].
Qed.

Lemma guarded_of_first_class_slice (F : functions) (M : meaning F) :
  first_class_slice F M -> guarded_first_class_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor; first [ assumption | intros _; assumption ].
Qed.

Lemma guarded_of_second_class_slice (F : functions) (M : meaning F) :
  second_class_slice F M -> guarded_second_class_slice F M.
Proof.
  intros Hslice. destruct Hslice.
  constructor;
    first
      [ assumption
      | match goal with
        | H : first_class_slice F M |- _ =>
          exact (guarded_of_first_class_slice F M H)
        end
      | intros _; assumption ].
Qed.

(* The guarded laws of the first class are laws of the first guarded
   record, and those of the second class are laws of the two. *)
Lemma guarded_first_class_of_first_slice (F : functions) (M : meaning F) :
  guarded_first_slice F M -> guarded_first_class_slice F M.
Proof.
  intros Hslice. destruct Hslice. constructor; assumption.
Qed.

Lemma guarded_second_class_of_slices (F : functions) (M : meaning F) :
  guarded_first_slice F M ->
  guarded_join_slice F M ->
  guarded_second_class_slice F M.
Proof.
  intros Hfirst Hjoin.
  pose proof (guarded_first_class_of_first_slice F M Hfirst) as Hclass.
  destruct Hfirst, Hjoin. constructor; assumption.
Qed.

(* A WITNESS OF THE CONTRACT: an implementation, with a meaning of its
   graph that has the two guarded records. *)
Definition guarded_witness {C : calls} (I : implementation C) : Prop :=
  exists M : meaning (graph I),
    guarded_first_slice (graph I) M /\\ guarded_join_slice (graph I) M.

(* A witness of the laws with no premise on the resolver is a witness
   of the contract. *)
Lemma witness_is_guarded {C : calls} (I : implementation C) :
  witness I -> guarded_witness I.
Proof.
  intros (M & Hfirst & Hjoin). exists M.
  exact (conj (guarded_of_first_slice (graph I) M Hfirst)
           (guarded_of_join_slice (graph I) M Hjoin)).
Qed.

(* A witness of the contract whose meaning has it that the resolver
   answers no type for a name of another unit is a witness of the laws
   as the drafts before state them. *)
Lemma witness_of_guarded {C : calls} (I : implementation C) :
  (exists M : meaning (graph I),
     resolves_nothing M
     /\\ guarded_first_slice (graph I) M
     /\\ guarded_join_slice (graph I) M) ->
  witness I.
Proof.
  intros (M & Hquiet & Hfirst & Hjoin). exists M.
  exact (conj (first_slice_of_guarded (graph I) M Hquiet Hfirst)
           (join_slice_of_guarded (graph I) M Hquiet Hjoin)).
Qed.
''')

# ----- Words: the run on the compiler, in the comment of the plain shape. --
rep('''   are left (lines 350 to 356). A run on the compiler at the stable
   tip found no variable defined in the calls that it made
   (overnight-8dec/stream-b/b3/UNTAG-IMM-ON-THE-COMPILER-1.md). For
''','''   are left (lines 350 to 356). A run on the compiler at the stable
   tip found no variable defined in the calls of the meet, of the
   equation and of the arm of a [Switch] that it made. Its joins of
   one use are not such calls: the answer of nine of the ten defines
   the variable that the use brought
   (overnight-8dec/stream-b/b3/UNTAG-IMM-ON-THE-COMPILER-1.md). For
''')
assert max(len(l) for l in s.splitlines())<=80, [l for l in s.splitlines() if len(l)>80][:5]
open('TypesContractDraft32Spec.v','w').write(s)
print('ok')
