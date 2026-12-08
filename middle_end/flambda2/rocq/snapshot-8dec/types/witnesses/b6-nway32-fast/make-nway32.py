#!/usr/bin/env python3
# make-nway32.py : writes, in this folder, the files of the model with
# the n-way join inside the meet for DRAFT 32 of the contract of the
# types, from the sealed folder b6/nway31-fast (draft 31, with the
# mend of the compiler's time). The number of the draft changes, and
# three statements are new, each a converse lemma of the Spec applied:
# the guarded record of the first class and [resolves_nothing] of the
# meaning (NwayFirstClassNoPremise.v), and the guarded record of the
# second class under the two laws of the aliases (JoinOneUseProved.v).
# The two audits of those files get them.
import os
T = 'TEAM-FOLDER/'
SRC = T + 'overnight-8dec/stream-b/b6/nway31-fast/'
OLD, NEW = '31', '32'

def rep(s, old, new, n=1):
    assert s.count(old) == n, (s.count(old), old[:70])
    return s.replace(old, new)

def number(s):
    return (s.replace('Draft' + OLD, 'Draft' + NEW)
             .replace('draft ' + OLD, 'draft ' + NEW)
             .replace('DRAFT ' + OLD, 'DRAFT ' + NEW))

same, numbered, more = [], [], []
for name in sorted(os.listdir(SRC)):
    if not name.endswith('.v'):
        continue
    s = open(SRC + name).read()
    t = number(s)
    if name == 'NwayFirstClass.v':
        t = rep(t, 'of b6/witness%s-strict, and against the' % OLD,
                'of b6/witness%s-strict, and against the' % NEW)
    plain = t
    if name == 'NwayFirstClassNoPremise.v':
        t = rep(t, '''           fuel target_width nway_call_keeps_passed_over).
Qed.

End Nway.
''', '''           fuel target_width nway_call_keeps_passed_over).
Qed.

(* The guarded record of the first class, which is the contract of
   draft 32: two of its laws have the premise [resolves_nothing].
   The n-way model has each with no premise, so the record is the
   converse lemma of the Spec applied. *)
Theorem nway_model_has_the_guarded_first_class
    : Contract.guarded_first_class_slice F M.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           nway_model_has_the_first_class_with_no_premise).
Qed.

(* The meaning has the premise of the guarded laws: the model has no
   resolver. So the witness is no evidence for those laws where a
   resolver answers types. *)
Lemma nway_resolves_nothing : Contract.resolves_nothing M.
Proof. exact I. Qed.

End Nway.
''')
    if name == 'JoinOneUseProved.v':
        t = rep(t, '''  exact (nway_model_has_the_second_class_under_the_statement A join_choices
           join_depth fuel target_width nway_join_of_one_plain_use).
Qed.
''', '''  exact (nway_model_has_the_second_class_under_the_statement A join_choices
           join_depth fuel target_width nway_join_of_one_plain_use).
Qed.

(* The guarded record of the second class, which is the contract of
   draft 32, under the same two laws: the converse lemma of the Spec
   applied. *)
Theorem nway_model_has_the_guarded_second_class_under_two (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_alias_made
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.law_call_keeps_equal
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.guarded_second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  intros Halias_made Hkeeps_equal.
  exact (Contract.guarded_of_second_class_slice _ _
           (nway_model_has_the_second_class_under_two A join_choices
              join_depth fuel target_width Halias_made Hkeeps_equal)).
Qed.
''')
        t = rep(t, '''     [law_alias_made] and [law_call_keeps_equal], which are not
     proved. *)
''', '''     [law_alias_made] and [law_call_keeps_equal], which are not
     proved.
   - [nway_model_has_the_guarded_second_class_under_two]: the guarded
     record of the second class of draft 32, under the same two. *)
''')
    if name == 'AuditNwayFirstClass%s.v' % OLD:
        t = rep(t, '''Check nway_quiet_slice.
''', '''Check nway_quiet_slice.
(* The guarded record of the first class, and the premise of its
   guarded laws. *)
Print Assumptions nway_model_has_the_guarded_first_class.
Print Assumptions nway_resolves_nothing.
Check nway_model_has_the_guarded_first_class.
Check nway_resolves_nothing.
''')
    if name == 'AuditJoinOneUseProved.v':
        t = rep(t, '''Print Assumptions nway_model_has_the_second_class_under_two.
''', '''Print Assumptions nway_model_has_the_second_class_under_two.

(* The guarded record of the second class, under the same two. *)
Check nway_model_has_the_guarded_second_class_under_two.
Print Assumptions nway_model_has_the_guarded_second_class_under_two.
''')
    out = (name.replace('Class' + OLD + '.v', 'Class' + NEW + '.v')
           if name.startswith('Audit') else name)
    open(out, 'w').write(t)
    (same if t == s else numbered if t == plain else more).append(out)
print('same bytes: %d; the number changed: %d; statements more: %d'
      % (len(same), len(numbered), len(more)))
print('SAME ' + ' '.join(same))
print('NUMBERED ' + ' '.join(numbered))
print('MORE ' + ' '.join(more))

# B2S's proof of the two laws of the aliases (b2/aliases-nway, its
# seal 39, on draft 30 beside b6/nway30-fast): the number of the draft
# changes in its two files and its audit, and nothing else.
B2 = T + 'overnight-8dec/stream-b/b2/aliases-nway/'
for name in ['AliasesCarried.v', 'AliasesCarriedNWay.v', 'AuditAliasesNway.v']:
    s = open(B2 + name).read()
    assert 'Draft30' in s
    t = (s.replace('Draft30', 'Draft' + NEW)
          .replace('draft 30', 'draft ' + NEW))
    open(name, 'w').write(t)
print("B2S's files, the number changed: AliasesCarried.v "
      "AliasesCarriedNWay.v AuditAliasesNway.v")

# The guarded record of the second class, with no premise.
open('NwayGuardedSecondClass.v', 'w').write('''(* THE MODEL WITH THE N-WAY JOIN INSIDE THE MEET HAS THE GUARDED RECORD
   OF THE SECOND CLASS OF DRAFT 32, WITH NO PREMISE, at the choices
   [only_get_tag_of_blocks].

   [nway_model_has_the_guarded_second_class]: the record
   [guarded_second_class_slice] of TypesContractDraft32Spec.v, of the
   functions [nway_functions] and the meaning [nway_meaning] of
   NwayFirstClass.v. It is the converse lemma of the Spec applied to
   B2S's [nway_model_has_the_second_class] (AliasesCarriedNWay.v), which
   has the record of the second class with no premise: B2S proved the
   two laws of the aliases, [law_alias_made] and
   [law_call_keeps_equal], which JoinOneUseProved.v has as premises. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  AliasesCarriedNWay.

Theorem nway_model_has_the_guarded_second_class (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.guarded_second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           (nway_model_has_the_second_class A join_choices join_depth fuel
              target_width)).
Qed.
''')
open('AuditNwayGuardedSecondClass.v', 'w').write('''From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  AliasesCarriedNWay NwayGuardedSecondClass.

(* B2S's record of the second class, with no premise. *)
Check (nway_model_has_the_second_class
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.second_class_slice
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_model_has_the_second_class.

(* The guarded record of the second class, with no premise. *)
Check (nway_model_has_the_guarded_second_class
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.guarded_second_class_slice
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_model_has_the_guarded_second_class.
''')
print('new: NwayGuardedSecondClass.v AuditNwayGuardedSecondClass.v')
