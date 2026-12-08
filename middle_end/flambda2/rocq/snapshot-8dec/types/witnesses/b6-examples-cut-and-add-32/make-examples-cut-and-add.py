#!/usr/bin/env python3
# make-examples-cut-and-add.py : writes, in this folder, the examples of
# draft 32 for the witness with [cut_and_add] inside the meet at the
# choices [only_get_tag_of_blocks], from B1's two files of examples
# (the bytes of b6/witness32-strict): the join inside the meet, the
# choices of the meet and the names of the witness's theorems are
# changed, and nothing else. It writes the two audit files too.
T = 'TEAM-FOLDER/'
W32 = T + 'overnight-8dec/stream-b/b6/witness32-strict/'
PROOF = 'the_choices the_choices_sound\n           eq_refl eq_refl'

def rep(s, old, new, n):
    assert s.count(old) == n, (s.count(old), old[:70])
    return s.replace(old, new)

HEAD = '''(* The %s of %s, for the witness
   with the join [cut_and_add] inside the meet, at the choices
   [only_get_tag_of_blocks] of the meet: the type
   [blocks_with_these_tags] at [Get_tag], a known variable is not
   defined again, the variables of a single case are lifted.

   This file is in scratch. It is written by
   make-examples-cut-and-add.py from that file, which is B1's: the join
   inside the meet, the choices of the meet and the names of the
   witness's theorems are changed, and nothing else. The head comment
   of that file says what each example is. The test of the join at a
   join point is the repaired one, as there. *)

'''

NAMES = '''
(* The join inside the meet, and the choices of the meet. *)
Definition the_choices : meet_choices := only_get_tag_of_blocks.
Definition the_join : join_scoped_envs := cut_and_add the_choices.

Lemma the_choices_sound : get_tag_choice_sound the_choices.
Proof. left. reflexivity. Qed.
'''

def common(s, what, name):
    i = s.index('From Stdlib Require Import')
    s = HEAD % (what, name) + s[i:]
    s = s.replace('forgetful_join repaired_choices', 'the_join the_choices')
    assert 'forgetful_join' not in s
    return s

# The ten examples.
s = common(open(W32 + 'TypesContractDraft32Examples.v').read(),
           'ten examples', 'TypesContractDraft32Examples.v')
s = rep(s, '''  FlambdaJoinBroughtInEmptySpec TypesContractDraft32Spec
  TypesContractDraft32Model.
Import ListNotations.
''', '''  FlambdaJoinBroughtInEmptySpec FlambdaMeetChoicesSpec
  TypesContractDraft32Spec TypesContractDraft32Model CutAndAdd
  TypesContractDraft32CutAndAdd.
Import ListNotations.
''' + NAMES, 1)
s = rep(s, 'forgetful_functions fuel nat ',
        'cut_and_add_functions the_choices fuel nat\n    ', 1)
s = rep(s, 'forgetful_meaning fuel nat ',
        'cut_and_add_meaning the_choices fuel nat\n    ', 1)
s = rep(s, 'forgetful_slices fuel nat',
        'cut_and_add_slices ' + PROOF + ' fuel nat', 1)
s = rep(s, 'forgetful_unrestricted fuel nat',
        'cut_and_add_unrestricted ' + PROOF + ' fuel nat', 1)
s = rep(s, 'model_has_the_first_class Constants.fuel nat',
        'cut_and_add_model_has_the_first_class ' + PROOF
        + ' Constants.fuel nat', 1)
s = rep(s, 'model_has_the_second_class Constants.fuel nat',
        'cut_and_add_model_has_the_second_class ' + PROOF
        + ' Constants.fuel nat', 2)
assert 'forgetful' not in s
assert 'model_has_' not in s.replace('cut_and_add_model_has_', '')
open('ExamplesCutAndAdd.v', 'w').write(s)

a = open(W32 + 'AuditTypesContractDraft32Examples.v').read()
a = rep(a, 'TypesContractDraft32Examples', 'ExamplesCutAndAdd', 1)
open('AuditExamplesCutAndAdd.v', 'w').write(a)

# The example of the range, at the witness.
s = common(open(W32 + 'RangeExamplesWitness.v').read(),
           'example of the range', 'RangeExamplesWitness.v')
s = rep(s, '''  TypesContractDraft32Spec TypesContractDraft32Model \
RangeExamples.
Import ListNotations.
''', '''  FlambdaMeetChoicesSpec TypesContractDraft32Spec
  TypesContractDraft32Model CutAndAdd TypesContractDraft32CutAndAdd
  RangeExamples.
Import ListNotations.
''' + NAMES, 1)
CLASS = 'the_choices the_choices_sound\n       eq_refl eq_refl'
s = rep(s, '(model_has_the_first_class fuel A',
        '(cut_and_add_model_has_the_first_class ' + CLASS + ' fuel A', 3)
s = rep(s, '(model_has_the_range_laws fuel A join_choices join_depth '
        'join_fuel',
        '(cut_and_add_model_has_the_range_laws the_choices fuel A join_choices'
        '\n       join_depth join_fuel', 3)
s = rep(s, 'pose proof (model_has_the_first_class fuel nat '
        'Join_env.repaired_choices',
        'pose proof (cut_and_add_model_has_the_first_class the_choices\n'
        '                the_choices_sound eq_refl eq_refl fuel nat\n'
        '                Join_env.repaired_choices', 3)
s = rep(s, 'pose proof (model_has_the_range_laws fuel nat',
        'pose proof (cut_and_add_model_has_the_range_laws the_choices'
        '\n                fuel nat', 2)
s = rep(s, 'exact (model_has_the_second_class fuel nat '
        'Join_env.repaired_choices 5',
        'exact (cut_and_add_model_has_the_second_class the_choices\n'
        '           the_choices_sound eq_refl eq_refl fuel nat\n'
        '           Join_env.repaired_choices 5', 1)
s = rep(s, 'exact (model_has_the_second_range_laws fuel nat',
        'exact (cut_and_add_model_has_the_second_range_laws the_choices'
        '\n           fuel nat', 1)
s = rep(s, 'forgetful_functions fuel nat ',
        'cut_and_add_functions the_choices fuel nat\n    ', 1)
s = rep(s, 'forgetful_meaning fuel nat ',
        'cut_and_add_meaning the_choices fuel nat\n    ', 1)
s = rep(s, 'forgetful_range_meaning fuel nat ',
        'cut_and_add_range_meaning the_choices fuel nat\n    ', 1)
s = rep(s, 'forgetful_second_range_meaning fuel nat ',
        'cut_and_add_second_range_meaning the_choices fuel nat\n    ', 1)
s = rep(s, 'Meet.meet no_join repaired_choices',
        'Meet.meet no_join the_choices', 2)
assert 'forgetful' not in s
assert 'model_has_' not in s.replace('cut_and_add_model_has_', '')
assert ' repaired_choices' not in s.replace('Join_env.repaired_choices', '')
open('RangeExamplesCutAndAdd.v', 'w').write(s)

a = open(W32 + 'AuditRangeExamples.v').read()
a = a.replace('RangeExamplesWitness', 'RangeExamplesCutAndAdd')
assert 'RangeExamplesCutAndAdd' in a
open('AuditRangeExamplesCutAndAdd.v', 'w').write(a)
