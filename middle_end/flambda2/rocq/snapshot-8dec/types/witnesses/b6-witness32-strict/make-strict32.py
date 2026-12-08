#!/usr/bin/env python3
# make-strict32.py : writes, in this folder, the two witness files of
# draft 32 and their two audit files, for the model in which a
# [Get_tag] relation holds only of a block, from the files for draft 31
# of b6/witness31-strict/: the number of the draft is changed, and
# each of the two witnesses gets the guarded records of draft 32, each
# a converse lemma of the Spec applied.
T = 'TEAM-FOLDER/'
W31 = T + 'overnight-8dec/stream-b/b6/witness31-strict/'

def rep(s, old, new, n=1):
    assert s.count(old) == n, (s.count(old), old[:70])
    return s.replace(old, new)

def number(s):
    assert 'Draft31' in s
    return (s.replace('Draft31', 'Draft32').replace('draft 31', 'draft 32')
             .replace('Witness31', 'Witness32'))

def guarded(prefix, functions, meaning, implementation, slices, witness,
            first, second):
    return '''(* The guarded records, which are the contract of draft 32: six laws
   have the premise [resolves_nothing] there. The witness has each of
   the six with no premise, so each guarded record is a converse lemma
   of the Spec applied. *)
Theorem %(p)sguarded_slices
    : Contract.guarded_first_slice %(f)s %(m)s
      /\\ Contract.guarded_join_slice %(f)s %(m)s.
Proof.
  destruct %(s)s as (Hfirst & Hjoin).
  exact (conj (Contract.guarded_of_first_slice _ _ Hfirst)
           (Contract.guarded_of_join_slice _ _ Hjoin)).
Qed.

Theorem %(p)sis_a_guarded_witness
    : Contract.guarded_witness %(i)s.
Proof.
  exact (Contract.witness_is_guarded _ %(w)s).
Qed.

Theorem %(p)shas_the_guarded_first_class
    : Contract.guarded_first_class_slice %(f)s
        %(m)s.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           %(c1)s).
Qed.

Theorem %(p)shas_the_guarded_second_class
    : Contract.guarded_second_class_slice %(f)s
        %(m)s.
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           %(c2)s).
Qed.

(* The meaning of the witness has the premise of the six guarded laws:
   the model has no resolver. So the witness is no evidence for the
   six laws where a resolver answers types. *)
Lemma %(p)sresolves_nothing
    : Contract.resolves_nothing %(m)s.
Proof. exact I. Qed.

''' % dict(p=prefix, f=functions, m=meaning, i=implementation, s=slices,
           w=witness, c1=first, c2=second)

ANCHOR = '(* The two predicates of the range, of the witness. *)\n'

# The witness with the join that forgets.
s = number(open(W31 + 'TypesContractDraft31Strict.v').read())
s = rep(s, '''   the width of the meaning; [strict_model_has_the_quiet_slice], the
   laws of the resolver, where every environment is quiet;
''', '''   the width of the meaning; [strict_model_has_the_quiet_slice], the
   laws of the resolver, where every environment is quiet;
   [strict_model_guarded_slices], [strict_model_is_a_guarded_witness],
   [strict_model_has_the_guarded_first_class] and
   [strict_model_has_the_guarded_second_class], the guarded records;
''')
s = rep(s, ANCHOR,
        guarded('strict_model_', 'strict_functions', 'strict_meaning',
                'strict_implementation', 'strict_slices',
                'strict_model_is_a_witness',
                'strict_model_has_the_first_class',
                'strict_model_has_the_second_class') + ANCHOR)
open('TypesContractDraft32Strict.v', 'w').write(s)

# The witness with [cut_and_add].
s = number(open(W31 + 'TypesContractDraft31CutAndAdd.v').read())
s = rep(s, '''   [cut_and_add_has_the_quiet_slice], the laws of the resolver, where
   every environment is quiet;
''', '''   [cut_and_add_has_the_quiet_slice], the laws of the resolver, where
   every environment is quiet;
   [cut_and_add_model_guarded_slices],
   [cut_and_add_model_is_a_guarded_witness],
   [cut_and_add_model_has_the_guarded_first_class] and
   [cut_and_add_model_has_the_guarded_second_class], the guarded
   records;
''')
s = rep(s, ANCHOR,
        guarded('cut_and_add_model_', 'cut_and_add_functions',
                'cut_and_add_meaning', 'cut_and_add_implementation',
                'cut_and_add_slices', 'cut_and_add_model_is_a_witness',
                'cut_and_add_model_has_the_first_class',
                'cut_and_add_model_has_the_second_class') + ANCHOR)
s = rep(s, '''   [witness_at_the_compilers_get_tag] and [witness_at_repaired_choices]
   are the two cases [only_get_tag_of_blocks] (FlambdaMeetChoicesSpec.v)
''', '''   [witness_at_the_compilers_get_tag],
   [guarded_witness_at_the_compilers_get_tag] and
   [witness_at_repaired_choices]
   are the two cases [only_get_tag_of_blocks] (FlambdaMeetChoicesSpec.v)
''')
s = rep(s, '''(* At the compiler's type at [Get_tag] it has the laws with no domain
''', '''(* There it is a witness of the contract of the guarded records. *)
Theorem guarded_witness_at_the_compilers_get_tag (fuel : nat) (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.guarded_witness
    (model_implementation (cut_and_add only_get_tag_of_blocks)
       only_get_tag_of_blocks fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  exact (Contract.witness_is_guarded _
           (witness_at_the_compilers_get_tag fuel A join_choices join_depth
              join_fuel target_width)).
Qed.

(* At the compiler's type at [Get_tag] it has the laws with no domain
''')
open('TypesContractDraft32CutAndAdd.v', 'w').write(s)

# The two audits.
NAMES = ['guarded_slices', 'is_a_guarded_witness',
         'has_the_guarded_first_class', 'has_the_guarded_second_class',
         'resolves_nothing']
s = number(open(W31 + 'AuditTypesContractDraft31Strict.v').read())
s = rep(s, 'Print Assumptions strict_target_width.\n',
        'Print Assumptions strict_target_width.\n'
        + ''.join('Print Assumptions strict_model_%s.\n' % n for n in NAMES))
s = rep(s, 'Check strict_target_width.\n',
        'Check strict_target_width.\n'
        + ''.join('Check strict_model_%s.\n' % n for n in NAMES))
open('AuditTypesContractDraft32Strict.v', 'w').write(s)
s = number(open(W31 + 'AuditWitness31Strict.v').read())
s = rep(s, 'Print Assumptions cut_and_add_target_width.\n',
        'Print Assumptions cut_and_add_target_width.\n'
        + ''.join('Print Assumptions cut_and_add_model_%s.\n' % n
                  for n in NAMES)
        + 'Print Assumptions guarded_witness_at_the_compilers_get_tag.\n')
s = rep(s, 'Check cut_and_add_target_width.\n',
        'Check cut_and_add_target_width.\n'
        + ''.join('Check cut_and_add_model_%s.\n' % n for n in NAMES)
        + 'Check guarded_witness_at_the_compilers_get_tag.\n')
open('AuditWitness32Strict.v', 'w').write(s)
