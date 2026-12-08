#!/usr/bin/env python3
# make-model32.py : writes, in this folder, TypesContractDraft32Model.v
# for the strict tree, from my file for draft 31
# (b6/witness31-strict/TypesContractDraft31Model.v), with the changes
# that B1 made between the Model files of draft 31 and draft 32: the
# number of the draft, two places of the head comment, and five
# statements about the guarded records, each a converse lemma of the
# Spec applied. They are taken from B1's sealed file of draft 32 as
# they are.
T = 'TEAM-FOLDER/'
W31 = T + 'overnight-8dec/stream-b/b6/witness31-strict/'
D32 = T + 'tmp/PLAN/rearr/types-contract/draft32/'

def rep(s, old, new, n=1):
    assert s.count(old) == n, (s.count(old), old[:70])
    return s.replace(old, new)

b1 = open(D32 + 'TypesContractDraft32Model.v').read()

def piece(first, after):
    i = b1.index(first)
    j = b1.index(after, i)
    return b1[i:j]

slices = piece('(* The guarded records, which are the contract. The witness',
               '(* The laws with no domain, of the meaning of this file. *)')
witness = piece('(* It is a witness of the contract of the guarded records. *)',
                '(* The witness has the laws of the first class. *)')
first = piece('(* And the guarded record of the first class. *)',
              '(* The resolver of an environment, for the witness, and its')
second = piece('(* And the guarded record of the second class. *)',
               '(* The two predicates of the range, of the witness. *)')
assert slices.count('Theorem ') == 1 and slices.count('Lemma ') == 1
assert witness.count('Theorem ') == 1 and first.count('Theorem ') == 1
assert second.count('Theorem ') == 1

s = open(W31 + 'TypesContractDraft31Model.v').read()
s = rep(s, 'A DRAFT, in scratch, number 31:', 'A DRAFT, in scratch, number 32:')
s = s.replace('Draft31', 'Draft32')
s = rep(s, '''   (with draft 30) and WITNESS-MODEL-28.md, beside this file, have one
   row for each law.
''', '''   (with draft 30), WITNESS-MODEL-28.md (with draft 31) and
   WITNESS-MODEL-29.md, beside this file, have one row for each law.
''')
s = rep(s, '''   and [model_has_the_second_class] those of the second.
   That meet is not the compiler's, and not the model's n-way meet.
''', '''   and [model_has_the_second_class] those of the second.
   THE CONTRACT IS THE GUARDED RECORDS of the Spec, in which six laws
   have the premise [resolves_nothing]. The witness has each of the
   six with no premise, so it has the guarded records:
   [model_is_a_guarded_witness], [forgetful_guarded_slices],
   [model_has_the_guarded_first_class] and
   [model_has_the_guarded_second_class]. Its meaning has
   [resolves_nothing] ([model_resolves_nothing]): the model has no
   resolver. So the witness is no evidence for the six laws where a
   resolver answers types.
   That meet is not the compiler's, and not the model's n-way meet.
''')
s = rep(s, '(* The laws with no domain, of the meaning of this file. *)',
        slices + '(* The laws with no domain, of the meaning of this file. *)')
s = rep(s, '(* The witness has the laws of the first class. *)',
        witness + '(* The witness has the laws of the first class. *)')
s = rep(s, '(* The resolver of an environment, for the witness, and its',
        first + '(* The resolver of an environment, for the witness, and its')
s = rep(s, '(* The two predicates of the range, of the witness. *)',
        second + '(* The two predicates of the range, of the witness. *)')
open('TypesContractDraft32Model.v', 'w').write(s)
