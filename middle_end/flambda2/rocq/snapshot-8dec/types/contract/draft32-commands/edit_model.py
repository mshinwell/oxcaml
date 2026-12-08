# The parts of the Model for draft 32, from the parts of the sealed
# Model of draft 31. No proof of a law is changed. New: the witness
# has the guarded records, which are the contract of draft 32, and its
# meaning has [resolves_nothing].
import shutil,glob,os
for f in glob.glob('orig-parts/part_*.txt'):
    shutil.copy(f, os.path.basename(f))
def edit(fn, pairs):
    s=open(fn).read()
    for old,new,count in pairs:
        assert s.count(old)==count, (fn, old[:80], s.count(old))
        s=s.replace(old,new)
    open(fn,'w').write(s)
edit('part_head.txt',[
('(* A DRAFT, in scratch, number 31:','(* A DRAFT, in scratch, number 32:',1),
('TypesContractDraft31Spec','TypesContractDraft32Spec',2),
('''   draft 28), WITNESS-MODEL-26.md (with draft 29), WITNESS-MODEL-27.md
   (with draft 30) and WITNESS-MODEL-28.md, beside this file, have one
   row for each law.
''','''   draft 28), WITNESS-MODEL-26.md (with draft 29), WITNESS-MODEL-27.md
   (with draft 30), WITNESS-MODEL-28.md (with draft 31) and
   WITNESS-MODEL-29.md, beside this file, have one row for each law.
''',1),
('''   and [model_has_the_second_class] those of the second.
   That meet is not the compiler's, and not the model's n-way meet.
''','''   and [model_has_the_second_class] those of the second.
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
''',1),
])
edit('part_forgetful.txt',[
('''(* The laws with no domain, of the meaning of this file. *)
Theorem forgetful_unrestricted
''','''(* The guarded records, which are the contract. The witness has each
   of the six laws with no premise on the resolver. *)
Theorem forgetful_guarded_slices
    : Contract.guarded_first_slice forgetful_functions forgetful_meaning
      /\\ Contract.guarded_join_slice forgetful_functions forgetful_meaning.
Proof.
  destruct forgetful_slices as (Hfirst & Hjoin).
  exact (conj (Contract.guarded_of_first_slice _ _ Hfirst)
           (Contract.guarded_of_join_slice _ _ Hjoin)).
Qed.

(* The meaning of the witness has the premise of the six guarded laws:
   the model has no resolver. *)
Lemma model_resolves_nothing : Contract.resolves_nothing forgetful_meaning.
Proof. exact I. Qed.

(* The laws with no domain, of the meaning of this file. *)
Theorem forgetful_unrestricted
''',1),
('''(* The witness has the laws of the first class. *)
Theorem model_has_the_first_class
    : Contract.first_class_slice forgetful_functions forgetful_meaning.
Proof.
  exact (Contract.first_class_of_first_slice forgetful_functions
           forgetful_meaning (proj1 forgetful_slices)).
Qed.
''','''(* It is a witness of the contract of the guarded records. *)
Theorem model_is_a_guarded_witness
    : Contract.guarded_witness forgetful_implementation.
Proof. exact (Contract.witness_is_guarded _ model_is_a_witness). Qed.

(* The witness has the laws of the first class. *)
Theorem model_has_the_first_class
    : Contract.first_class_slice forgetful_functions forgetful_meaning.
Proof.
  exact (Contract.first_class_of_first_slice forgetful_functions
           forgetful_meaning (proj1 forgetful_slices)).
Qed.

(* And the guarded record of the first class. *)
Theorem model_has_the_guarded_first_class
    : Contract.guarded_first_class_slice forgetful_functions
        forgetful_meaning.
Proof.
  exact (Contract.guarded_of_first_class_slice _ _
           model_has_the_first_class).
Qed.
''',1),
('''(* The two predicates of the range, of the witness. *)
Definition forgetful_range_meaning
''','''(* And the guarded record of the second class. *)
Theorem model_has_the_guarded_second_class
    : Contract.guarded_second_class_slice forgetful_functions
        forgetful_meaning.
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           model_has_the_second_class).
Qed.

(* The two predicates of the range, of the witness. *)
Definition forgetful_range_meaning
''',1),
])
for f in glob.glob('part_*.txt'):
    assert max(len(l) for l in open(f).read().splitlines())<=80, f
    assert 'Draft31' not in open(f).read(), f
print('ok')
