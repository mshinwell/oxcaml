(* A check, in scratch, beside NumbersInRange.v of draft 32 of the
   types contract. Nothing here is in the tree.

   The predicate of types of the witness of the range holds of the
   unknown type of the naked immediates, and does not hold of the type
   that [tag_immediate] makes of it. So "the type that [tag_immediate]
   makes of a type whose numbers are in range has its numbers in
   range" is false of the witness. It holds of the alias type of a
   simple in range ([tag_immediate_of_alias_numbers_in_range]), and
   [law_range_tag_immediate] of TypesContractDraft32Spec.v is stated
   for such a type only. *)
From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar NumbersInRange.

Lemma unknown_naked_immediate_in_range (b : bool) :
  type_numbers_in_range b (unknown (Naked_number Kind_naked_immediate)).
Proof. exact (unknown_numbers_in_range b _). Qed.

Lemma tag_immediate_of_unknown_not_in_range (b : bool) :
  ~ type_numbers_in_range b
      (tag_immediate (unknown (Naked_number Kind_naked_immediate))).
Proof.
  intros [Hstorable | (s & Halias & _)]; [ | discriminate Halias ].
  destruct Hstorable
    as [[H | H]
       | [H
         | [(imms & H & _)
           | [(imms & H & _) | [(_ & H) | (s & H & _)]]]]];
    discriminate H.
Qed.
