(* THIS IS NO LAW OF THE DRAFT. A file in scratch, beside draft 30 of
   the types contract. Nothing here is in the tree.

   The two statements here say that the range of an environment
   crosses [let u = %untag_imm o] and [let x = %tag_imm n]. The Spec of
   draft 30 (TypesContractDraft30Spec.v) has no law that gives them:
   [law_range_meet] and [law_range_add_equation] ask that the numbers
   of the types are in range, and no law says that of a type that
   [tagged_immediate_alias_to] or [tag_immediate] makes.

   THEY ARE FALSE OF THE MODEL'S PRESENT RANGE WITNESS
   (NumbersInRange.v, lines 168 to 198). That witness says that the
   numbers of an environment are in range if each type that it answers
   for a name is an alias type of a simple in range or one of five
   forms, and the type of a canonical name is one of the five: unknown
   or bottom; the type of every tagged immediate; a set of naked
   immediates; a set of tagged immediates; the type that a binder
   gives. After [let u = %untag_imm o], where o is a name of which no
   number is known, the canonical name of o stores the type that
   [tagged_immediate_alias_to] makes for u
   (tmp/PLAN/rearr/types-contract/untag-imm-read-1/UNTAG-IMM-CASES-1.tsv,
   cases 5 to 8, a reading), which is none of the five. After
   [let x = %tag_imm n], x stores the type that [tag_immediate] makes.
   So no theorem about the model's witness may take either statement
   as a premise.

   THEY ARE TRUE OF THE COMPILER by the reading at [range_meaning] of
   the Spec: both predicates hold of every environment and of every
   type, because no constant of the compiler is out of range.

   They become laws when a witness has them. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaArity
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  TypesContractDraft30Spec.
Import ListNotations.
Import Contract.

Section Statements.

Variable F : functions.
Variable M : meaning F.
Variable R : range_meaning F.

(* Where the numbers of an environment and of a type are in range, and
   [meet_shape] of that environment, that type and the shape of a
   variable answers an environment, the numbers of the environment
   answered are in range. *)
Definition range_crosses_meet_shape : Prop :=
  forall (te te' : tenv F) (t shape : ty F) (u : variable),
    fits M te ->
    type_fits M te t ->
    type_fits M te shape ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t ->
    tagged_immediate_alias_to F u shape ->
    meet_shape F te t shape (Ok te') ->
    env_numbers_in_range R te'.

(* Where the numbers of an environment and of a type are in range, an
   equation of the type that [tag_immediate] makes of that type, in
   the domain of [law_add_equation], answers an environment whose
   numbers are in range. *)
Definition range_crosses_tag_immediate_equation : Prop :=
  forall (te te' : tenv F) (n : name) (t tagged : ty F),
    fits M te ->
    equation_in_domain F M te n tagged ->
    type_fits M te tagged ->
    env_numbers_in_range R te ->
    type_numbers_in_range R t ->
    tag_immediate F t tagged ->
    add_equation F te n tagged te' ->
    env_numbers_in_range R te'.

End Statements.
