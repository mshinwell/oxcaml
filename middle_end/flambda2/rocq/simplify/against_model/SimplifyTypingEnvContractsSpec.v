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

(* THE CONTRACTS OF THE TYPING ENVIRONMENT: the claims about three
   declared functions of the compiler's library of types that Simplify
   calls where it records a use of a continuation, where it prunes the
   arms of a [Switch] and where it makes the environment of a handler:
   [T.meet], [T.Typing_env.add_equation] and [T.unknown_with_subkind].
   ONE GROUP, [environments], shared by every theorem of this folder
   that needs one of them, under the readings of SimplifyReadingsSpec.v.
   It changes no other group.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what it
   says and one line of evidence that begins ASSUMED: READ (lines of the
   OCaml original), TESTED (what a test compares), THE MODEL (what the
   model proves, and of what), or NONE. Evidence is not a proof. A file
   without a folder before it is under middle_end/flambda2/ of the tree
   of this commit; rocq/ is that of the model.

   WHICH MEET. [T.meet] is one of two functions of the compiler, by a
   flag (types/meet.ml 17 to 21): the binary one, which is the default,
   and the n-way one. The model has a text of the n-way one, and proves
   its contract of that text WITH THREE REPAIRS
   (rocq/types/meet/FlambdaMeetClosuresSpec.v,
   [meet_to_prove_sound_statement]), for a join that has its own
   contract. It has no text of the binary one. So no field here is
   proved of the function that runs.

   WHAT IS KNOWN FALSE OF THE COMPILER'S MEET. THE FOLLOWING THREE
   LIMITATIONS ARE HANDLED AS DESCRIBED BELOW. They do not exclude every
   failure of the full record. In particular, [meet_terms] and
   [equation_terms] fail under the variable-after-unit-change coverage
   stated in the account of those claims (README.md, the section CLAIMS
   THAT DO NOT HOLD OF THE COMPILER, the entry AN EQUATION OR A MEET
   AFTER THE CURRENT UNIT CHANGES); their present guards do not exclude
   it.
   1. THE STEP ON A [Get_tag] RELATION. Where a naked immediate is the
      tag of a name and is met with numbers, the compiler gives the
      name a type of blocks (types/meet_and_join.ml 1381 to 1394;
      types/meet_and_n_way_join.ml 1553). The model's meaning of the
      relation holds of an immediate too, so the answer is false of a
      valuation in which the name holds an immediate: the model proves
      that the compiler's meet loses a value there
      (rocq/types/meet/FlambdaMeetChoicesSpec.v,
      [compiler_meet_not_sound_outright_statement]; the input:
      FlambdaMeetExamplesSpec.v 104 to 178). The answer is true of
      every other value that the relation holds of
      (rocq/types/grammar/FlambdaTypeMeaningSpec.v,
      [relation_get_tag_statement]; FlambdaMeetChoicesSpec.v,
      [get_tag_reduction_of_block_statement]).
      SHUT OUT, in the fields that speak of a valuation, BY A PREMISE
      ON THE VALUATION: no name under a [Get_tag] relation, at any
      depth of a type of the environment or of a type met, holds an
      immediate ([tags_of_blocks], [type_tags_of_blocks],
      FlambdaModelTagsSpec.v). It holds after [let tag = Get_tag x]
      has run: the primitive has a value on no immediate. It is false
      where unboxing has recorded the tag of a parameter that is an
      immediate on this run: of that run the fields say nothing.
      WHAT THE TESTS SAY OF THIS PREMISE. The test "a value of both
      types has the meet" records as known every disagreement where
      one of the two types has a [Get_tag] relation in its text,
      whatever the name holds (tests/semantics/types/types_difftest.ml
      2401 to 2409). Its expected file prints one recorded case for
      each of two series, each with both meets: in both the name
      holds an immediate and is said to be a block
      (types_difftest.expected 259 to 275 and 344 to 357). The second
      series counts six recorded cases and prints one. THE SEVEN
      RECORDED CASES WERE RUN AGAIN for this file, outside the tree
      (the seeds 41019 of the first series and 50108, 50671, 50676,
      50806, 51106, 51425 of the second): in each the name under the
      relation holds a tagged immediate. SO NO RECORDED FAILURE IS OF
      A NAME THAT HOLDS A BLOCK.
      A BLOCK WHOSE TAG IS OUT OF RANGE needs no premise either: the
      model's relation holds of no number on it
      (rocq/types/meet/FlambdaMeetSpec.v 490 to 500), so no valuation
      that satisfies the environment has such a block under a relation
      that is read.
      The relations [Is_int] and [Is_null] need no premise: their
      steps are the same in the compiler's meet and in the meet that
      the model proves (rocq/types/meet/FlambdaMeet.v 1685 to 1699).
   2. WHAT A MEET KEEPS. That the environment answered is well formed
      is false in four known ways:
      (a) the n-way meet on two types that both name variables
      (FlambdaMeetChoicesSpec.v, [defining_again_not_keeps_statement]
      and [not_lifting_not_keeps_statement]);
      (b) both meets, where a meet makes a name an alias while it adds
      an equation on it (rocq/DECISIONS.md, T7-13), by a type met that
      names a variable;
      (c) the same THROUGH THE STEP OF 1, by the equation of two
      numbers on a tag, ALSO WHERE THE NAME UNDER THE RELATION HOLDS A
      BLOCK: the step makes it a block, an extension of its type is
      added, and the tag becomes an alias (rocq/status/T7.md 784 to
      812);
      (d) the model's text of the n-way meet with the compiler's
      choices, ON A TYPE THAT NAMES NOTHING BUT HAS TWO CASES, in an
      environment without an extension: each case makes two names
      aliases of one constant, the join of the two cases answers that
      the two names are aliases, and adding that is a meet of two
      types of the environment that both name variables (an instance
      computed for this file; it is not in the tree). CONFIRMED BY A RUN
      OF THE COMPILER on that instance, outside the tree: under the flag
      of the n-way join, the environment that [T.meet] answers has each
      of two new variables at two binding times, as the model's answer
      has, and with the heavy checks of the invariants on, [T.meet] does
      not return ("Cannot rebind"); under the default flag it answers no
      new variable and none stands at two binding times.
      SO [meet_kept] IS CLAIMED ONLY OF A MEET WITH THE TYPE OF ONE
      CONSTANT ([one_constant]: no case to join), in an environment
      in which no type has an extension with an equation, at any depth
      ([no_extensions]). That is the meet of an arm of a [Switch]. A
      premise on the valuation does not save it. NOT CLAIMED: the meet
      with the unknown type of a subkind, which has several cases
      where the subkind is a variant; and nothing of what an equation
      keeps. [no_extensions] is not claimed of the environment
      answered. EVERYWHERE ELSE, THAT THE ANSWER FITS IS A PREMISE
      ABOUT THE RUN ([meet_keeps], [equation_keeps], below), and no
      field: so for the meets and the equations of a fold over the
      arguments or the parameters of a continuation.
   3. THAT WHAT SATISFIES THE ENVIRONMENT ANSWERED SATISFIES THE ONE
      GIVEN IS IN NO FIELD. A meet of the compiler forgets: a relation
      of a naked immediate, the variable of a type that says whether a
      value is null, and with a mutable block it keeps the immediates
      of a variant (rocq/DECISIONS.md, T7-4, T7-5, T7-6; the test of
      types_difftest.ml 2417 to 2478 knows the three). So the
      environment answered may say less of a name than the one given.
      BUT IT FORGETS NO NAME ([meet_names], [equation_names]): every
      name that the environment given knows, the one answered knows.

   A BOTTOM ENVIRONMENT. In an environment of the compiler that is
   bottom every meet is [Bottom] (types/meet_and_join.ml 2509 to 2511).
   The fields speak of a valuation that satisfies the environment read,
   which is then not bottom. IT IS MEANT that an environment of the
   compiler that is bottom reads only as one of the model that is
   bottom; nothing proves it, and [meet_bottom] is false of a reading
   that does not keep the flag.

   NO FIELD SAYS THAT A FUNCTION RETURNS, and none that its answer is
   the answer of the model's function.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Flambda2_types Flambda_kind Name
  Or_bottom Target_system.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaSemanticsSpec FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export FlambdaModelTagsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What a type of the model names                                        *)
(* ======================================================================== *)

(* The names of every relation in a type, at any depth ([names_in],
   FlambdaModelTagsSpec.v, which also has [tag_names]: those of the
   [Get_tag] relations). *)
Definition relations_in (t : flambda_type) : list name :=
  names_in (map snd) t.

(* NO EXTENSION IN AN ENVIRONMENT: no type that it has for a name has,
   at any depth, an extension with an equation (in a case of a variant
   or of closures, or for when a variant is an immediate or a block).
   A premise of the field of what is kept (the head of this file, 2).
   WHICH ENVIRONMENTS HAVE ONE: those in which a variant of
   several cases has learnt something of another name in one case:
   after a meet or a join of such variants, and after the unboxing of
   a variant. *)
Definition no_extensions (tenv : Typing_env.t) : Prop :=
  forall (n : name) (ty : flambda_type)
    (mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    equation_names_with_kinds ty = [].

(* THE TYPE OF ONE CONSTANT: an alias of a constant. A meet with it
   keeps no two cases. *)
Definition one_constant (t : flambda_type) : Prop :=
  exists c : const, get_alias_opt t = Some (Const c).

(* A TYPE THAT NAMES NOTHING: no variable occurs in it, no relation, no
   equation of an extension, and each alias in it is of a constant of
   the kind at which it stands. So the unknown type of a subkind, and
   the type of one number. *)
Definition names_nothing (t : flambda_type) : Prop :=
  free_variables t = []
  /\ relations_in t = []
  /\ tag_names t = []
  /\ equation_names_with_kinds t = []
  /\ forall (s : simple) (k : flambda_kind),
       In (s, k) (aliases_with_kinds t) ->
       exists c : const, s = Const c /\ kind (type_for_const c) = k.

(* ======================================================================== *)
(* 2. A meet that the claims speak of                                       *)
(* ======================================================================== *)

(* THE PREMISES OF EVERY CLAIM ABOUT [T.meet]: the environment and the
   two types read, and they are inputs of which the model's contract of
   a meet speaks ([meet_inputs_well_formed],
   rocq/types/meet/FlambdaMeetSpec.v: the environment fits, the types
   fit it and are of one kind). *)
Definition meet_asked (R : readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) : Prop :=
  env_reads R te tenv
  /\ type_reads R ty1 t1
  /\ type_reads R ty2 t2
  /\ meet_inputs_well_formed tenv t1 t2.

(* What [T.meet] answers on such inputs has [holds]. *)
Definition meet_answers (R : readings)
    (holds :
       Typing_env.t -> flambda_type -> flambda_type ->
       Simplify.decl.Or_bottom.t (T.t * T.Typing_env.t) -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
    (t1 t2 : flambda_type),
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    if_returns (T.meet te ty1 ty2) (holds tenv t1 t2).

(* Where it answers a type and an environment: EVERY reading of the
   two has [holds]. *)
Definition ok_answers (R : readings)
    (holds :
       Typing_env.t -> flambda_type -> flambda_type -> Typing_env.t ->
       flambda_type -> Prop)
    : Prop :=
  meet_answers R
    (fun tenv t1 t2 answer =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
         (t : flambda_type),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads R te' tenv' ->
         type_reads R ty t ->
         holds tenv t1 t2 tenv' t).

(* THE VALUATIONS OF WHICH THE CLAIMS OF A MEET SPEAK: the static
   environment is valid; the valuation satisfies the environment
   strictly; and no name under a [Get_tag] relation, in the environment
   or in either type, holds an immediate in it (the head of this file,
   1). *)
Definition meet_valued (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) : Prop :=
  statics_valid statics
  /\ typing_env_satisfied_strictly statics valuation tenv
  /\ tags_of_blocks valuation tenv
  /\ type_tags_of_blocks valuation t1
  /\ type_tags_of_blocks valuation t2.

(* THE PREMISES OF EVERY CLAIM ABOUT [T.Typing_env.add_equation]: the
   environment, the name and the type read; the environment fits and
   the type fits it. *)
Definition equation_asked (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
    (tenv : Typing_env.t) (n : name) (t : flambda_type) : Prop :=
  env_reads R te tenv
  /\ name_of nm = Some n
  /\ type_reads R ty t
  /\ typing_env_fits tenv
  /\ type_fits tenv t.

(* EVERY reading of the environment that it answers on such inputs has
   [holds]. *)
Definition equation_answers (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (holds : Typing_env.t -> name -> flambda_type -> Typing_env.t -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
    (tenv : Typing_env.t) (n : name) (t : flambda_type),
    equation_asked R name_of te nm ty tenv n t ->
    if_returns (T.Typing_env.add_equation te nm ty)
      (fun te' =>
         forall tenv' : Typing_env.t,
           env_reads R te' tenv' -> holds tenv n t tenv').

(* The unknown type of a subkind that reads, at the 64-bit width:
   what [T.unknown_with_subkind] returns has [holds] for the kind and
   the subkind of the model. *)
Definition subkind_type_answers
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    (holds : flambda_kind -> param_subkind -> T.t -> Prop) : Prop :=
  forall (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (k : flambda_kind) (sk : param_subkind),
    subkind_of ks = Some (k, sk) ->
    if_returns
      (T.unknown_with_subkind alloc_mode
         Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (holds k sk).

(* ======================================================================== *)
(* 3. What is kept, as a premise about a run                                *)
(* ======================================================================== *)

(* NO CONTRACT: TWO PREMISES THAT A THEOREM MAY SHOW OF A CALL THAT ITS
   FUNCTION MAKES, where no field says what is kept (a meet with a
   type that is not of one constant, as the unknown type of a subkind;
   an environment in which a type has an extension; every equation).
   KNOWN FALSE OF SOME CALLS (the head of this file, 2): so each is of
   one call, and it is the invariant that the environments of a run
   are well formed, which nothing here checks. *)

(* What this meet answers keeps what it was given: for every reading,
   the environment answered keeps the one given ([typing_env_kept],
   rocq/types/meet/FlambdaMeetKeepsSpec.v: it fits, what fitted fits
   it, a simple keeps its kind, a name stays known), and the type
   answered fits it and is of the kind of the first type. *)
Definition meet_keeps (R : readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    : Prop :=
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t)
         (t1 t : flambda_type),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         type_reads R ty1 t1 ->
         type_reads R ty t ->
         typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1).

(* The same of what this equation answers. *)
Definition equation_keeps (R : readings) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) : Prop :=
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       forall tenv tenv' : Typing_env.t,
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         typing_env_kept tenv tenv').

(* ======================================================================== *)
(* 4. The group                                                             *)
(* ======================================================================== *)

(* TWO READINGS ARE ARGUMENTS OF THE GROUP, given as the readings of
   SimplifyReadingsSpec.v are: [name_of], a name of the compiler as the
   model's; and [subkind_of], a kind with a subkind as the model's kind
   and the subkind of a parameter (the [subkind_of] of
   SimplifyExprReadingsSpec.v is one). If [name_of] reads no name, the
   claims of an equation say nothing; if [subkind_of] reads none, those
   of the unknown types say nothing.
   [subkind_of] MUST READ NONE FOR A SUBKIND THAT THE MODEL HAS NOT: an
   array, a block of floats, a variant with a constructor whose fields
   are not all values. The reading of the tests of the terms reads the
   first two as the subkind [Subkind_anything] and the third as a tag
   that is undetermined ([convert_subkind], tests/tools/flsemantics.ml
   1790 to 1851; rocq/terms/FlambdaKindModel.v 170 to 181). OF THAT
   READING THE GROUP IS FALSE, whatever the function (tested, outside
   the tree): the unknown type of an array does not read
   ([subkind_type_reads]); the immediate 0 is of the subkind
   [Subkind_anything], nullable or not, and does not have the type of a
   block of floats, and a block of an undetermined tag does not have the
   type of the variant ([subkind_type_ok]). *)
Record environments (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop := {
  (* [T.meet], where it answers a type and an environment: the two
     read. NOT THAT WHAT THEY READ AS FITS: that is [meet_kept]. No
     premise on a tag: the step of [Get_tag] changes what the answer
     says, not that it reads. *)
  (* ASSUMED. NONE: that a value of the compiler reads is shown nowhere
     (the head of SimplifyReadingsSpec.v). The tests convert the type
     and the types of the names of the environment that both meets
     answer (tests/semantics/types/types_difftest.ml 1341 to 1343 and
     2376 to 2378). *)
  meet_answer_reads :
    meet_answers R
      (fun _ _ _ answer =>
         forall (ty : T.t) (te' : T.Typing_env.t),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           (exists t : flambda_type, type_reads R ty t)
           /\ exists tenv' : Typing_env.t, env_reads R te' tenv');
  (* [T.meet] LOSES NO VALUE: where it answers a type and an
     environment, a valuation of which the claims speak
     ([meet_valued]) and a value that has both types under it give a
     valuation that agrees with the first on what the environment given
     knew, satisfies the environment answered strictly and gives the
     value the type answered; AND in which no name under a [Get_tag]
     relation of the environment answered or of the type answered
     holds an immediate, so that the next meet has its premise. *)
  (* ASSUMED. Tested: on generated types and values, of both meets, a
     value of both types has the type answered and what the environment
     answered says of the names is true (types_difftest.ml 2355 to
     2415); the disagreements are those of the head of this file, 1.
     The model: [meet_sound] of the n-way meet with three repairs
     (FlambdaMeetClosuresSpec.v, [meet_to_prove_sound_statement]); the
     repair of [Get_tag] is not needed where the name is no immediate
     ([relation_get_tag_statement]). The other two repairs concern
     what a meet defines. No counterexample to this port claim arising
     from those two choices is established here, and the claim is not
     proved. THE JOIN INSIDE THE MEET: the model proves that its text
     of the n-way join does NOT have the contract that the theorem of the
     meet asks of a join (rocq/types/join/FlambdaJoinRepairSpec.v,
     [model_join_scoped_envs_not_sound_statement]). A CASE IS KNOWN OF
     [model_meet_expanded_head]: the model's own text of the compiler's
     meet (the compiler's choices, join depth 5, fuel 20 of each kind)
     has not [meet_expanded_head_sound]
     ([model_meet_not_sound_in_range_statement],
     rocq/types/join/FlambdaJoinMeetCarriedSpec.v 373 to 375). WHICH
     GUARDS OF THIS CLAIM ITS INPUTS AND ITS VALUATION SATISFY: the two
     model input triples satisfy [meet_inputs_well_formed]
     ([carried_inputs_statement]), and the valuation of each has
     [meet_valued] ([carried_valued_statement],
     FlambdaModelMeetCarriedValuedSpec.v). This discharges those two
     guards, not the readings or call-result premises of this claim.
     NOT SHOWN HERE: that the model's whole [model_meet] returns the
     offending result on these converted input types; that state
     readings identify a compiler call and its inputs and valuation
     with this instance; that that compiler call agrees with the
     model's text. NONE for the last clause, of the tags in the
     answer. *)
  meet_ok :
    ok_answers R
      (fun tenv t1 t2 tenv' t =>
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           type_satisfied statics valuation v t1 ->
           type_satisfied statics valuation v t2 ->
           exists valuation' : env,
             extended_from tenv valuation valuation'
             /\ typing_env_satisfied_strictly statics valuation' tenv'
             /\ type_satisfied statics valuation' v t
             /\ tags_of_blocks valuation' tenv'
             /\ type_tags_of_blocks valuation' t);
  (* [T.meet], where it answers [Bottom]: no value has both types under
     a valuation of which the claims speak. *)
  (* ASSUMED. Tested: the same test, where the meet is bottom and a
     value has both types (types_difftest.ml 2367 to 2374); no
     disagreement is recorded. The model: [meet_bottom_sound], which
     follows from [meet_sound] (FlambdaMeetSpec.v,
     [meet_answers_bottom_statement]), of the same repaired meet. *)
  meet_bottom :
    meet_answers R
      (fun tenv t1 t2 answer =>
         answer = Simplify.decl.Or_bottom.Bottom ->
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2));
  (* [T.meet] CHANGES NOTHING OF WHAT MAY OCCUR IN TERMS: a simple may
     occur in terms under the environment answered exactly if it may
     under the environment given. (For a variable [x] it is
     [in_scope_in_terms], by the definition of [mem_simple].) No
     premise on a tag: the step of [Get_tag] gives a type to a name
     that is known. *)
  (* ASSUMED. Read: a meet, and the join inside it, define variables
     with the name mode of those that exist only in types
     (types/meet_and_n_way_join.ml 258 to 261 and 456 to 458;
     types/env/meet_env.ml 321 and 332; types/env/join_env.ml 1589 and
     1653). The model: no new variable in terms
     (rocq/types/meet/FlambdaMeetTermsSpec.v,
     [meet_to_prove_keeps_terms_statement]) and the names known keep
     their name modes ([keeps_names], FlambdaMeetSpec.v), of the
     repaired meet. NOT READ: that no meet defines a symbol. That none
     removes a name is [meet_names]. A CASE IS KNOWN under the
     variable-after-unit-change coverage stated in the account of these
     claims (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER,
     the entry AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES). The
     current guards do not exclude that membership loss. The source witness
     and two test runs outside this tree are recorded separately; the
     runs do not establish the formal reading or all model-fit guards. *)
  meet_terms :
    ok_answers R
      (fun tenv _ _ tenv' _ =>
         forall s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv' s
           = Typing_env.mem_simple (Some Name_mode.normal) tenv s);
  (* [T.meet] FORGETS NO NAME: every name that the environment given
     knows, at any name mode, the environment answered knows. (So a
     valuation that keeps what the environment answered knows keeps
     what an environment before it knew.) No premise on a tag. *)
  (* ASSUMED. Read: types/env/typing_env.ml 525 to 550 (a variable is
     known if the map of the names has it, a symbol if the set of the
     defined symbols has it) and 696 to 699 (symbols are added to that
     set); types/env/cached_level.ml 52 to 70 (a binding of the map is
     added or replaced). NOT READ: every path from a meet, and from
     the join inside it, to those functions. The model: the names keep
     their bindings ([keeps_names]) and the same symbols are defined
     ([meet_env_extends], FlambdaMeetSpec.v), of the repaired meet.
     Tested, outside the tree, of the meets with the type of one
     constant only (the test of [meet_kept]); TO BE TESTED of the
     others. *)
  meet_names :
    ok_answers R
      (fun tenv _ _ tenv' _ =>
         forall n : name,
           Typing_env.mem None tenv n = true ->
           Typing_env.mem None tenv' n = true);
  (* [T.meet] of an alias of a simple that may occur in terms, as its
     first type: the type answered reads as that alias type. No premise
     on a tag: the answer is the input. *)
  (* ASSUMED. Read: types/env/meet_env.ml 442 to 509 (the answer is the
     left input where the first type is an alias);
     types/meet_and_join.ml 64 to 69 and 2509 to 2521;
     types/meet_and_n_way_join.ml 3148 to 3160. *)
  meet_alias_left :
    meet_answers R
      (fun tenv t1 _ answer =>
         forall (s : simple) (ty : T.t) (te' : T.Typing_env.t),
           get_alias_opt t1 = Some s ->
           Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           type_reads R ty t1);
  (* The same of an alias as the second type, where the first is no
     alias. *)
  (* ASSUMED. Read: the same lines (the right input). *)
  meet_alias_right :
    meet_answers R
      (fun tenv t1 t2 answer =>
         forall (s : simple) (ty : T.t) (te' : T.Typing_env.t),
           get_alias_opt t1 = None ->
           get_alias_opt t2 = Some s ->
           Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           type_reads R ty t2);
  (* WHAT A MEET WITH THE TYPE OF ONE CONSTANT KEEPS, where no type of
     the environment and neither type met has an extension: the
     environment answered keeps the one given ([typing_env_kept],
     rocq/types/meet/FlambdaMeetKeepsSpec.v: it fits, what fitted fits
     it, a simple keeps its kind, a name stays known); the type
     answered fits it and is of the kind of the types met. So the
     environment of an arm of a [Switch] fits.
     NOT OF A TYPE OF SEVERAL CASES, NOT WHERE A TYPE HAS AN EXTENSION:
     known false (the head of this file, 2); there [meet_keeps] is a
     premise of the theorem. NOT THAT THE ENVIRONMENT ANSWERED HAS NO
     EXTENSION. *)
  (* ASSUMED. Tested in part: of both meets, the model's predicate of
     well-formed types is true of the type answered and of what the
     environment answered says of the names, where it is true of the
     two types (types_difftest.ml 1662 to 1676); and where a tag is
     given one number, both meets see what the model sees and no name
     has a type that is no alias and a canonical element that is not
     itself (rocq/status/T7.md 818 to 824). The model:
     [meet_keeps_well_formed] of the repaired meet
     (FlambdaMeetKeepsSpec.v, [meet_of_types_keeps_statement]). NOT
     KNOWN FALSE with the premises; NOT PROVED. TESTED IN PART FOR
     THIS CLAIM, outside the tree: in 2835 environments (5 fixed, the
     others generated; 170 more were left out, which have an extension
     or are bottom), under each flag, of each of the 118436 meets with
     the type of one constant that are not [Bottom]: the environment
     answered, read back, passes the model's tests of a well-formed
     environment and of well-formed types; no name has the bottom
     type; every name known is known; a name keeps the kind of its
     type; the type answered is well formed, its variables are known
     and it has the kind of the first type; and in the compiler's
     environment no variable stands at two binding times, a name whose
     type is no alias is its own canonical element, and a name whose
     type is an alias has the canonical element of the target. NOT
     TESTED: that the environment answered is kinded and that its
     equations are; and the two parts of [typing_env_kept] that are of
     every type and of every simple (what fitted fits; a simple keeps
     its kind). *)
  meet_kept :
    ok_answers R
      (fun tenv t1 t2 tenv' t =>
         no_extensions tenv ->
         equation_names_with_kinds t1 = [] ->
         equation_names_with_kinds t2 = [] ->
         one_constant t1 \/ one_constant t2 ->
         typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1);
  (* [T.Typing_env.add_equation]: the environment that it returns
     reads. *)
  (* ASSUMED. NONE, as for [meet_answer_reads]. *)
  equation_answer_reads :
    forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t)
      (ty : T.t) (tenv : Typing_env.t) (n : name) (t : flambda_type),
      equation_asked R name_of te nm ty tenv n t ->
      if_returns (T.Typing_env.add_equation te nm ty)
        (fun te' => exists tenv' : Typing_env.t, env_reads R te' tenv');
  (* [T.Typing_env.add_equation] LOSES NO VALUATION: a valuation that
     satisfies the environment given strictly, in which the name has a
     value of the type and no name under a [Get_tag] relation of the
     environment or of the type holds an immediate, gives a valuation
     that agrees with it on what that environment knew, satisfies the
     environment returned strictly, and in which no name under a
     [Get_tag] relation of that environment holds an immediate. In
     particular that environment is not bottom. *)
  (* ASSUMED. Read: types/flambda2_types.ml 21 to 22;
     types/env/meet_env.ml 279 to 305 and 369 to 371 (the type is met
     with the type that the name has; an equation that is bottom makes
     the environment bottom). The model: [add_equation_sound] of the
     function made of the repaired meet (FlambdaMeetClosuresSpec.v,
     [typing_env_functions_of_meet_to_prove_statement]). The test
     observations recorded for [equation_terms] concern normal-mode
     membership; they do not establish this whole claim. NONE for the
     last clause. *)
  equation_ok :
    equation_answers R name_of
      (fun tenv n t tenv' =>
         forall (statics : static_env) (valuation : env) (v : value),
           statics_valid statics ->
           typing_env_satisfied_strictly statics valuation tenv ->
           tags_of_blocks valuation tenv ->
           type_tags_of_blocks valuation t ->
           value_of_name valuation n = Some v ->
           type_satisfied statics valuation v t ->
           exists valuation' : env,
             extended_from tenv valuation valuation'
             /\ typing_env_satisfied_strictly statics valuation' tenv'
             /\ tags_of_blocks valuation' tenv');
  (* [T.Typing_env.add_equation] changes nothing of what may occur in
     terms. *)
  (* ASSUMED. Read and the model: as for [meet_terms]. A CASE IS KNOWN under
     the variable-after-unit-change coverage stated in the account of these
     claims (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER,
     the entry AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES). The
     current guards do not exclude that membership loss. The source witness
     and two test runs outside this tree are recorded separately; the
     runs do not establish the formal reading or all model-fit guards. *)
  (* CR mshinwell: this field and [meet_terms] are false of the compiler
     for a reading that covers the witness in README.md, section "Claims
     that do not hold of the compiler": after the current unit changes, an
     equation or a meet moves a variable of another unit to the mode of
     types, so that it is no longer a member at the normal mode. *)
  equation_terms :
    equation_answers R name_of
      (fun tenv _ _ tenv' =>
         forall s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv' s
           = Typing_env.mem_simple (Some Name_mode.normal) tenv s);
  (* [T.Typing_env.add_equation] forgets no name. *)
  (* ASSUMED. Read and the model: as for [meet_names] (the equation is
     added by a meet: types/env/meet_env.ml 279 to 305). The test
     observations recorded for [equation_terms] concern normal-mode
     membership; they do not establish this whole claim. *)
  equation_names :
    equation_answers R name_of
      (fun tenv _ _ tenv' =>
         forall n : name,
           Typing_env.mem None tenv n = true ->
           Typing_env.mem None tenv' n = true);
  (* NO FIELD SAYS WHAT ELSE AN EQUATION KEEPS: [equation_keeps] is a
     premise of the theorem that needs it. *)
  (* [T.unknown_with_subkind] at the 64-bit width, of a kind with a
     subkind that reads: the type returned reads. *)
  (* ASSUMED. Tested where the subkind says nothing: the type is
     compared with the model's [unknown_with_subkind]
     (types_difftest.ml 718 to 720 and 1059). Where it says something
     the model has no such type. TESTED FOR THIS CLAIM, outside the
     tree, with a reading that reads none for the subkinds that the
     model has not (above): the types of 62 kinds with a subkind, each
     at 4 allocation modes, convert. *)
  subkind_type_reads :
    subkind_type_answers subkind_of
      (fun _ _ ty => exists t : flambda_type, type_reads R ty t);
  (* THE UNKNOWN TYPE OF A SUBKIND IS TRUE OF THE VALUES OF THE
     SUBKIND: what it reads as is of the kind, is no alias, names
     nothing, is well formed, and every value of the kind that is of
     the subkind in the model's sense ([value_at],
     rocq/semantics/FlambdaSubkindSpec.v) has it. *)
  (* ASSUMED. Read: types/grammar/more_type_creators.ml 490 to 632
     (the type is made of unknown types, of the constants of a variant
     and of the unknown types of the fields of its blocks; no name);
     the model's file says that it is to be reviewed against that
     function. Tested where the subkind says nothing (as above; the
     model: rocq/types/grammar/FlambdaTypeCreatorsSpec.v,
     [unknown_with_subkind_satisfied_statement]). TESTED FOR THIS
     CLAIM, outside the tree, with the same reading: the 248 types
     have the first four conditions, and in 2444 pairs of a type and
     a value of its subkind the value has the type. *)
  subkind_type_ok :
    subkind_type_answers subkind_of
      (fun k sk ty =>
         forall t : flambda_type,
           type_reads R ty t ->
           kind t = k
           /\ get_alias_opt t = None
           /\ names_nothing t
           /\ type_well_formed t = true
           /\ forall (statics : static_env) (valuation : env) (v : value),
                kind_of_value v = k ->
                value_at statics sk v = true ->
                type_satisfied statics valuation v t)
}.
