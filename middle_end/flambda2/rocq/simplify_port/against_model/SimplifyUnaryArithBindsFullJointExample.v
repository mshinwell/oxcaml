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

(* CR mshinwell: the toy functions [junknown_then_add] (lines 235 to 237 at
   9e0849ea41) and [jcreate_unknown] (lines 245 to 247) are computational
   toy adaptations of [create_unknown] of Simplify_primitive_result.v,
   lines 91 to 95 (simplify_primitive_result.ml, lines 51 to 54); the toy's
   arguments, types and answers are its own. That text is
   Simplify_primitive_result.v of the Rocq text, which follows
   middle_end/flambda2/simplify/simplify_primitive_result.ml (Git blob
   edd742341d1004f05363a3640110d5f684f8faea), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)

(* THE JOINT EXAMPLE OF THE FULL BINDING OF THE Need_meet UNIT: A CLOSED
   EXAMPLE ON A TOY MACHINE, NOT A RESULT ABOUT THE COMPILER. The
   statement over a machine ([unary_arith_binds_machine_statement],
   SimplifyUnaryArithBindsFullStatesSpec.v) takes ONE PREMISE, the
   conjunction [gneed_meet_binds_premise]
   (SimplifyUnaryArithBindsFullMachineSpec.v). HERE THAT CONJUNCTION
   HOLDS, at an eligible state of one toy, and FAILS at another
   eligible state of the same toy.

   THE EXAMPLE OVER A MACHINE IS ONE FOR THE STATEMENT OF THE FUNCTION
   AND ITS SEVEN INSTANCES: each instance's statement over a machine is
   the one premise [gneed_meet_binds_premise] at the module's prover,
   kind and text, so a toy of that premise is a toy of each; the seven
   differ only in what the toy does not run (the text of the module).
   THE TOY FIXES ITS MODEL KIND TO THE NAKED IMMEDIATES AND IS NOT SEVEN
   RUNS OF THE SEVEN MODULES: it shows the common package over a
   machine, not seven fixed-kind premise instances.

   THE TOY is the toy of the theorem of the binding (the first writer's
   binding-codes-5, SimplifyBindingJointExample.v) IN A FORK
   (SimplifyBindingToyVarMaker.v: the same toy with ONE CALL MORE in
   its list, THE MAKER OF A VARIABLE, which stands for
   [Variable_.create]; the head of the fork says what changes), with
   BindingToyModel.v by bytes: its machine, its opaque types and codes,
   its calls, its states (the set
   reached by those calls from two starts, the tables [x0] and [x1]),
   its readings and its view of the names. ITS MAKER IS THE NAME OF A
   VARIABLE ([jname_var]), WHICH ADDS AN ENTRY TO THE TABLE. To it this
   file adds THE UNIT'S CALLS. The added primitive calls are
   state-preserving; unknown_then_add and create_unknown compose the
   binding's state-changing calls. The added calls are not entries of
   the list. (The primitive calls: [jto_kind], [junknown],
   [jtyping_env], [jprover]; the composites go through
   [jda_add_variable], whose maker writes the table: the run of (a)
   goes from [js0] to [js1]. Not being in the list, the added calls do
   not change the set of states.) The calls:
   - the kind of the module: the unit (a kind of the module is
     [tt]); its model's kind is the naked immediates ([kni]);
     [jto_kind] answers that kind;
   - [junknown]: the type of the model's unknown type of a kind;
   - [junknown_then_add]: [junknown] and then the toy's adding of a
     variable to an accumulator ([jda_add_variable]), the composite of
     the claim;
   - [jcreate_unknown]: the composite, then the pair of the accumulator
     answered and the term, with the flag false; a result is such a
     pair with a flag ([jresult_is], [jflag_is]);
   - the term: the unit; it reads, at every state, as the defining
     expression of BindingToyModel.v ([toy_d]);
   - [jtyping_env]: the typing environment of the environment of an
     accumulator; [jprover]: answers [true] on everything; [Need_meet]
     is [true].

   WHAT IS PROVED.
   (c) THE WHOLE PREMISE ([jn_whole_premise]), at the first start
       [js0] (it has [ok] and holds the inputs): the first
       accumulator, the term, the unknown type of the naked
       immediates as the type of the argument, the variable 0 at the
       normal mode, the kind [tt]; the environment [create], the
       variable [x0], [toy_d]. Of its parts: the laws, the claims of
       text and the three groups of the binding are the theorems of
       the toy of the binding; THE FOUR CLAIMS OF THE UNIT
       ([jn_claims]); THE PROVER KEEPS ([jn_prover_keeps]); the nine
       of the model at the unknown type of [kni] (BindingToyModel.v);
       the two readings asked at the later states (each of no state in
       the toy); the bound variable ([j_bound_reads]); THE NEST
       ([jn_answered]).
   (d) THE WHOLE PREMISE FAILS AT AN ELIGIBLE STATE
       ([jn_premise_fails_other]): at the second start [jt0], a state
       with [ok] that holds the same inputs, the same conjunction with
       the same values is FALSE: there the variable 0 reads as [x1],
       and the premise asks that it reads as [x0] from the states
       after the state of the call, of which [jt0] is one. Every other
       part that is of no state holds there too; it is the reading of
       the bound variable, anchored at the state of the call, that
       fails.
   (a) THE NEW IDENTIFIER OF A TABLE ([jn_run]). The call of
       [jcreate_unknown] from [js0] runs through the toy's maker: the
       name 1 is not held at [js0] and is held at [js1], the state
       after, where it reads through the view of the names as the name
       of [x0], and as nothing at [js0]. WHAT THE TABLE IS, AND ITS
       LIMIT: in the compiler [Name.var] is the identity on the
       identifiers of the variables ([let var v = v],
       identifiers/int_ids.ml 645), and a variable is an entry of the
       table of the variables ([Table.add] of
       [grand_table_of_variables], identifiers/int_ids.ml 474 and 506).
       So the identifier that the toy's name stands for is an
       identifier of that table; BUT THE COMPILER MAKES NO NEW ENTRY
       THERE: the toy's maker writes its table where the compiler's
       [Name.var] writes nothing. No call on the unit's branch of
       [Need_meet] that I read makes a new entry of a table of the
       compiler ([T.unknown], [DA.add_variable], [SPR.create]). THE
       GROWTH OF THE TABLE BY THIS MAKER IS THE TOY'S ALONE. (ADDENDUM
       7 of the rule: the maker of (a) STANDS FOR [Name.var]; a
       maker that stands for a call that makes an entry in the
       compiler, run before the unit's start, is shown in (e).)
   (e) A MAKER THAT STANDS FOR A CALL THAT MAKES AN ENTRY IN THE
       COMPILER, RUN BEFORE THE UNIT'S START ([jn_after_variable_maker]).
       The toy's maker of a variable stands for [Variable_.create]
       (the kit's list, SimplifyDeclCallsSpec.v of base 5, line 20454),
       which in the compiler ends in [Table.add] of
       [grand_table_of_variables] (identifiers/int_ids.ml 508 to 511
       and 493 to 506): IT MAKES AN ENTRY. Run from the first start
       [js0], an eligible state, it answers the variable 1. THE READING
       [jvars] THAT THE PREMISES USE IS TOTAL: before the call it gives
       the fallback [x0] for the variable 1, not "no reading"; so it is
       not said that the new variable does not read before. What is
       said: THE TABLE HAS NO ENTRY AT THAT INDEX BEFORE AND HAS THE
       ENTRY AFTER; the identifier answered is held after ([jsv]) and
       not before ([js0]); it gets the image [x2], which neither start
       has; the table has grown by that entry and keeps the one before.
       AT [jsv], THE WHOLE PREMISE HOLDS, with the bound variable of
       the variable 1 at the normal mode and [x_m] = [x2]: the start of
       the unit is after the call that made its variable.
       THE FORM OF THE LEMMA OF THE MAKER ([jvar_create_run]): IT IS
       SAID IN CONTENT, OF THE VIEW THAT THE PREMISES READ (the
       reading of a variable, [jvars]): from every state with [ok], the
       variable answered is NOT HELD BEFORE the call, it is held after,
       its entry is there after and it reads as a variable of the model
       ([jvars]); EVERY EARLIER ENTRY OF THE TABLE IS KEPT. It is not in
       the kit's form of a creator ([gcreates_fresh]), which names ONE
       description for every state: the description of the variable
       that this maker answers is its number, another at each state;
       the kit has no form for such a maker yet (its owner, through the
       lead, 20:18 UTC), so the content is said instead. ([jvars] is
       total: the lemma says that the table has no entry at the index
       before, not that the variable does not read before.)
       WHAT (e) DOES NOT SHOW. The native form (b) is at the post-state
       of the NAME maker ([js1], in the run of (a)); the binding run of
       the variable made by [jvar_create] would return later, and no
       carrier of the new variable is shown at the variable maker's own
       post-state [jsv]. And (e) is not the stronger case "[Name.var]
       writes nothing while another call grows the table": the toy's
       name maker [jname_var] still writes at the toy.
   THE THIRD LINE (ADDENDUM 8 of the rule): "the stand-in for a call
   that makes no entry in the compiler makes no entry in the toy, while
   a table grows by another call": NOT SHOWN. Of the toy's calls that
   stand for calls that make no entry in the compiler, ONE WRITES A
   TABLE: [jname_var], the stand-in for [Name.var] (identity in the
   compiler, int_ids.ml 645), which adds the entry of a name. The others
   of the list write nothing of their own (the two adding of a variable,
   [jde_add_variable] and [jda_add_variable], write only through
   [jname_var]); the toy has no stand-in for [Simple.const] or for
   [Bound_parameter.name].
   THE TWO LINES OF ADDENDUM 7, apart: (a) WITH THE TOY'S MAKER (the
   name of a variable, standing for [Name.var], which makes no entry in
   the compiler; the growth by it is the toy's alone): (c), (a), (b);
   (a) WITH A MAKER THAT STANDS FOR A CALL THAT MAKES AN ENTRY IN THE
   COMPILER, run before the unit's start: (e).
   (b) NATIVE FORM ([jn_run]). THE READINGS OF THE TEXTS, which the
       premise takes (the two laws that a text held is held and the
       four claims of text), answer at [js1] native values that CARRY
       THE NEW NAME: the text of the accumulator of the result is its
       environment, whose text is the typing environment that has THE
       EQUATION OF THE NAME 1 WITH THE TYPE OF THE VARIABLE, the
       unknown type of [kni] (which reads as the model's [unknown
       kni]). That accumulator is held at [js1] and not at [js0]. The
       toy has no reading of the type of a variable in an accumulator
       ([r_type_of_variable] answers nothing), and the premise takes
       none: the type of the variable is read in the native form of
       the text.

   WHAT IT DOES NOT SHOW. The theorem is of the Rocq text of
   Simplify, which the toy does not run; this file shows that the
   premise can hold, not that it is what the proof needs (the proof,
   SimplifyUnaryArithBindsFullStatesProofs.v, shows that). The added
   primitive calls are state-preserving; unknown_then_add and
   create_unknown compose the binding's state-changing calls. The added
   calls are not entries of the list. The prover answers [true]
   whatever the environment, and the term is the unit. No call raises.
   Nothing of the compiler.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List Arith Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec SimplifyUnaryMachineSpec
  SimplifyUnaryArithBindsMachineSpec SimplifyUnaryArithBindsFullMachineSpec
  BindingToyModel BindingToyModelX2 SimplifyBindingToyVarMaker.
Import ListNotations.

(* The code of a type of the toy, from its text, as in the toy of the
   binding. *)
#[local] Hint Extern 0 (Coded jo jEl Empty_set jEl1 ?A) =>
  let c := code_struct jo Empty_set toy_leaf A in
  exact (@Build_Coded jo jEl Empty_set jEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 1. The unit's calls                                                      *)
(* ======================================================================== *)

Definition jkind_of_siof (_ : unit) : flambda_kind := kni.

Definition jto_kind (_ : unit) : m_comp jb jkind := jret (JKind kni).

Definition junknown (k : jkind) : m_comp jb jty :=
  jret (JTy (unknown (kd_of k))).

Definition junknown_then_add (d : jdacc) (x : jvar * bool) (k : jkind)
    : m_comp jb jdacc :=
  jbind (junknown k) (fun ty => jda_add_variable d x ty).

Definition jresult_is (r : jdacc * unit * bool) (term : unit) (d : jdacc)
    : Prop :=
  fst r = (d, term).

Definition jflag_is (r : jdacc * unit * bool) (b : bool) : Prop := snd r = b.

Definition jcreate_unknown (d : jdacc) (x : jvar * bool) (k : jkind)
    (term : unit) : m_comp jb (jdacc * unit * bool) :=
  jbind (junknown_then_add d x k) (fun d' => jret (d', term, false)).

Definition jterm_reads (_ : jstate) (_ : unit) (dm : named) : Prop :=
  dm = toy_d.

Definition jtyping_env (d : jdacc) : m_comp jb jte :=
  jret (denv_te (dacc_denv d)).

Definition jprover (_ : jte) (_ : jty) : m_comp jb bool := jret true.

(* ======================================================================== *)
(* 2. The four claims, the prover, the nest                                 *)
(* ======================================================================== *)

Definition jn_claims_statement : Prop :=
  gneed_meet_binds_claims jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty
    c_unit c_bvar c_kd c_unit c_unit (jdacc * unit * bool) jreadings kd_of
    jkind_of_siof jresult_is jflag_is jto_kind junknown junknown_then_add
    jcreate_unknown.

Theorem jn_claims : jn_claims_statement.
Proof.
  constructor.
  - intros k n s _ _. reflexivity.
  - intros k n s _ _. reflexivity.
  - intros d x k term Q HQ n s Hok Hh.
    specialize (HQ n s Hok Hh).
    unfold gwp in *. cbn [m_run jb] in *.
    unfold jcreate_unknown, jbind at 1.
    destruct (junknown_then_add d x k n s) as [d' s' | e s' | ];
      [ | exact I | exact I ].
    exists d'. split; [reflexivity | exact HQ].
  - intros d x k term n s _ _. unfold gwp. cbn [m_run jb].
    unfold jcreate_unknown, jbind at 1.
    destruct (junknown_then_add d x k n s) as [d' s' | e s' | ];
      reflexivity || exact I.
Qed.

Definition jn_prover_keeps_statement : Prop :=
  gprover_keeps jo jEl Empty_set jEl1 jb jstates c_te c_ty c_bool jprover.

Theorem jn_prover_keeps : jn_prover_keeps_statement.
Proof.
  intros te ty n s Hok Hh. unfold gwp. cbn.
  split; [exact Hok | ].
  split; [exact I | ].
  split; [intros c v H; exact H | ].
  destruct jb_stays_laws as [Hr _]. exact (Hr s).
Qed.

Definition jn_answered_statement : Prop :=
  gneed_meet_answered jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty
    jtyping_env jprover true jdacc0 jty0 js0.

Theorem jn_answered : jn_answered_statement.
Proof.
  intros n s _ _ _. cbn.
  intros n2 s2 _ _ _. reflexivity.
Qed.

(* ======================================================================== *)
(* 3. The whole premise, at the first start                                 *)
(* ======================================================================== *)

Definition jn_premise_at (x : jvar * bool) (x_m : variable) (s : jstate)
    : Prop :=
  gneed_meet_binds_premise jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty
    c_unit c_bvar c_kd c_name c_var c_bvar c_denv c_dat c_det c_unit c_unit
    c_bool variable bool (jdacc * unit * bool) jreadings jnames jnmr jvars
    kd_of true jda_text jde_text jtext_denv jde_te jda_denv jde_typing_env
    jda_add_variable jda_add_variable_text jde_add_variable
    jde_add_variable_text jname_var jkind_of jbv_var jbv_mode jcreate_var
    jadd_definition jadd_equation kd_of jkind_of_siof jresult_is jflag_is
    jterm_reads jto_kind junknown junknown_then_add jcreate_unknown
    jtyping_env jprover true toy_good toy_good' jdacc0 tt jty0 x tt
    Typing_env.create x_m toy_d s.

Definition jn_premise (s : jstate) : Prop := jn_premise_at jx0 x0 s.

(* The inputs are held at both starts. *)
Lemma jn_inputs_held (s : jstate) :
  jstart s -> gheld jstates s (jdacc0, tt, jty0, jx0, tt).
Proof.
  intros Hs.
  assert (Hd : gheld jstates s jdacc0)
    by (intros _; apply creached_seed; exact (conj Hs eq_refl)).
  assert (Ht : gheld jstates s jty0)
    by (intros _; apply creached_seed; exact (conj Hs eq_refl)).
  assert (Hv : gheld jstates s (Jv 0))
    by (intros _; apply creached_seed; exact (conj Hs eq_refl)).
  exact (conj (conj (conj (conj Hd I) Ht) (conj Hv I)) I).
Qed.

Definition jn_whole_premise_statement : Prop := jn_premise js0.

Theorem jn_whole_premise : jn_whole_premise_statement.
Proof.
  unfold jn_whole_premise_statement, jn_premise, jn_premise_at,
    gneed_meet_binds_premise.
  split; [exact jb_type_env_follow | ].
  split; [exact (proj1 jb_text_held) | ].
  split; [exact (proj2 jb_text_held) | ].
  split; [exact jb_value_text_claims | ].
  split; [exact jb_binding_text_claims | ].
  split; [exact jb_name_kind_claims | ].
  split; [exact jb_definition_joined | ].
  split; [exact jb_equation_claims | ].
  split; [exact jn_claims | ].
  split; [exact jn_prover_keeps | ].
  split; [exact toy_model_premises | ].
  split; [exact j_ok_start | ].
  split; [exact (jn_inputs_held js0 (or_introl eq_refl)) | ].
  split.
  { intros s' _ _ _. split; [reflexivity | ].
    split; [exact create_invariant | exact create_tag_free]. }
  split; [intros s' _ _ _; reflexivity | ].
  split; [exact j_bound_reads | exact jn_answered].
Qed.

(* ======================================================================== *)
(* 4. The whole premise fails at another eligible state                     *)
(* ======================================================================== *)

Definition jn_premise_fails_other_statement : Prop :=
  gok jstates jt0 /\ gheld jstates jt0 (jdacc0, tt, jty0, jx0, tt)
  /\ ~ jn_premise jt0.

Theorem jn_premise_fails_other : jn_premise_fails_other_statement.
Proof.
  pose proof (jn_inputs_held jt0 (or_intror eq_refl)) as Hh.
  split; [exact j_ok_other | ]. split; [exact Hh | ].
  unfold jn_premise, jn_premise_at, gneed_meet_binds_premise.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hx
          & _).
  destruct Hx as [Hv _].
  destruct jb_stays_laws as [Hr _].
  specialize (Hv 0 jt0 j_ok_other (Hr jt0) (proj2 (proj1 Hh))).
  cbn in Hv. discriminate Hv.
Qed.

(* ======================================================================== *)
(* 5. The run of the unit's binder: the new name, and the native form       *)
(* ======================================================================== *)

Definition jn_run_statement : Prop :=
  (* the kind, the type, and the binder, from the first start *)
  m_run jb _ (jto_kind tt) 0 js0 = GReturned (JKind kni) js0
  /\ m_run jb _ (junknown (JKind kni)) 0 js0 = GReturned jty0 js0
  /\ m_run jb _ (jcreate_unknown jdacc0 jx0 (JKind kni) tt) 0 js0
     = GReturned (jdacc1, tt, false) js1
  /\ jresult_is (jdacc1, tt, false) tt jdacc1
  /\ gok jstates js1 /\ gstays jstates js0 js1
  (* (a) THE NEW NAME: held after, NOT HELD BEFORE; it reads after as
     the name of [x0], and as nothing before *)
  /\ gheld jstates js1 (Jn 1) /\ ~ gheld jstates js0 (Jn 1)
  /\ greads_at jnames jnmr js1 (Jn 1) (Name_var x0)
  /\ (forall n : name, ~ greads_at jnames jnmr js0 (Jn 1) n)
  (* (b) THE NATIVE FORM: the texts of the accumulator of the result
     carry the equation of the new name with the type of the variable *)
  /\ jda_text js1 jdacc1 = (jdenv1, tt)
  /\ jde_text js1 jdenv1 = (jte1, tt)
  /\ te_eqs jte1 = [(Jn 1, jty0)]
  /\ r_type (jreadings js1) jty0 = Some (unknown kni)
  /\ gheld jstates js1 jdacc1 /\ ~ gheld jstates js0 jdacc1
  /\ gheld jstates js1 (jda_text js1 jdacc1)
  /\ ~ gheld jstates js0 (jda_text js1 jdacc1)
  (* the typing environment of the text of that accumulator reads at
     [js1] as the model's definition of [x0] *)
  /\ r_env (jreadings js1)
       (gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv c_dat
          jda_text jtext_denv jde_te js1 jdacc1)
       je1.

Theorem jn_run : jn_run_statement.
Proof.
  unfold jn_run_statement.
  destruct jb_binding_run
    as (_ & _ & _ & _ & _ & _ & _ & _ & Hok1 & Hst1 & Hn1 & Hnn0 & Hr1
        & Hr0 & _ & _ & Henv1 & _).
  destruct jb_reading_of_the_new
    as (_ & _ & Hd1 & _ & Ht1 & Ht2 & Heqs & Htx1 & _ & Hnd0 & _ & _ & Hntx0
        & _).
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact Hok1 | ]. split; [exact Hst1 | ].
  split; [exact Hn1 | ]. split; [exact Hnn0 | ].
  split; [exact Hr1 | ]. split; [exact Hr0 | ].
  split; [exact Ht1 | ]. split; [exact Ht2 | ]. split; [exact Heqs | ].
  split; [reflexivity | ].
  split; [exact Hd1 | ]. split; [exact Hnd0 | ].
  split; [exact Htx1 | ]. split; [exact Hntx0 | ].
  exact Henv1.
Qed.

(* ======================================================================== *)
(* 6. The maker of a variable, run before the unit's start                 *)
(* ======================================================================== *)

(* The state after the maker of a variable, run from the first start: the
   table has the entry of the new variable [x2]. The bound variable of the
   variable 1 at the normal mode. *)
Definition jsv : jstate := [EVar x0; EVar x2].
Definition jxv : jvar * bool := (Jv 1, true).

Definition jn_after_variable_maker_statement : Prop :=
  (* the maker, from an eligible state *)
  gok jstates js0
  /\ m_run jb _ (jvar_create tt) 0 js0 = GReturned (Jv 1) jsv
  /\ gok jstates jsv /\ gstays jstates js0 jsv
  (* the new variable: held after, NOT HELD BEFORE; it reads after as the
     new variable of the model; the table has grown by its entry *)
  /\ gheld jstates jsv (Jv 1) /\ ~ gheld jstates js0 (Jv 1)
  /\ nth_error js0 1 = None /\ nth_error jsv 1 = Some (EVar x2)
  /\ jvars jsv (Jv 1) = x2 /\ x2 <> x0 /\ x2 <> x1
  /\ jsv = js0 ++ [EVar x2]
  (* THE WHOLE PREMISE AT THE STATE AFTER, with [x_m] the new variable *)
  /\ jn_premise_at jxv x2 jsv.

Theorem jn_after_variable_maker : jn_after_variable_maker_statement.
Proof.
  pose proof
    (creached_call_keeps _ _ _ _ jb jcalls jstart jseed
       (jmk c_unit c_var jvar_create) tt ltac:(in_jcalls) 0 js0 j_ok_start
       I)
    as H.
  unfold gwp in H. cbn in H.
  destruct H as (Hokv & Hv1 & Hg & Hst).
  assert (Hd0 : gheld jstates js0 jdacc0)
    by (intros _; apply creached_seed;
        exact (conj (or_introl eq_refl) eq_refl)).
  assert (Ht0 : gheld jstates js0 jty0)
    by (intros _; apply creached_seed;
        exact (conj (or_introl eq_refl) eq_refl)).
  assert (Hdv : gheld jstates jsv jdacc0) by exact (Hg c_dacc jdacc0 Hd0).
  assert (Htv : gheld jstates jsv jty0) by exact (Hg c_ty jty0 Ht0).
  split; [exact j_ok_start | ].
  split; [reflexivity | ].
  split; [exact Hokv | ]. split; [exact Hst | ].
  split; [exact Hv1 | ].
  split.
  { intro Hn. pose proof (j_held_var js0 (Jv 1) j_ok_start Hn) as L.
    cbn in L. lia. }
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ].
  split; [discriminate | ]. split; [discriminate | ].
  split; [reflexivity | ].
  unfold jn_premise_at, gneed_meet_binds_premise.
  split; [exact jb_type_env_follow | ].
  split; [exact (proj1 jb_text_held) | ].
  split; [exact (proj2 jb_text_held) | ].
  split; [exact jb_value_text_claims | ].
  split; [exact jb_binding_text_claims | ].
  split; [exact jb_name_kind_claims | ].
  split; [exact jb_definition_joined | ].
  split; [exact jb_equation_claims | ].
  split; [exact jn_claims | ].
  split; [exact jn_prover_keeps | ].
  split; [exact toy_model_premises_x2 | ].
  split; [exact Hokv | ].
  split.
  { exact (conj (conj (conj (conj Hdv I) Htv) (conj Hv1 I)) I). }
  split.
  { intros s' _ _ _. split; [reflexivity | ].
    split; [exact create_invariant | exact create_tag_free]. }
  split; [intros s' _ _ _; reflexivity | ].
  split.
  { split; intros n s _ Hs _; cbn; [ | reflexivity].
    destruct (j_stays_app jsv s Hs) as [r ->]. reflexivity. }
  intros n s _ _ _. cbn.
  intros n2 s2 _ _ _. reflexivity.
Qed.

(* THE MAKER OF A VARIABLE, FROM EVERY STATE WITH [ok], in content: it
   answers the index of a new entry, at the end; the variable answered is
   not held before and is held after, where it reads as the variable of
   the model of that entry; every entry before is kept. *)
Definition jvar_create_run_statement : Prop :=
  forall (s : jstate) (n : nat),
    gok jstates s ->
    let x_new := Pos.of_nat (length s + 3) in
    let s' := s ++ [EVar x_new] in
    m_run jb _ (jvar_create tt) n s = GReturned (Jv (length s)) s'
    /\ gok jstates s' /\ gstays jstates s s'
    /\ ~ gheld jstates s (Jv (length s)) /\ gheld jstates s' (Jv (length s))
    /\ nth_error s (length s) = None
    /\ nth_error s' (length s) = Some (EVar x_new)
    /\ jvars s' (Jv (length s)) = x_new
    /\ (forall (i : nat) (e : jtcell),
          nth_error s i = Some e -> nth_error s' i = Some e).

Theorem jvar_create_run : jvar_create_run_statement.
Proof.
  intros s n Hok. cbv zeta.
  pose proof
    (creached_call_keeps _ _ _ _ jb jcalls jstart jseed
       (jmk c_unit c_var jvar_create) tt ltac:(in_jcalls) n s Hok I)
    as H.
  unfold gwp in H. cbn in H.
  destruct H as (Hok' & Hv & _ & Hst).
  split; [reflexivity | ].
  split; [exact Hok' | ]. split; [exact Hst | ].
  split.
  { intro Hn. pose proof (j_held_var s (Jv (length s)) Hok Hn) as L.
    cbn in L. lia. }
  split; [exact Hv | ].
  split; [apply nth_error_None; lia | ].
  split; [apply nth_error_added | ].
  split.
  { unfold jvars. cbn [vidx]. rewrite nth_error_added. reflexivity. }
  intros i e He. exact (nth_app_keep s _ i e He).
Qed.
