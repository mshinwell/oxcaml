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

(* THE JOINT EXAMPLE OF THE UNIT OF SimplifyUnaryArithInvalidStatesSpec.v.
   A CLOSED EXAMPLE ON A TOY MACHINE, NOT A RESULT ABOUT THE COMPILER:
   it shows that the premises of each of the unit's theorems, said over
   a machine, can hold together, on ONE machine, ONE record of states
   and ONE record of readings: those of
   SimplifyUnaryArithBindsJointExample.v ([jm], [jSt], [jRs], the
   table, the typing environment that marks a new identifier), which
   this file imports and does not change (that file proves the laws of
   the states [gstate_laws] of SimplifyStateLawsMachineSpec.v
   ([joint_state_laws]), among them [g_variable_type_held], asked at a
   state with [ok], and [g_numbers_fixed], of values held; its
   statements are those of SimplifyUnaryArithBindsStatesSpec.v). Print
   Assumptions of the theorems at the end.

   WHAT IS SAID OVER A MACHINE, EXACTLY THE DEFINITIONS WHOSE
   INSTANCES AT THE MACHINE OF THE TEXT ARE PROVED EQUIVALENT TO THE
   UNIT'S PREMISES: the two readings that follow the states
   [gtype_env_follow] ([type_env_follow_iff], SimplifyStateLawsMachineProofs.v;
   [joint_type_env_follow]); the claim of [SPR.create_invalid]
   [ginvalid_maker] ([port_invalid_maker_iff]; [joint_invalid_maker]);
   the claim of the prover's answer Invalid [gtagged_invalid_prover]
   ([port_tagged_invalid_prover_iff]; [joint_tagged_invalid_prover]);
   the nest of the
   function at [Invalid] ([gneed_meet_answered];
   [port_invalid_answered_iff]); the start of the tagged instance
   [gtagged_invalid_start] ([port_tagged_invalid_start_iff]); the
   prover keeps the states [gprover_keeps] ([port_prover_keeps_iff]:
   equivalent to the unit's premise [prover_keeps]). The toy has also
   the larger groups of which the two claims are fields:
   [gmakers_claims] ([joint_makers], all fourteen fields) and
   [gprovers_claims] ([joint_provers]), of SimplifyMakersMachineSpec.v.

   WHAT THE TOY ADDS. Its calls of the makers, each of which makes what
   its field says: the term of a simple or of a primitive is the simple or
   the primitive; the comparison of two primitives answers 0 where they
   are equal; the term of a number and the simple of a constant ADD the
   model's tagged immediate to the table under a NEW identifier; a result
   is the pair of the term and the accumulator, THE INVALID RESULT IS
   [None]; the adding of a variable gives the variable the type given, or
   the model's type of the one constant that it shows, and DOES NOT RETURN
   where the type has a reading for which [must_be_singleton] has no
   answer; the others return. ITS PROVER OF THE BRANCH ([jprover_inv]) answers
   [Invalid] EXACTLY WHERE THE TABLE MARKS ITS ENVIRONMENT AND THE MODEL'S
   PROVER OF THE TAGGED IMMEDIATES ANSWERS INVALID OF THE READING OF THE
   TYPE AT THE STATE, and [Need_meet] elsewhere: what it answers depends
   on what the call before wrote, and its answer [Invalid] is what
   [g_prover_invalid] asks. It never answers a set of numbers. The
   readings of the comparison of primitives hold of everything ([jPs]).

   THREE POINTS, (a), (b) AND (c). THE CHECK
   OF NAMES, ON THE READINGS THAT THE STATEMENTS TAKE (not on the groups
   that the toy also proves): the statement of the function takes no
   reading at all (its claim is that the result is Invalid); the
   statement of the tagged instance takes [r_type] and [r_env] (in
   [gtagged_invalid_prover], in its start and in [gtype_env_follow]),
   whose answers are of the model (a type of the model; a proposition
   about an environment of the model). NO READING WITH A NATIVE ANSWER
   IS TAKEN. So (b) IS IN THE MODEL-IMAGE FORM,
   through [r_type], for the tagged statement; the native fact of
   [r_type_of_variable] below is an extra fact of the toy, of a
   reading that the unit does not take, and is not this unit's (b).
   ONE HISTORY FOR (a) AND (b) ([joint_new_identifiers_inv]): from
   the empty table, THE CALL OF THE NEST, the typing environment, to
   [t1] = [(0, the mark)]; then, from [t1], THE CALL OF THE MAKER of
   the term of the number 1 ([jterm_unboxed]), to [t2] = [(0, the
   mark); (1, the tagged 1)]. (a) and (b) are of THAT CALL OF THE
   MAKER, from [t1], and of [t2], THE STATE AFTER IT.
   (a) A CALL ANSWERS AN IDENTIFIER OF A TABLE OF THE COMPILER THAT HAD
       NO READING BEFORE AND HAS ONE AFTER: the maker answers the NEW
       identifier 1, which has no reading at [t1] and has the model's
       tagged 1 as its reading at [t2]; its alias is not held at [t1] and
       is held at [t2]. THE TABLE: the compiler's [term_unboxed] of
       the tagged immediates is the term of [Simple.const] of
       [Reg_width_const.tagged_immediate] (simplify/number_adjuncts.ml
       288 to 289), and that constant is an entry of the table of
       constants ([Table.add] of [grand_table_of_constants],
       identifiers/int_ids.ml 374 and 378). The identifier 0 that the
       call of the nest makes is the mark of an environment, NOT AN
       ENTRY OF A TABLE OF THE COMPILER; it is not counted for (a).
   (b) MODEL-IMAGE FORM, through the reading [r_type] that the tagged
       statement takes, its three conditions each of a reading:
       (i) at [t2], the reading [r_type] of the alias of the new
           identifier 1 is the model's alias type of the tagged 1, the
           model image of that identifier's entry; the reading is not
           constant in the identifier (the alias of 0 has no reading as
           a type there);
       (ii) the alias of 1 has no reading as a type at [t1];
       (iii) every value held before reads after as it read: the
           reading of a type and of an environment follow [jstays]
           ([joint_type_env_follow]), and [t1] to [t2] is such a step
           ([jstays_snoc]).
       (Extra, not counted: at [t2] [r_type_of_variable] of the
       accumulator with the alias of 1 answers that alias.)
   (c) EVERY PREMISE OF EACH THEOREM, in the form over a machine named
       above, HOLDS THERE, TOGETHER ([joint_invalid_premises],
       [joint_tagged_premises]): at ONE
       instance of the arguments (the empty table, the empty
       accumulator, the type of the argument the model's bottom of the
       kind of values, [tenv0], which is [create]) a state with [ok]
       that holds the inputs and has the start condition: the nest at
       [Invalid], and of the tagged instance the reading of the type,
       the input well formed and the nest with the reading of the
       environment.
   MORE:
   - THE INNER LEVEL, OF THE PROVER, WRONGLY ANCHORED, IS FALSE, for the two
     nests ([joint_unscoped_false]): the level of the prover, of the identifier
     0, asked from the states after the empty table and not from the states
     after the end of the call of the typing environment: the table [(0, the
     naked 1)] has [ok], comes after the empty one, holds the identifier 0 and
     the type, DOES NOT COME AFTER the table at the end of that call ([(0, the
     mark)]), and there the prover [jprover] of
     SimplifyUnaryArithBindsJointExample.v answers [Invalid] (not [Need_meet])
     and the prover of the branch answers [Need_meet] (not [Invalid]). The
     outer level and the whole nests are not so shown.
   - THE CLAIMS THAT THE THEOREMS USE ARE NOT VACUOUS THERE
     ([joint_answers]): from the empty table, the invalid result is
     returned and is [None]; the typing environment answers 0, which
     has the reading [tenv0] after; the prover of the branch answers
     [Invalid] after it and [Need_meet] before it; no tagged integer
     is possible in the model for the bottom type (for this reading of
     the argument type, not of every argument that an environment allows).
   WHAT IT DOES NOT DO. The theorems are of the text of Simplify and
   are stated at the machine of the text: they are not used at the
   toy, which has no such text. The states are made by hand. The toy's
   prover stands for the prover of the tagged immediates; nothing here
   is about the compiler.

   This file follows no file of the compiler. *)

From Stdlib Require Import List ZArith Bool Arith.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyUnaryMachineSpec
  SimplifyUnaryArithBindsMachineSpec SimplifyMakersMachineSpec
  SimplifyUnaryArithInvalidMachineSpec SimplifyUnaryArithPremisesMachineSpec
  SimplifyUnaryArithBindsJointExample.
Import ListNotations.

Module PV := OxCamlFlambda2Types.FlambdaProvers.

(* ======================================================================== *)
(* 1. The calls of the makers                                              *)
(* ======================================================================== *)

(* The numbers of the toy are the natural numbers; a set is a list. *)
Definition jNm (s : jstate) : gnumber_readings nat (list nat) :=
  {| n_value := Z.of_nat; n_fits := fun _ => True;
     n_contents := fun l => l |}.

(* The readings of a primitive hold of everything. *)
Definition jPs (_ : jstate) (_ : nat) (_ : FM.named) : Prop := True.

(* The typing environment of an accumulator, at a state, for the
   fields of the adding of a variable: the identifier 0 (the one that
   the call of the typing environment makes from the empty table). *)
Definition jacc_te (_ : jstate) (_ : jEl c_dacc) : jEl c_id := 0.

(* A result: the term and the accumulator; the Invalid result, [None]. *)
Definition jres_i : Type := option (nat * jEl c_dacc).
Definition jresult_is_i (r : jres_i) (term : nat) (dacc : jEl c_dacc)
    : Prop :=
  r = Some (term, dacc).
Definition jresult_invalid (r : jres_i) : Prop := r = None.

Definition jret {A : Type} (a : A) : m_comp jm A := fun _ s => GReturned a s.

(* A NEW IDENTIFIER for the model's tagged immediate [z]. *)
Definition jadd_tagged (z : Z) : m_comp jm (jEl c_id) :=
  fun _ s =>
    GReturned (length s)
      (s ++ [(length s, EConst (FMI.Tagged_immediate z))]).

Definition jcreate_simple (v : jEl c_id) : m_comp jm (jEl c_nat) := jret v.
Definition jcreate_prim (p d : jEl c_nat) : m_comp jm (jEl c_nat) := jret p.
Definition jprim_compare (p1 p2 : jEl c_nat) : m_comp jm Z :=
  jret (if Nat.eqb p1 p2 then 0 else 1)%Z.
Definition jterm_unboxed (i : jEl c_nat) : m_comp jm (jEl c_nat) :=
  jadd_tagged (Z.of_nat i).
Definition jto_const (i : jEl c_nat) : m_comp jm (jEl c_Z) :=
  jret (Z.of_nat i).
Definition jconst (c : jEl c_Z) : m_comp jm (jEl c_id) := jadd_tagged c.
Definition jto_kind_si (_ : KM.standard_int) : m_comp jm (jEl c_kind) :=
  jret KM.Value.
Definition jconst_int_of_kind (_ : jEl c_bool) (_ : jEl c_kind) (z : Z)
    : m_comp jm (jEl c_id) :=
  jadd_tagged z.
Definition jspr_create (term : jEl c_nat) (_ : bool) (dacc : jEl c_dacc)
    : m_comp jm jres_i :=
  jret (Some (term, dacc)).
Definition jspr_create_invalid (_ : jEl c_dacc) : m_comp jm jres_i :=
  jret None.
(* The adding of a variable: the type given, or the model's type of the
   one constant that it shows; it does not return where the type has a
   reading for which [must_be_singleton] has no answer. *)
Definition jadd_variable_i (dacc : jEl c_dacc) (x : nat) (ty : jEl c_ty)
    : m_comp jm (jEl c_dacc) :=
  fun _ s =>
    match jtype s ty with
    | Some t =>
      match TG.must_be_singleton t with
      | Some (Some c) => GReturned ((x, TModel (TG.this_const c)) :: dacc) s
      | Some None => GReturned ((x, ty) :: dacc) s
      | None => GOut_of_fuel
      end
    | None => GReturned ((x, ty) :: dacc) s
    end.
Definition jthese (set : list nat) : m_comp jm (jEl c_ty) :=
  jret (TModel (TG.these_tagged_immediates (map Z.of_nat set))).
Definition jany_tagged : jEl c_ty := TModel TG.any_tagged_immediate.

(* THE PROVER OF THE BRANCH: [Invalid] exactly where the table marks
   its environment and the model's prover of the tagged immediates
   answers Invalid of the reading of the type at the state. *)
Definition jinv_answer (s : jstate) (te : jEl c_id) (ty : jEl c_ty) : jans :=
  match jlookup s te, jtype s ty with
  | Some EEnv, Some t =>
    match PV.Provers.meet_equals_tagged_immediates tenv0 t with
    | Some PV.Meet_shortcut.Invalid => JInvalid
    | _ => JNeed
    end
  | _, _ => JNeed
  end.
Definition jprover_inv (te : jEl c_id) (ty : jEl c_ty)
    : m_comp jm (jEl c_ans) :=
  fun _ s => GReturned (jinv_answer s te ty) s.

(* ======================================================================== *)
(* 2. The group of the makers                                              *)
(* ======================================================================== *)

Lemma jadd_tagged_reads (z : Z) (n : nat) (s : jstate) :
  jwf s ->
  match jadd_tagged z n s with
  | GReturned v s' =>
    jwf s' /\ jstays s s'
    /\ jsimple s' v = Some (FMI.Const (FMI.Tagged_immediate z))
  | _ => False
  end.
Proof.
  intro Hwf. cbn. split; [exact (jwf_snoc s _ Hwf) | split;
    [apply jstays_snoc | ]].
  unfold jsimple. rewrite (jsnoc_new s _ Hwf). reflexivity.
Qed.

Theorem joint_makers :
  gmakers_claims jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_ty c_id c_nat
    c_nat c_nat c_nat c_nat (c_list c_nat) c_Z c_kind c_bool jRs jNm jPs
    jacc_te
    (fun v : jEl c_id => v) (fun p _ : jEl c_nat => p) jresult_is_i
    jresult_invalid KM.Standard_tagged_immediate
    KM.Standard_tagged_immediate KM.Standard_tagged_immediate
    KM.Standard_tagged_immediate KM.Standard_tagged_immediate jany_tagged
    jcreate_simple jcreate_prim jprim_compare jterm_unboxed jto_const jconst
    jto_kind_si jconst_int_of_kind jspr_create jspr_create_invalid
    jadd_variable_i jthese.
Proof.
  constructor.
  - intros v n s _ _. reflexivity.
  - intros p d n s _ _. reflexivity.
  - intros p1 p2 n s _ _. cbn. intros _ d H. exact I.
  - intros i n s Hok _. change (jwf s) in Hok.
    pose proof (jadd_tagged_reads (Z.of_nat i) n s Hok) as H.
    unfold gwp; cbn [m_run jm]. unfold jterm_unboxed.
    destruct (jadd_tagged (Z.of_nat i) n s) as [v s' | | ]; try contradiction.
    destruct H as (_ & _ & H). exists v. split; [reflexivity | exact H].
  - intros i n s _ _. unfold gwp; cbn.
    intros n' s2 Hok2 _ _. change (jwf s2) in Hok2.
    pose proof (jadd_tagged_reads (Z.of_nat i) n' s2 Hok2) as H.
    unfold gwp; cbn [m_run jm]. unfold jconst.
    destruct (jadd_tagged (Z.of_nat i) n' s2) as [v s3 | | ];
      try contradiction.
    destruct H as (_ & _ & H). exact H.
  - intros mw n s _ _. unfold gwp; cbn.
    intros n' s2 Hok2 _ _. change (jwf s2) in Hok2.
    pose proof (jadd_tagged_reads 0%Z n' s2 Hok2) as H.
    unfold gwp; cbn [m_run jm]. unfold jconst_int_of_kind.
    destruct (jadd_tagged 0%Z n' s2) as [v s3 | | ]; try contradiction.
    destruct H as (_ & _ & H). exact H.
  - intros term b dacc n s _ _. reflexivity.
  - intros dacc n s _ _. reflexivity.
  - intros dacc x ty tenv ty_m n s _ _. unfold gwp; cbn [m_run jm].
    unfold jadd_variable_i.
    destruct (jtype s ty) as [t | ] eqn:E.
    + destruct (TG.must_be_singleton t) as [[c | ] | ] eqn:F; try exact I.
      * intros _ _ _ H _ G. change (jtype s ty = Some ty_m) in H.
        rewrite E in H. injection H as <-. rewrite F in G. discriminate.
      * intros _ _ _ H _ _. exists ty. split;
          [cbn; rewrite Nat.eqb_refl; reflexivity | exact H].
    + intros _ _ _ H. change (jtype s ty = Some ty_m) in H.
      rewrite E in H. discriminate.
  - intros dacc x ty tenv ty_m c n s _ _. unfold gwp; cbn [m_run jm].
    unfold jadd_variable_i.
    destruct (jtype s ty) as [t | ] eqn:E.
    + destruct (TG.must_be_singleton t) as [[c' | ] | ] eqn:F; try exact I.
      * intros _ _ _ H _ G. change (jtype s ty = Some ty_m) in H.
        rewrite E in H. injection H as <-. rewrite F in G.
        injection G as ->. exists (TModel (TG.this_const c)). split;
          [cbn; rewrite Nat.eqb_refl; reflexivity | reflexivity].
      * intros _ _ _ H _ G. change (jtype s ty = Some ty_m) in H.
        rewrite E in H. injection H as <-. rewrite F in G. discriminate.
    + intros _ _ _ H. change (jtype s ty = Some ty_m) in H.
      rewrite E in H. discriminate.
  - reflexivity.
  - reflexivity.
  - intros s _. reflexivity.
  - intros set n s _ _. reflexivity.
Qed.

(* ======================================================================== *)
(* 3. The group of the provers, the prover keeps                          *)
(* ======================================================================== *)

Theorem joint_provers :
  gprovers_claims jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty jRs jNm
    (fun _ : list nat => JKnown) JInvalid jprover_inv.
Proof.
  constructor.
  - intros te ty tenv ty_m n s _ _. unfold gwp; cbn [m_run jm].
    unfold jprover_inv. intros _ _ _ nums H.
    exfalso. unfold jinv_answer in H.
    destruct (jlookup s te) as [[ | ] | ]; try discriminate.
    destruct (jtype s ty); try discriminate.
    destruct (PV.Provers.meet_equals_tagged_immediates tenv0 f)
      as [[ | | ] | ]; discriminate.
  - intros te ty tenv ty_m n s _ _. unfold gwp; cbn [m_run jm].
    unfold jprover_inv. intros [He ->] Ht _ H i [_ Hp].
    change (jtype s ty = Some ty_m) in Ht.
    unfold jinv_answer in H. rewrite He, Ht in H.
    destruct (PV.Provers.meet_equals_tagged_immediates tenv0 ty_m)
      as [[ | | ] | ] eqn:E; try discriminate.
    exact Hp.
Qed.

Theorem joint_prover_inv_keeps :
  gprover_keeps jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty c_ans jprover_inv.
Proof.
  intros te ty n s Hok _. cbn.
  split; [exact Hok | split; [exact I | split;
    [exact (jgrows s s (jstays_refl s)) | exact (jstays_refl s)]]].
Qed.

(* THE TWO READINGS THAT FOLLOW THE STATES: a type and an environment
   read through the table of the state, which a later state keeps. *)
Theorem joint_type_env_follow :
  gtype_env_follow jo jEl_o Empty_set jEl_o1 jm c_dacc c_id c_ty c_id c_nat
    jSt jRs.
Proof.
  constructor.
  - intros s s' t Hst Hh. change (jtype s' t = jtype s t).
    destruct t as [i | u]; [ | reflexivity].
    change (jlookup s i <> None) in Hh. cbn.
    destruct (jlookup s i) as [e | ] eqn:E; [ | contradiction].
    rewrite (Hst i e E). reflexivity.
  - intros s s' te tenv Hst Hh. change (jlookup s te <> None) in Hh.
    change ((jlookup s' te = Some EEnv /\ tenv = tenv0)
            <-> (jlookup s te = Some EEnv /\ tenv = tenv0)).
    destruct (jlookup s te) as [e | ] eqn:E; [ | contradiction].
    rewrite (Hst te e E). reflexivity.
Qed.

(* THE TWO CLAIMS THAT THE THEOREMS TAKE, each a field of a larger
   group that the toy also has. *)
Theorem joint_invalid_maker :
  ginvalid_maker jo jEl_o Empty_set jEl_o1 jm jSt c_dacc jresult_invalid
    jspr_create_invalid.
Proof. constructor. intros dacc n s _ _. reflexivity. Qed.

Theorem joint_tagged_invalid_prover :
  gtagged_invalid_prover jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty jRs
    JInvalid jprover_inv.
Proof.
  constructor. intros te ty tenv ty_m n s _ _. unfold gwp; cbn [m_run jm].
  unfold jprover_inv. intros [He ->] Ht _ H i [_ Hp].
  change (jtype s ty = Some ty_m) in Ht.
  unfold jinv_answer in H. rewrite He, Ht in H.
  destruct (PV.Provers.meet_equals_tagged_immediates tenv0 ty_m)
    as [[ | | ] | ] eqn:E; try discriminate.
  exact Hp.
Qed.

(* ======================================================================== *)
(* 4. The instance of the arguments, the nests, the starts                 *)
(* ======================================================================== *)

(* THE TYPE OF THE ARGUMENT: the model's bottom of the kind of values,
   of which the model's prover of the tagged immediates answers
   Invalid. *)
Definition jbot : TG.flambda_type := TG.bottom KM.Value.
Definition jarg_inv : jEl c_ty := TModel jbot.

Lemma jbot_invalid :
  PV.Provers.meet_equals_tagged_immediates tenv0 jbot
  = Some PV.Meet_shortcut.Invalid.
Proof. vm_compute. reflexivity. Qed.

Lemma jbot_well_formed : FlambdaProversSpec.well_formed_input tenv0 jbot.
Proof.
  split.
  - intros nm ty b H. vm_compute in H. discriminate H.
  - vm_compute. reflexivity.
Qed.

(* AFTER THE CALL OF THE TYPING ENVIRONMENT, at every state after its
   end, the environment has the reading [tenv0] and the prover of the branch
   answers [Invalid]. *)
Lemma jafter_env (s s' : jstate) :
  jwf s -> jstays (s ++ [(length s, EEnv)]) s' ->
  jlookup s' (length s) = Some EEnv
  /\ jinv_answer s' (length s) jarg_inv = JInvalid.
Proof.
  intros Hwf Hst.
  assert (E : jlookup s' (length s) = Some EEnv)
    by exact (Hst (length s) EEnv (jsnoc_new s EEnv Hwf)).
  split; [exact E | ]. unfold jinv_answer. rewrite E.
  vm_compute. reflexivity.
Qed.

Theorem joint_invalid_nest (dacc : jEl c_dacc) (s0 : jstate) :
  gneed_meet_answered jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
    jtyping_env jprover_inv JInvalid dacc jarg_inv s0.
Proof.
  intros n s Hok _ _. change (jwf s) in Hok. unfold gwp; cbn.
  intros n' s' _ Hst' _.
  change (jstays (s ++ [(length s, EEnv)]) s') in Hst'.
  exact (proj2 (jafter_env s s' Hok Hst')).
Qed.

Theorem joint_tagged_nest (dacc : jEl c_dacc) (s0 : jstate) :
  gtagged_invalid_start jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
    jRs jtyping_env jprover_inv JInvalid dacc jarg_inv tenv0 jbot s0.
Proof.
  split; [reflexivity | split; [exact jbot_well_formed | ]].
  intros n s Hok _ _. change (jwf s) in Hok. unfold gwp; cbn.
  split.
  - split; [exact (jsnoc_new s EEnv Hok) | reflexivity].
  - intros n' s' _ Hst' _.
    change (jstays (s ++ [(length s, EEnv)]) s') in Hst'.
    exact (proj2 (jafter_env s s' Hok Hst')).
Qed.

(* ======================================================================== *)
(* 5. The inner level of each nest needs its anchor                        *)
(* ======================================================================== *)

(* THE TABLE THAT HOLDS THE IDENTIFIER 0 WITHOUT THE MARK. *)
Definition jother : jstate := [(0, EConst (FMI.Naked_immediate 1))].

Theorem joint_unscoped_false :
  gok jSt jother
  /\ jstays js0 jother
  /\ cheld jSt (c_pair c_id c_ty) jother (0, jarg_ty)
  /\ cheld jSt (c_pair c_id c_ty) jother (0, jarg_inv)
  /\ jtyping_env jdacc0 0 js0 = GReturned 0 [(0, EEnv)]
  /\ ~ jstays [(0, EEnv)] jother
  /\ ~ glater_ok jSt js0 (0 : jEl c_id, jarg_ty) (jprover 0 jarg_ty)
         (fun _ answer _ => answer = JNeed)
  /\ ~ glater_ok jSt js0 (0 : jEl c_id, jarg_inv) (jprover_inv 0 jarg_inv)
         (fun _ answer _ => answer = JInvalid).
Proof.
  assert (Hok : gok jSt jother) by reflexivity.
  assert (Hst : jstays js0 jother) by (intros i e H; discriminate H).
  assert (H1 : cheld jSt (c_pair c_id c_ty) jother (0, jarg_ty))
    by (cbn; split; [discriminate | exact I]).
  assert (H2 : cheld jSt (c_pair c_id c_ty) jother (0, jarg_inv))
    by (cbn; split; [discriminate | exact I]).
  split; [exact Hok | split; [exact Hst | split; [exact H1 | split;
    [exact H2 | split; [reflexivity | ]]]]].
  split; [ | split].
  - intro H. pose proof (H 0 EEnv eq_refl) as E. discriminate E.
  - intro H. pose proof (H 0 jother Hok Hst H1) as L.
    unfold gwp in L. cbn in L. discriminate L.
  - intro H. pose proof (H 0 jother Hok Hst H2) as L.
    unfold gwp in L. cbn in L. discriminate L.
Qed.

(* ======================================================================== *)
(* 6. One history: a new entry of the table, its model image                *)
(* ======================================================================== *)

Theorem joint_new_identifiers_inv :
  let t1 := [(0, EEnv)] in
  let t2 := [(0, EEnv); (1, EConst (FMI.Tagged_immediate 1))] in
  jtyping_env jdacc0 0 js0 = GReturned 0 t1
  /\ ~ r_env (jRs js0) 0 tenv0 /\ r_env (jRs t1) 0 tenv0
  /\ jterm_unboxed 1 0 t1 = GReturned 1 t2
  /\ jsimple t1 1 = None /\ ~ cheld jSt c_ty t1 (TAlias 1)
  /\ jsimple t2 1 = Some (FMI.Const (FMI.Tagged_immediate 1))
  /\ cheld jSt c_ty t2 (TAlias 1)
  /\ r_type_of_variable (jRs t2) [(0, TAlias 1)] 0 = Some (TAlias 1)
  /\ r_type (jRs t2) (TAlias 1)
     = Some (TG.alias_type_of (FMI.kind_of_const (FMI.Tagged_immediate 1))
               (FMI.Const (FMI.Tagged_immediate 1)))
  /\ cheld jSt c_dacc t2 [(0, TAlias 1)]
  /\ ~ cheld jSt c_dacc t1 [(0, TAlias 1)]
  /\ r_env (jRs t2) 0 tenv0
  /\ r_type (jRs t1) (TAlias 1) = None
  /\ r_type (jRs t2) (TAlias 0) = None.
Proof.
  cbn. repeat split; try reflexivity; try discriminate;
    first [ intros [H _]; discriminate H
          | intros [[_ H] _]; apply H; reflexivity
          | intro H; apply H; reflexivity ].
Qed.

(* ======================================================================== *)
(* 7. What the theorems use is not vacuous at the toy                      *)
(* ======================================================================== *)

Theorem joint_answers :
  jspr_create_invalid jdacc0 0 js0 = GReturned None js0
  /\ jresult_invalid None
  /\ jtyping_env jdacc0 0 js0 = GReturned 0 [(0, EEnv)]
  /\ r_env (jRs [(0, EEnv)]) 0 tenv0
  /\ jprover_inv 0 jarg_inv 0 [(0, EEnv)] = GReturned JInvalid [(0, EEnv)]
  /\ jprover_inv 0 jarg_inv 0 js0 = GReturned JNeed js0
  /\ r_type (jRs js0) jarg_inv = Some jbot
  /\ forall i : Z, ~ possible_tagged_immediate tenv0 jbot i.
Proof.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [split; reflexivity | ].
  split; [vm_compute; reflexivity | ].
  split; [reflexivity | split; [reflexivity | ]].
  intros i [_ H]. rewrite jbot_invalid in H. exact H.
Qed.

(* ======================================================================== *)
(* 8. All together                                                         *)
(* ======================================================================== *)

(* THE PREMISES OF THE STATEMENT OF THE FUNCTION AND OF ITS COMPANION:
   the claim of [SPR.create_invalid], the prover keeps, and at the
   instance a state with [ok] that holds the inputs and has the nest at
   [Invalid]. *)
Theorem joint_invalid_premises :
  ginvalid_maker jo jEl_o Empty_set jEl_o1 jm jSt c_dacc jresult_invalid
    jspr_create_invalid
  /\ gprover_keeps jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty c_ans
       jprover_inv
  /\ gok jSt js0
  /\ cheld jSt (c_pair c_dacc c_ty) js0 (jdacc0, jarg_inv)
  /\ gneed_meet_answered jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
       jtyping_env jprover_inv JInvalid jdacc0 jarg_inv js0.
Proof.
  split; [exact joint_invalid_maker | split;
    [exact joint_prover_inv_keeps | ]].
  split; [reflexivity | split; [cbn; tauto | ]].
  apply joint_invalid_nest.
Qed.

(* THE PREMISES OF THE STATEMENT OF THE TAGGED INSTANCE: the two
   readings that follow, the two claims, and at the instance a state
   with [ok] that holds the inputs and has the start condition. *)
Theorem joint_tagged_premises :
  gtype_env_follow jo jEl_o Empty_set jEl_o1 jm c_dacc c_id c_ty c_id c_nat
    jSt jRs
  /\ ginvalid_maker jo jEl_o Empty_set jEl_o1 jm jSt c_dacc jresult_invalid
       jspr_create_invalid
  /\ gtagged_invalid_prover jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty jRs
       JInvalid jprover_inv
  /\ gok jSt js0
  /\ cheld jSt (c_pair c_dacc c_ty) js0 (jdacc0, jarg_inv)
  /\ gtagged_invalid_start jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
       jRs jtyping_env jprover_inv JInvalid jdacc0 jarg_inv tenv0 jbot js0.
Proof.
  split; [exact joint_type_env_follow | split;
    [exact joint_invalid_maker | ]].
  split; [exact joint_tagged_invalid_prover | split; [reflexivity | split;
    [cbn; tauto | ]]].
  apply joint_tagged_nest.
Qed.

Print Assumptions joint_invalid_premises.
Print Assumptions joint_makers.
Print Assumptions joint_provers.
Print Assumptions joint_tagged_premises.
Print Assumptions joint_unscoped_false.
Print Assumptions joint_answers.
Print Assumptions joint_new_identifiers_inv.
