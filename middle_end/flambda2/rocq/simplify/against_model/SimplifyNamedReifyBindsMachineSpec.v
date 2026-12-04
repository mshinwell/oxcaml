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

(* THE JOIN OF THE WALK OF ONE CALLER TO THE UNIT
   OF [try_to_reify], OVER A MACHINE, ON THE STATES OVER CODES
   (SimplifyCodesSpec.v). ONE DEFINITION HAS THE WHOLE PREMISE OF THE
   JOINED STATEMENT ([gjoin_premise]), AND ONE STATEMENT OVER EVERY
   MACHINE IS THE PRODUCT OF THIS FILE
   ([gjoin_gives_unit_premise_statement]).

   THE PRODUCT, TO BE READ ALONE. Over every machine, every record of
   states, every choice of codes, readings, views, texts and calls:
       IF THE WHOLE PREMISE OF THE JOIN HOLDS ([gjoin_premise]),
       THEN THE WHOLE PREMISE OF THE UNIT HOLDS AT THE STATE OF THE
       CALL, and the text of the function returned, from that state,
       what the declared function returned.
   "THE WHOLE PREMISE OF THE UNIT" IS THE DEFINITION
   [greify_binds_premise] OF SimplifyReifyBindsMachineSpec.v, BY NAME,
   with the same codes, readings, views, texts and calls, of the
   accumulator, the bound variable, the kind and the flag of the
   call, the model's environment and variable of the caller's
   condition, and the state [s1] of the call. It is the one
   conjunction that the theorem of the unit takes at the machine of
   Simplify's Rocq text ([try_to_reify_binds_machine_statement],
   SimplifyReifyBindsStatesSpec.v). So what this statement gives is
   what that theorem asks, and the run of the text that its
   conclusion is about. NOTHING OF THE TEXT OF [try_to_reify] IS IN
   THIS FILE, and the conclusion of the unit ([reified_binds]) is not
   stated over a machine: the theorem is of the text's machine.

   THE WHOLE PREMISE OF THE JOIN ([gjoin_premise]) is four parts.
   1. THE GROUPS ([greify_groups]): the first eight conjuncts of
      [greify_binds_premise], each as it is there: the laws of the
      states, the two forms of the law of the texts, the law of the
      reading of a variable, the two shared claims of text of a
      value and the two claims of text of the unit, and the three
      groups of claims. 31 named fields.
   2. ONE MORE CLAIM OF TEXT: the declared function of the
      reification ([try_reify]) runs as its text ([try_reify_text]),
      of every argument, with every fuel and from every state, in
      the form [gruns_as_text] with the identity as the reading. At
      the machine of Simplify's Rocq text it is the field
      [text_try_to_reify] of the landed record [reification_text].
   3. THE CALL ([greify_called_at]), with its states and what it
      returned NAMED: the state [s1] of the call has [ok], holds the
      six arguments of the call and comes after the state [s9] where
      the answer of the primitive was returned; [s1] is the state at
      which the function of the kind of the result of a primitive
      ([result_kind]) returned the kind of the call, from a state
      [s0] (of which nothing else is asked); and the declared
      function returned [out] at [s2] from [s1], with the fuel [n].
      It is what the walk of the arm gives
      ([reify_called], SimplifyNamedReachSpec.v), with the witnesses
      as parameters.
   4. THE CALLER'S CONDITION ([gprimitive_answer_gives_start]), of
      the accumulator [dacc1] that the answer of the primitive has,
      at the state [s9], for the model's environment [tenv1] and
      variable [x_m]: the environment fits and has the variable in
      scope; and at every state with [ok] that comes after [s9],
      holds [dacc1], the bound variable and a kind, and at which
      [result_kind] returned that kind of the primitive, THE START
      CONDITION OF THE UNIT ([greify_binds_start]) holds. It is the
      form over a machine of [primitive_answer_gives_start]
      (SimplifyNamedReifyBindsSpec.v): A SUFFICIENT CONDITION THAT A
      STATEMENT ABOUT THE FUNCTION THAT SIMPLIFIES A PRIMITIVE COULD
      SUPPLY FOR THIS JOIN. It is not shown necessary, nor the
      weakest one. NOTHING HERE GIVES IT.
   A PRIMITIVE AND WHAT THE REIFICATION RETURNS ARE TYPES, not codes:
   nothing is asked to be held of them. The debugging information
   has a code: it is one of the six arguments held.

   HOW THE PRODUCT IS PROVED (SimplifyNamedReifyBindsMachineProofs.v):
   what is held of the six arguments gives what is held of the three
   (by computation on the code of a pair); the caller's condition is
   used AT THE ONE STATE [s1], with the run of [result_kind] as its
   witness; the claim of text turns the run of the declared function
   into the run of the text. No law of [stays] is used. THE
   STATEMENT IS CONDITIONAL: its hypothesis is [gjoin_premise], whole;
   the groups are passed on as they are.

   Nothing is proved here. This file follows no file of the
   compiler. One definition, [greify_called_at], says the two calls
   at the end of the arm of a primitive of [simplify_named0]
   (Simplify_named.v 231 and 232) in their order, with the two
   functions as parameters; the calls of the premise of the unit
   are parameters too, in the order of
   SimplifyReifyBindsMachineSpec.v. *)

From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyReifyBindsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyNameKindMachineSpec SimplifyEquationClaimsSpec
  SimplifyValueTextsMachineSpec SimplifyReifyBindsMachineSpec.

Section Join_premise.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  (* The codes of the premise of the unit, in its order, and one
     more: of the debugging information. *)
  Variables dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c denv_c answer_c
    named_c mw_c sn_c mode_c num_c nset_c pset_c dat_c det_c dbg_c : code.
  (* The descriptions of the three views; the type of a primitive
     and the type of what the reification returns. *)
  Variables CD VD ND Prim Out : Type.
  (* The readings and the views. *)
  Variable Rs :
    m_state MC ->
    greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
  Variable Ns :
    m_state MC -> gnum_readings (El num_c) (El nset_c) (El pset_c).
  Variable tc : gtable_view MC (El smp_c) CD.
  Variable cr : CD -> const -> Prop.
  Variable tn : gtable_view MC (El smp_c) VD.
  Variable nr : VD -> variable -> Prop.
  Variable tnm : gtable_view MC (El nm_c) ND.
  Variable nmr : ND -> name -> Prop.
  Variable Vs : m_state MC -> El vr_c -> variable.
  Variable kind_of : El kd_c -> flambda_kind.
  (* The texts. *)
  Variable da_text : m_state MC -> El dacc_c -> El dat_c.
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable text_denv : El dat_c -> El denv_c.
  Variable de_te : m_state MC -> El denv_c -> El te_c.
  (* What an answer and a term are. *)
  Variable answer_case : El answer_c -> answer_shape (El smp_c).
  Variable answer_simple : El smp_c -> El answer_c.
  Variable answer_invalid : El answer_c.
  Variable named_simple : El smp_c -> El named_c.
  Variable created_is : El named_c -> El sn_c -> Prop.
  (* The calls of the premise of the unit. *)
  Variable bv_mode : El bvar_c -> m_comp MC (El mode_c).
  Variable bv_var : El bvar_c -> m_comp MC (El vr_c).
  Variable da_denv : El dacc_c -> m_comp MC (El denv_c).
  Variable name_var : El vr_c -> m_comp MC (El nm_c).
  Variable de_typing_env : El denv_c -> m_comp MC (El te_c).
  Variable find_type :
    El te_c -> El nm_c -> option (El kd_c) -> m_comp MC (El ty_c).
  Variable reify :
    El denv_c -> El te_c -> El ty_c -> m_comp MC (El answer_c).
  Variable is_normal : El mode_c -> m_comp MC bool.
  Variable simple_var : El vr_c -> m_comp MC (El smp_c).
  Variable simple_equal : El smp_c -> El smp_c -> m_comp MC bool.
  Variable type_kind : El ty_c -> m_comp MC (El kd_c).
  Variable alias_of : El kd_c -> El smp_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).
  Variable create_simple : El smp_c -> m_comp MC (El named_c).
  Variable create_term : El mw_c -> El named_c -> m_comp MC (El sn_c).
  Variable elements : El nset_c -> m_comp MC (list (El num_c)).
  Variable pair_elements :
    El pset_c -> m_comp MC (list (El num_c * El num_c)).
  Variable add_eq_var :
    El denv_c -> El vr_c -> El ty_c -> m_comp MC (El denv_c).
  Variable add_eq_var_text :
    El det_c -> El vr_c -> El ty_c -> m_comp MC (El det_c).
  Variable with_denv : El dacc_c -> El denv_c -> m_comp MC (El dacc_c).
  Variable with_denv_text : El dat_c -> El denv_c -> m_comp MC (El dat_c).
  (* THE CALLS OF THE JOIN: the function of the kind of the result of
     a primitive; the declared function of the reification, and its
     text. *)
  Variable result_kind : Prim -> m_comp MC (El kd_c).
  Variable try_reify :
    El dacc_c -> El dbg_c -> El sn_c -> El bvar_c -> El kd_c -> bool ->
    m_comp MC Out.
  Variable try_reify_text :
    El dacc_c -> El dbg_c -> El sn_c -> El bvar_c -> El kd_c -> bool ->
    m_comp MC Out.

  (* 1. THE GROUPS: the first eight conjuncts of [greify_binds_premise],
     each as it is there. *)
  Definition greify_groups : Prop :=
    gstate_laws O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c num_c
      nset_c pset_c kd_c St Rs Ns tc cr tn nr alias_of elements
      pair_elements
    /\ greify_text_held O El_o O1 El_o1 MC St dacc_c dat_c denv_c det_c
         da_text de_text
    /\ creading_follows St vr_c Vs
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ greify_text_claims MC da_text de_text add_eq_var add_eq_var_text
         with_denv with_denv_text
    /\ greification_ok O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c
         vr_c kd_c denv_c answer_c named_c mw_c sn_c Rs Vs kind_of tc cr
         answer_simple answer_invalid named_simple created_is reify
         simple_var simple_equal alias_of create_simple create_term
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation.

  (* 2. ONE MORE CLAIM OF TEXT: the declared function of the
     reification runs as its text. Of every argument, with every fuel
     and from every state. *)
  Definition gtry_reify_text_claim : Prop :=
    forall (dacc : El dacc_c) (dbg : El dbg_c) (term : El sn_c)
      (x : El bvar_c) (kind : El kd_c) (allow_lifting : bool),
      gruns_as_text MC (try_reify dacc dbg term x kind allow_lifting)
        (fun out : Out => out)
        (try_reify_text dacc dbg term x kind allow_lifting).

  (* 3. THE CALL, with its states and what it returned named. [s9] is
     the state where the answer of the primitive was returned; [s1]
     the state of the call; [s0] the state from which [result_kind]
     returned the kind at [s1]; [s2] the state after the call. *)
  Definition greify_called_at (s9 : m_state MC) (n : nat) (prim : Prim)
      (x : El bvar_c) (dbg1 : El dbg_c) (term : El sn_c)
      (dacc1 : El dacc_c) (s0 s1 s2 : m_state MC) (kind_c : El kd_c)
      (allow : bool) (out : Out) : Prop :=
    gok St s1
    /\ gheld St s1 (dacc1, dbg1, term, x, kind_c, allow)
    /\ gstays St s9 s1
    /\ m_run MC _ (result_kind prim) n s0 = GReturned kind_c s1
    /\ m_run MC _ (try_reify dacc1 dbg1 term x kind_c allow) n s1
       = GReturned out s2.

  (* 4. THE CALLER'S CONDITION: a sufficient condition that a
     statement about the function that simplifies a primitive could
     supply for this join (not shown necessary, nor the weakest), of
     the accumulator [dacc1] of its answer, at the state [s9]. The
     typing environment of an accumulator that the start takes is,
     as in the premise of the unit, the typing environment of the
     text of the environment of the text of the accumulator. *)
  Definition gprimitive_answer_gives_start (prim : Prim) (x : El bvar_c)
      (dacc1 : El dacc_c) (allow : bool) (tenv1 : Typing_env.t)
      (x_m : variable) (s9 : m_state MC) : Prop :=
    in_scope_in_terms tenv1 x_m
    /\ typing_env_fits tenv1
    /\ forall (s1 : m_state MC) (kind_c : El kd_c),
         gok St s1 ->
         gstays St s9 s1 ->
         gheld St s1 (dacc1, x, kind_c) ->
         (exists (n : nat) (s0 : m_state MC),
            m_run MC _ (result_kind prim) n s0 = GReturned kind_c s1) ->
         greify_binds_start O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c
           bvar_c nm_c vr_c kd_c denv_c answer_c mode_c Rs ND tnm nmr kind_of
           (fun sx d => de_te sx (text_denv (da_text sx d))) answer_case
           bv_mode bv_var da_denv name_var de_typing_env find_type reify
           is_normal simple_var simple_equal type_kind alias_of add_equation
           Vs dacc1 x kind_c allow tenv1 x_m s1.

  (* THE WHOLE PREMISE OF THE JOINED STATEMENT, as one conjunction. *)
  Definition gjoin_premise (prim : Prim) (x : El bvar_c) (dbg1 : El dbg_c)
      (term : El sn_c) (dacc1 : El dacc_c) (tenv1 : Typing_env.t)
      (x_m : variable) (s9 : m_state MC) (n : nat) (s0 s1 s2 : m_state MC)
      (kind_c : El kd_c) (allow : bool) (out : Out) : Prop :=
    greify_groups
    /\ gtry_reify_text_claim
    /\ greify_called_at s9 n prim x dbg1 term dacc1 s0 s1 s2 kind_c allow out
    /\ gprimitive_answer_gives_start prim x dacc1 allow tenv1 x_m s9.

  (* WHAT THE PRODUCT CONCLUDES: the whole premise of the unit
     ([greify_binds_premise], SimplifyReifyBindsMachineSpec.v) at the
     state [s1] of the call, and the run of the text from [s1]. *)
  Definition gunit_premise_at_call (dbg1 : El dbg_c) (term : El sn_c)
      (dacc1 : El dacc_c) (x : El bvar_c) (tenv1 : Typing_env.t)
      (x_m : variable) (n : nat) (s1 s2 : m_state MC) (kind_c : El kd_c)
      (allow : bool) (out : Out) : Prop :=
    greify_binds_premise O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c
      nm_c vr_c kd_c denv_c answer_c named_c mw_c sn_c mode_c num_c nset_c
      pset_c dat_c det_c CD VD ND Rs Ns tc cr tn nr tnm nmr Vs kind_of
      da_text de_text text_denv de_te answer_case answer_simple
      answer_invalid named_simple created_is bv_mode bv_var da_denv name_var
      de_typing_env find_type reify is_normal simple_var simple_equal
      type_kind alias_of add_equation create_simple create_term elements
      pair_elements add_eq_var add_eq_var_text with_denv with_denv_text
      dacc1 x kind_c allow tenv1 x_m s1
    /\ m_run MC _ (try_reify_text dacc1 dbg1 term x kind_c allow) n s1
       = GReturned out s2.

  (* THE PRODUCT, of these codes, readings, views, texts and calls:
     the whole premise of the join gives the whole premise of the
     unit at the state of the call, and the run of the text. *)
  Definition gjoin_gives_unit_premise_here : Prop :=
    forall (prim : Prim) (x : El bvar_c) (dbg1 : El dbg_c) (term : El sn_c)
      (dacc1 : El dacc_c) (tenv1 : Typing_env.t) (x_m : variable)
      (s9 : m_state MC) (n : nat) (s0 s1 s2 : m_state MC) (kind_c : El kd_c)
      (allow : bool) (out : Out),
      gjoin_premise prim x dbg1 term dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c
        allow out ->
      gunit_premise_at_call dbg1 term dacc1 x tenv1 x_m n s1 s2 kind_c allow
        out.

End Join_premise.

(* THE PRODUCT, OVER EVERY MACHINE: of every record of states and
   every choice of codes, types, readings, views, texts and calls. *)
Definition gjoin_gives_unit_premise_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @SimplifyCodesSpec.gstates O El_o O1 El_o1 MC)
    (dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c denv_c answer_c named_c
       mw_c sn_c mode_c num_c nset_c pset_c dat_c det_c dbg_c :
       SimplifyCodesSpec.code O O1)
    (CD VD ND Prim Out : Type),
    let El := SimplifyCodesSpec.El El_o El_o1 in
    forall
      (Rs :
         m_state MC ->
         greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (Ns : m_state MC -> gnum_readings (El num_c) (El nset_c) (El pset_c))
      (tc : gtable_view MC (El smp_c) CD) (cr : CD -> const -> Prop)
      (tn : gtable_view MC (El smp_c) VD) (nr : VD -> variable -> Prop)
      (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
      (Vs : m_state MC -> El vr_c -> variable)
      (kind_of : El kd_c -> flambda_kind)
      (da_text : m_state MC -> El dacc_c -> El dat_c)
      (de_text : m_state MC -> El denv_c -> El det_c)
      (text_denv : El dat_c -> El denv_c)
      (de_te : m_state MC -> El denv_c -> El te_c)
      (answer_case : El answer_c -> answer_shape (El smp_c))
      (answer_simple : El smp_c -> El answer_c)
      (answer_invalid : El answer_c)
      (named_simple : El smp_c -> El named_c)
      (created_is : El named_c -> El sn_c -> Prop)
      (bv_mode : El bvar_c -> m_comp MC (El mode_c))
      (bv_var : El bvar_c -> m_comp MC (El vr_c))
      (da_denv : El dacc_c -> m_comp MC (El denv_c))
      (name_var : El vr_c -> m_comp MC (El nm_c))
      (de_typing_env : El denv_c -> m_comp MC (El te_c))
      (find_type :
         El te_c -> El nm_c -> option (El kd_c) -> m_comp MC (El ty_c))
      (reify : El denv_c -> El te_c -> El ty_c -> m_comp MC (El answer_c))
      (is_normal : El mode_c -> m_comp MC bool)
      (simple_var : El vr_c -> m_comp MC (El smp_c))
      (simple_equal : El smp_c -> El smp_c -> m_comp MC bool)
      (type_kind : El ty_c -> m_comp MC (El kd_c))
      (alias_of : El kd_c -> El smp_c -> m_comp MC (El ty_c))
      (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c))
      (create_simple : El smp_c -> m_comp MC (El named_c))
      (create_term : El mw_c -> El named_c -> m_comp MC (El sn_c))
      (elements : El nset_c -> m_comp MC (list (El num_c)))
      (pair_elements : El pset_c -> m_comp MC (list (El num_c * El num_c)))
      (add_eq_var : El denv_c -> El vr_c -> El ty_c -> m_comp MC (El denv_c))
      (add_eq_var_text :
         El det_c -> El vr_c -> El ty_c -> m_comp MC (El det_c))
      (with_denv : El dacc_c -> El denv_c -> m_comp MC (El dacc_c))
      (with_denv_text : El dat_c -> El denv_c -> m_comp MC (El dat_c))
      (result_kind : Prim -> m_comp MC (El kd_c))
      (try_reify try_reify_text :
         El dacc_c -> El dbg_c -> El sn_c -> El bvar_c -> El kd_c -> bool ->
         m_comp MC Out),
      gjoin_gives_unit_premise_here O El_o O1 El_o1 MC St dacc_c te_c ty_c
        smp_c bvar_c nm_c vr_c kd_c denv_c answer_c named_c mw_c sn_c mode_c
        num_c nset_c pset_c dat_c det_c dbg_c CD VD ND Prim Out Rs Ns tc cr
        tn nr tnm nmr Vs kind_of da_text de_text text_denv de_te answer_case
        answer_simple answer_invalid named_simple created_is bv_mode bv_var
        da_denv name_var de_typing_env find_type reify is_normal simple_var
        simple_equal type_kind alias_of add_equation create_simple
        create_term elements pair_elements add_eq_var add_eq_var_text
        with_denv with_denv_text result_kind try_reify try_reify_text.
