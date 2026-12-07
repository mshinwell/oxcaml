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

(* This file states, over every machine, that the premise of a call of
   [try_to_reify] from [simplify_named0] gives, at the state of the call,
   the premise of the theorem about [try_to_reify]. The statement is
   [gjoin_gives_unit_premise_statement], proved in
   SimplifyNamedReifyBindsMachineProofs.v; the states are those over codes
   (SimplifyCodesSpec.v). README.md explains the terms machine, claim of
   text, held, [ok], [stays] and Rocq text of Simplify.

   The premise, [gjoin_premise], has four parts: the groups of claims of
   [greify_binds_premise] (SimplifyReifyBindsMachineSpec.v); a claim of
   text for the declared [try_reify]; the call of [try_reify], with its
   states and its answer as parameters ([greify_called_at]); and a
   condition on the accumulator in the answer of the simplification of
   the primitive ([gprimitive_answer_gives_start]).

   The conclusion is that [greify_binds_premise] holds at the state of the
   call, and that the text of [try_reify] returns from that state the
   answer and the end state of the declared [try_reify].
   [greify_binds_premise] is the premise that
   [try_to_reify_binds_machine_statement] (SimplifyReifyBindsStatesSpec.v)
   takes at the machine of the text.

   [greify_called_at] states the two calls of lines 231 and 232 of
   Simplify_named.v, in the arm of a primitive of [simplify_named0], in
   their order, with the two functions as parameters. *)

From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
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
  (* The codes of [greify_binds_premise], in its order, and one more, of
     the debugging information. *)
  Variables dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c denv_c answer_c
    named_c mw_c sn_c mode_c num_c nset_c pset_c dat_c det_c dbg_c : code.
  (* The types of the descriptions of the three views, of a primitive and
     of what [try_reify] returns. The last two have no code, so no state is
     asked to hold a primitive or an answer of [try_reify]. *)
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
  (* The calls of [greify_binds_premise]. *)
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
  (* Three more calls: the function that gives the kind of the result of a
     primitive, and the declared function of reification and its text. *)
  Variable result_kind : Prim -> m_comp MC (El kd_c).
  Variable try_reify :
    El dacc_c -> El dbg_c -> El sn_c -> El bvar_c -> El kd_c -> bool ->
    m_comp MC Out.
  Variable try_reify_text :
    El dacc_c -> El dbg_c -> El sn_c -> El bvar_c -> El kd_c -> bool ->
    m_comp MC Out.

  (* Part 1 of the premise: the first eight conjuncts of
     [greify_binds_premise], as they are there. *)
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

  (* Part 2: the declared [try_reify] runs as its text, for every argument
     ([gruns_as_text], with the identity as the reading). At the machine of
     the text this is the field [text_try_to_reify] of [reification_text]. *)
  Definition gtry_reify_text_claim : Prop :=
    forall (dacc : El dacc_c) (dbg : El dbg_c) (term : El sn_c)
      (x : El bvar_c) (kind : El kd_c) (allow_lifting : bool),
      gruns_as_text MC (try_reify dacc dbg term x kind allow_lifting)
        (fun out : Out => out)
        (try_reify_text dacc dbg term x kind allow_lifting).

  (* Part 3: the call, with the witnesses of [reify_called]
     (SimplifyNamedReachSpec.v) as parameters. With the fuel [n],
     [result_kind] returns [kind_c] at [s1] from [s0], then [try_reify]
     returns [out] at [s2] from [s1]. *)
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

  (* Part 4: the caller's condition, the form over a machine of
     [primitive_answer_gives_start] (SimplifyNamedReifyBindsSpec.v). It asks
     [greify_binds_start] at each state with [ok] after [s9] that holds
     [dacc1], [x] and a kind that [result_kind] returns at that state. *)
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

  (* The whole premise of the statement. *)
  Definition gjoin_premise (prim : Prim) (x : El bvar_c) (dbg1 : El dbg_c)
      (term : El sn_c) (dacc1 : El dacc_c) (tenv1 : Typing_env.t)
      (x_m : variable) (s9 : m_state MC) (n : nat) (s0 s1 s2 : m_state MC)
      (kind_c : El kd_c) (allow : bool) (out : Out) : Prop :=
    greify_groups
    /\ gtry_reify_text_claim
    /\ greify_called_at s9 n prim x dbg1 term dacc1 s0 s1 s2 kind_c allow out
    /\ gprimitive_answer_gives_start prim x dacc1 allow tenv1 x_m s9.

  (* The conclusion: [greify_binds_premise] at the state [s1] of the call,
     and the run of the text of [try_reify] from [s1] to the answer of the
     declared call. *)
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

  (* At these codes, readings, views, texts and calls, [gjoin_premise]
     gives [gunit_premise_at_call]. *)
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

(* The statement, for every machine, record of states and choice of codes,
   types, readings, views, texts and calls. *)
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
