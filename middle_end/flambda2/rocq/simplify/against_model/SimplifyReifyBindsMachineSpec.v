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

(* This file gives, over any machine and on the states over codes
   (SimplifyCodesSpec.v), the premises of [try_to_reify_binds_states]. That
   theorem, in SimplifyReifyBindsStatesSpec.v, is about [try_to_reify]
   (lifting/Reification.v) at the states of record;
   [try_to_reify_binds_machine_statement] states it with
   [greify_binds_premise] at the machine of the text as its premise. Nothing
   is proved here, and the file follows no file of the compiler. README.md
   explains the terms contract, reading, machine, codes, nest of premises on
   calls and Rocq text of Simplify.
   - [greification_ok]: six contracts on calls that [try_to_reify] makes,
     among them the reification. The theorem also takes [gequation_claims]
     (SimplifyEquationClaimsSpec.v) and [gname_kind_claims]
     (SimplifyNameKindMachineSpec.v).
   - [greify_binds_calls]: the nest of premises on the calls of
     [try_to_reify], each asked by [glater_ok] (SimplifyCodesSpec.v), with
     [ganswer_binds_calls] and [galias_equation_keeps_calls] for the calls
     after the reification. At the call that finds the type of the variable
     it also asks [gfound_type_reads].
   - [greify_does_not_lift_calls]: the nest of [try_to_reify_keeps_states].
   - [greify_binds_start]: the condition on the state of the call.
   - [greify_text_claims] and [greify_text_held]: two claims of text, and
     the law that the texts of a value held are held.
   - [greify_binds_premise]: the whole premise of the theorem, as one
     conjunction. *)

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
  SimplifyValueTextsMachineSpec.

(* The shape of an answer of the reification: it cannot reify, it
   proposes a lifting, it gives a simple, or it is Invalid. *)
Inductive answer_shape (Smp : Type) : Type :=
| shape_cannot
| shape_lift
| shape_simple (s : Smp)
| shape_invalid.

Arguments shape_cannot {Smp}.
Arguments shape_lift {Smp}.
Arguments shape_simple {Smp} s.
Arguments shape_invalid {Smp}.

Section Reify_groups.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* ====================================================================== *)
  (* 1. The group of the reification                                        *)
  (* ====================================================================== *)

  (* The simple [v] that the reification answered, from [s] to [s'], has
     the reading [s_m]: [v] is held at [s] with that reading there, or the
     table of constants of [s'] gives [v] a description that [cr] relates
     to a constant [c], and [s_m] is [Const c]. *)
  Definition greified_reads (St : gstates) (smp_c : code)
      {Dacc Te Ty BVar D : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty (El smp_c) BVar)
      (tc : gtable_view MC (El smp_c) D) (cr : D -> const -> Prop)
      (s s' : m_state MC) (v : El smp_c) (s_m : simple) : Prop :=
    (gheld St s v /\ r_simple (Rs s) v = Some s_m)
    \/ exists (d : D) (c : const),
         glookup tc s' v = Some d /\ cr d c /\ s_m = Const c.

  (* Six contracts on declared calls, each asked by [gif_returns_ok]: from
     every state with [ok] that holds the inputs, at every fuel, where the
     call returns. *)
  Record greification_ok (St : gstates)
      (dacc_c te_c ty_c smp_c bvar_c vr_c kd_c denv_c answer_c named_c mw_c
         sn_c : code)
      {D : Type}
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (Vs : m_state MC -> El vr_c -> variable)
      (kind_of : El kd_c -> flambda_kind)
      (tc : gtable_view MC (El smp_c) D) (cr : D -> const -> Prop)
      (answer_simple : El smp_c -> El answer_c)
      (answer_invalid : El answer_c)
      (named_simple : El smp_c -> El named_c)
      (created_is : El named_c -> El sn_c -> Prop)
      (reify : El denv_c -> El te_c -> El ty_c -> m_comp MC (El answer_c))
      (simple_var : El vr_c -> m_comp MC (El smp_c))
      (simple_equal : El smp_c -> El smp_c -> m_comp MC bool)
      (alias_of : El kd_c -> El smp_c -> m_comp MC (El ty_c))
      (create_simple : El smp_c -> m_comp MC (El named_c))
      (create_term : El mw_c -> El named_c -> m_comp MC (El sn_c))
      : Prop := {
    (* Where [te] and [ty] have the readings [tenv] and [t] at the call, and
       [well_formed_input tenv t] holds: a simple answer has a reading
       [s_m], in [tenv] at the normal name mode and of the kind of [t], that
       [only_value_of tenv t] holds of; an Invalid answer gives
       [no_value_of tenv t]. *)
    g_reify_ok :
      forall (denv : El denv_c) (te : El te_c) (ty : El ty_c)
        (tenv : Typing_env.t) (t : flambda_type),
        gif_returns_ok St (denv, te, ty) (reify denv te ty)
          (fun s answer s' =>
             r_env (Rs s) te tenv ->
             r_type (Rs s) ty = Some t ->
             well_formed_input tenv t ->
             (forall v : El smp_c,
                answer = answer_simple v ->
                exists s_m : simple,
                  greified_reads St smp_c Rs tc cr s s' v s_m
                  /\ Typing_env.mem_simple
                       (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
                     = true
                  /\ simple_of_kind tenv s_m (FlambdaTypeGrammar.kind t)
                  /\ only_value_of tenv t s_m)
             /\ (answer = answer_invalid -> no_value_of tenv t));
    (* At the state after, the simple of [v] has the reading [Var (Vs s v)],
       where [s] is the state of the call. *)
    g_simple_of_variable_ok :
      forall v : El vr_c,
        gif_returns_ok St v (simple_var v)
          (fun s sv s' => r_simple (Rs s') sv = Some (Var (Vs s v)));
    (* A simple is equal to itself. *)
    g_simple_equal_self_ok :
      forall s : El smp_c,
        gif_returns_ok St s (simple_equal s s) (fun _ e _ => e = true);
    (* If [s] has the reading [s_m] at the state of the call, the alias type
       answered has, at the state after, the reading
       [alias_type_of (kind_of k) s_m]. *)
    g_alias_type_ok :
      forall (k : El kd_c) (s : El smp_c) (s_m : simple),
        gif_returns_ok St (k, s) (alias_of k s)
          (fun st ty s' =>
             r_simple (Rs st) s = Some s_m ->
             r_type (Rs s') ty = Some (alias_type_of (kind_of k) s_m));
    (* [create_simple s] answers [named_simple s]. *)
    g_create_simple_ok :
      forall s : El smp_c,
        gif_returns_ok St s (create_simple s)
          (fun _ named _ => named = named_simple s);
    (* What [create_term] answers at [term] is related to [term] by
       [created_is]. *)
    g_term_of_created_ok :
      forall (machine_width : El mw_c) (term : El named_c),
        gif_returns_ok St (machine_width, term)
          (create_term machine_width term)
          (fun _ sn _ => created_is term sn)
  }.

  (* ====================================================================== *)
  (* 2. The premises on the calls: the two nests                            *)
  (* ====================================================================== *)

  Section Nests.

    Variable St : gstates.
    Variables dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c denv_c answer_c
      mode_c : code.
    Variable Rs :
      m_state MC ->
      greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
    (* [tnm] and [nmr] relate a name, at a state, to names of the model: a
       description may stand for several names or none. [kind_of] gives the
       model's kind of a kind. *)
    Variable ND : Type.
    Variable tnm : gtable_view MC (El nm_c) ND.
    Variable nmr : ND -> name -> Prop.
    Variable kind_of : El kd_c -> flambda_kind.
    (* [acc_te s dacc] is the typing environment that the text of the
       accumulator [dacc] has at the state [s]. *)
    Variable acc_te : m_state MC -> El dacc_c -> El te_c.
    Variable answer_case : El answer_c -> answer_shape (El smp_c).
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

    (* The calls after a simple answer [s] that [simple_equal] finds not
       equal to the simple of [v], down to [gequation_keeps_calls]. [te0]
       is the typing environment of the accumulator. *)
    Definition galias_equation_keeps_calls (te0 : El te_c) (v : El vr_c)
        (ty : El ty_c) (s : El smp_c) (s0 : m_state MC) : Prop :=
      glater_ok St s0 ty (type_kind ty)
        (fun _ k s1 =>
           glater_ok St s1 (k, s) (alias_of k s)
             (fun _ alias s2 =>
                glater_ok St s2 v (name_var v)
                  (fun _ nm s3 =>
                     gequation_keeps_calls O El_o O1 El_o1 MC St te_c nm_c
                       ty_c Rs add_equation te0 nm alias s3))).

    (* What the nest asks after the reification, by the shape of its
       answer, from the states that come after [s0], the state after the
       reification. *)
    Definition ganswer_binds_calls (te0 : El te_c) (mode : El mode_c)
        (v : El vr_c) (ty : El ty_c) (allow_lifting : bool)
        (answer : El answer_c) (s0 : m_state MC) : Prop :=
      match answer_case answer with
      | shape_cannot => True
      (* CR-someday mshinwell: This arm, and the same arm of
         [greify_does_not_lift_calls], leave out the runs that lift: those
         where the name mode is normal and [allow_lifting] is true. *)
      | shape_lift =>
        glater_ok St s0 mode (is_normal mode)
          (fun _ normal _ => normal && allow_lifting = false)
      | shape_simple s =>
        glater_ok St s0 v (simple_var v)
          (fun _ sv s1 =>
             glater_ok St s1 (s, sv) (simple_equal s sv)
               (fun _ same s2 =>
                  same = false ->
                  galias_equation_keeps_calls te0 v ty s s2))
      | shape_invalid => True
      end.

    (* What the nest asks of its call of the find, from [sc] to [s']: if [te]
       has the reading [tenv1] at [sc] and [nm] stands there for the name of
       [x_m], which is in [tenv1], the model's [find] gives that name a type
       at [kind_of kind], and it is a reading at [s'] of the type answered. *)
    Definition gfound_type_reads (te : El te_c) (nm : El nm_c)
        (kind : El kd_c) (tenv1 : Typing_env.t) (x_m : variable)
        (sc : m_state MC) (ty : El ty_c) (s' : m_state MC) : Prop :=
      r_env (Rs sc) te tenv1 ->
      greads_at tnm nmr sc nm (Name_var x_m) ->
      Typing_env.mem None tenv1 (Name_var x_m) = true ->
      exists t : flambda_type,
        Typing_env.find tenv1 (Name_var x_m) (Some (kind_of kind)) = Some t
        /\ r_type (Rs s') ty = Some t.

    (* The nest of the theorem: the declared calls of [try_to_reify], in the
       order of the text. The first is anchored at [s0], each later one at
       the state where the call before returned. [acc_te] is taken at [sa],
       the state of the first call; the call of the find also asks
       [gfound_type_reads]. *)
    Definition greify_binds_calls (dacc : El dacc_c) (x : El bvar_c)
        (kind : El kd_c) (allow_lifting : bool) (tenv1 : Typing_env.t)
        (x_m : variable) (s0 : m_state MC) : Prop :=
      glater_ok St s0 x (bv_mode x)
        (fun sa mode s1 =>
         glater_ok St s1 x (bv_var x)
           (fun _ v s2 =>
            glater_ok St s2 dacc (da_denv dacc)
              (fun _ denv s3 =>
               glater_ok St s3 v (name_var v)
                 (fun _ nm s4 =>
                  glater_ok St s4 denv (de_typing_env denv)
                    (fun _ te s5 =>
                     glater_ok St s5 (te, nm, Some kind)
                       (find_type te nm (Some kind))
                       (fun sc ty s6 =>
                        gfound_type_reads te nm kind tenv1 x_m sc ty s6
                        /\ glater_ok St s6 denv (de_typing_env denv)
                             (fun _ te' s7 =>
                              glater_ok St s7 (denv, te', ty)
                                (reify denv te' ty)
                                (fun _ answer s8 =>
                                   ganswer_binds_calls (acc_te sa dacc) mode
                                     v ty allow_lifting answer s8)))))))).

    (* The nest of [try_to_reify_keeps_states]: the same calls down to the
       reification. Where the answer is a lifting, [is_normal] of the name
       mode and [allow_lifting] are not both true. It asks no reading. *)
    Definition greify_does_not_lift_calls (dacc : El dacc_c) (x : El bvar_c)
        (kind : El kd_c) (allow_lifting : bool) (s0 : m_state MC) : Prop :=
      glater_ok St s0 x (bv_mode x)
        (fun _ mode s1 =>
         glater_ok St s1 x (bv_var x)
           (fun _ v s2 =>
            glater_ok St s2 dacc (da_denv dacc)
              (fun _ denv s3 =>
               glater_ok St s3 v (name_var v)
                 (fun _ nm s4 =>
                  glater_ok St s4 denv (de_typing_env denv)
                    (fun _ te s5 =>
                     glater_ok St s5 (te, nm, Some kind)
                       (find_type te nm (Some kind))
                       (fun _ ty s6 =>
                        glater_ok St s6 denv (de_typing_env denv)
                          (fun _ te' s7 =>
                           glater_ok St s7 (denv, te', ty)
                             (reify denv te' ty)
                             (fun _ answer s8 =>
                                match answer_case answer with
                                | shape_lift =>
                                  glater_ok St s8 mode (is_normal mode)
                                    (fun _ normal _ =>
                                       normal && allow_lifting = false)
                                | _ => True
                                end)))))))).

    (* From every state with [ok] that comes after [s0] and holds [x], the
       variable that [bv_var] answers has the reading [x_m] by [Vs] at the
       state after. *)
    Definition gbound_variable_var_reads
        (Vs : m_state MC -> El vr_c -> variable) (x : El bvar_c)
        (x_m : variable) (s0 : m_state MC) : Prop :=
      glater_ok St s0 x (bv_var x) (fun _ v s' => Vs s' v = x_m).

    (* The start condition of the theorem, at the state [s] of the call:
       [acc_te s dacc] has the reading [tenv1] at [s], which asks no call,
       and [gbound_variable_var_reads] and the nest hold from [s]. *)
    Definition greify_binds_start (Vs : m_state MC -> El vr_c -> variable)
        (dacc : El dacc_c) (x : El bvar_c) (kind : El kd_c)
        (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
        (s : m_state MC) : Prop :=
      r_env (Rs s) (acc_te s dacc) tenv1
      /\ gbound_variable_var_reads Vs x x_m s
      /\ greify_binds_calls dacc x kind allow_lifting tenv1 x_m s.

  End Nests.

End Reify_groups.

(* ======================================================================== *)
(* 3. Two claims of text                                                    *)
(* ======================================================================== *)

(* Two claims of text ([gruns_as_text], SimplifyMachineSpec.v), with the
   texts taken at any state [sx]. The theorem also takes the claims of text
   [gvalue_text_claims] (SimplifyValueTextsMachineSpec.v). *)
Record greify_text_claims (MC : machine)
    {Dacc DaccT Denv DenvT Vr Ty : Type}
    (da_text : m_state MC -> Dacc -> DaccT)
    (de_text : m_state MC -> Denv -> DenvT)
    (add_equation_on_variable : Denv -> Vr -> Ty -> m_comp MC Denv)
    (add_equation_on_variable_text : DenvT -> Vr -> Ty -> m_comp MC DenvT)
    (with_denv : Dacc -> Denv -> m_comp MC Dacc)
    (with_denv_text : DaccT -> Denv -> m_comp MC DaccT) : Prop := {
  g_text_add_equation_on_variable :
    forall (sx : m_state MC) (denv : Denv) (v : Vr) (ty : Ty),
      gruns_as_text MC (add_equation_on_variable denv v ty) (de_text sx)
        (add_equation_on_variable_text (de_text sx denv) v ty);
  g_text_with_denv :
    forall (sx : m_state MC) (dacc : Dacc) (denv : Denv),
      gruns_as_text MC (with_denv dacc denv) (da_text sx)
        (with_denv_text (da_text sx dacc) denv)
}.

(* ======================================================================== *)
(* 4. The whole premise of the theorem                                      *)
(* ======================================================================== *)

Section Reify_premise.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* At a state with [ok], the text of an accumulator held there is held
     there, and so is the text of an environment held there
     ([creading_held], SimplifyStateLawsMachineSpec.v). *)
  Record greify_text_held (St : gstates) (dacc_c dat_c denv_c det_c : code)
      (da_text : m_state MC -> El dacc_c -> El dat_c)
      (de_text : m_state MC -> El denv_c -> El det_c) : Prop := {
    g_da_text_held : creading_held St dacc_c dat_c da_text;
    g_de_text_held : creading_held St denv_c det_c de_text
  }.

  Variable St : gstates.
  (* The codes: of the types of [greification_ok] and of the nests; of a
     number, a set of numbers and a set of pairs, for the laws of the
     states; of the texts of an accumulator and of an environment. *)
  Variables dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c denv_c answer_c
    named_c mw_c sn_c mode_c num_c nset_c pset_c dat_c det_c : code.
  Variables CD VD ND : Type.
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
  (* The calls. *)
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
  (* The two declared calls of [greify_text_claims], and their texts. *)
  Variable add_eq_var :
    El denv_c -> El vr_c -> El ty_c -> m_comp MC (El denv_c).
  Variable add_eq_var_text :
    El det_c -> El vr_c -> El ty_c -> m_comp MC (El det_c).
  Variable with_denv : El dacc_c -> El denv_c -> m_comp MC (El dacc_c).
  Variable with_denv_text : El dat_c -> El denv_c -> m_comp MC (El dat_c).

  (* The whole premise of the theorem, at the inputs of a call and its state
     [s]. At each state [sx], the start and the nest take
     [de_te sx (text_denv (da_text sx dacc))] as the typing environment of
     the accumulator. *)
  Definition greify_binds_premise (dacc : El dacc_c) (x : El bvar_c)
      (kind : El kd_c) (allow_lifting : bool) (tenv1 : Typing_env.t)
      (x_m : variable) (s : m_state MC) : Prop :=
    (* the laws *)
    gstate_laws O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c num_c
      nset_c pset_c kd_c St Rs Ns tc cr tn nr alias_of elements
      pair_elements
    /\ greify_text_held St dacc_c dat_c denv_c det_c da_text de_text
    /\ creading_follows St vr_c Vs
    (* the claims of text: the two of a value, and the two of a declared
       call *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ greify_text_claims MC da_text de_text add_eq_var add_eq_var_text
         with_denv with_denv_text
    (* the three groups of contracts *)
    /\ greification_ok O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c
         vr_c kd_c denv_c answer_c named_c mw_c sn_c Rs Vs kind_of tc cr
         answer_simple answer_invalid named_simple created_is reify
         simple_var simple_equal alias_of create_simple create_term
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* two conditions on [tenv1] and [x_m] *)
    /\ in_scope_in_terms tenv1 x_m
    /\ typing_env_fits tenv1
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, x, kind)
    /\ greify_binds_start O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c
         bvar_c nm_c vr_c kd_c denv_c answer_c mode_c Rs ND tnm nmr kind_of
         (fun sx d => de_te sx (text_denv (da_text sx d))) answer_case
         bv_mode bv_var da_denv name_var de_typing_env find_type reify
         is_normal simple_var simple_equal type_kind alias_of add_equation
         Vs dacc x kind allow_lifting tenv1 x_m s.

End Reify_premise.
