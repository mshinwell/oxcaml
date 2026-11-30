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

(* THE UNIT OF [try_to_reify_binds_states] OVER A
   MACHINE, ON THE STATES OVER CODES (SimplifyCodesSpec.v). THESE ARE
   THE FORMS STATED FOR THE PREMISES OF THAT THEOREM; the theorem is
   not stated in this file, and that these forms are all that its
   proof needs is shown only where the theorem is stated with them
   and proved. A type that a claim speaks of is [El] of a CODE that
   the group takes; what is held is asked by the forms of
   SimplifyCodesSpec.v that find the code from the type.
   - [greified_reads], [greification_ok]: THE GROUP OF THE
     REIFICATION, SIX CLAIMS. Three more claims of the unit have a
     shared home, and the theorem takes them beside this group: the
     adding of an equation ([gequation_claims],
     SimplifyEquationClaimsSpec.v), the name of a variable and the
     kind of a type ([gname_kind_claims],
     SimplifyNameKindMachineSpec.v). THE FINDING OF A TYPE IS NOT A
     CLAIM OF THE GROUP: what the theorem asks of it is asked AT ONE
     PLACE, as a level of the nest ([gfound_type_reads]).
   - [gfound_type_reads]: WHAT THE NEST ASKS AT THE ONE PLACE WHERE IT
     CALLS THE FIND. Where the typing environment given reads, at
     the state of the call, as the model's environment [tenv1], and
     the name given reads there, THROUGH THE VIEW OF THE NAMES
     ([tnm], [nmr]), as the name of the model's variable [x_m], and
     [tenv1] knows that name: THERE IS A TYPE that the model's
     [find] gives the name in [tenv1] at the kind read, and the type
     answered reads as it AT THE STATE AFTER. The view gives the name
     a description at the state named, and [nmr] relates the
     description to a name of the model; [nmr] IS A RELATION: a
     description may be related to several names, or to none. IT
     SAYS NOTHING OF THE FIND AT ANOTHER PLACE, and it is asked with
     the guards of its level: from EVERY state with [ok] that
     follows the anchor and holds the arguments, with every fuel,
     where the call returns.
   - [galias_equation_keeps_calls], [ganswer_binds_calls],
     [greify_binds_calls], [greify_does_not_lift_calls]: THE TWO
     NESTS OF PREMISES ON THE CALLS. Their last level, of the
     adding of an equation, is [gequation_keeps_calls] of
     SimplifyEquationClaimsSpec.v. THE LEVEL OF THE FIND, in the nest
     of the theorem, has [gfound_type_reads] beside the next level;
     in the nest of the companion it reads nothing.
     Each call is asked by [glater_ok] from the states with
     [ok] that follow the state after the call before and hold its
     arguments; the first from the states that follow [s0].
     [glater_ok St s0 x m Q] is, by definition,
     [gif_returns_okp St (fun s => gstays St s0 s) x m Q].
     WHAT THE NEST DOES NOT SAY: that the state after a call follows
     the state of the call. Over an arbitrary record of states the
     bare nest does not give it. At the states of record the keeping
     of each call of the list gives it; with that, and with [stays]
     reflexive and transitive, every state asked along a nested path
     follows [s0]. The proofs that take a nest use those facts.
     THE NEST ASKS OF EVERY FUTURE of each state that it is anchored
     at: a premise, not a claim of the group.
   - [gbound_variable_var_reads]: the bound variable's variable.
   - [greify_binds_start]: THE START CONDITION of the theorem, of the
     state of the call: THE TYPING ENVIRONMENT THAT THE TEXTS GIVE
     THE ACCUMULATOR AT THAT STATE ([acc_te]) READS THERE as [tenv1]
     (a reading of a value at one state: NO CALL IS ASKED); the bound
     variable's variable reads after the start; the nest.
   - [greify_text_claims]: TWO CLAIMS OF TEXT, each of a declared
     call and the text that it runs as, in the form [gruns_as_text]
     of SimplifyMachineSpec.v. Two more claims of text, of a value
     (the environment of an accumulator, the typing environment of
     an environment), have a shared home, and the premise takes them
     beside these two ([gvalue_text_claims],
     SimplifyValueTextsMachineSpec.v). The four are those that the
     proofs of the unit name.
   - [greify_text_held]: TWO FORMS OF THE LAW "THE TEXT OF A VALUE
     HELD IS HELD", of the two texts that the proofs of the unit
     read.
   - [greify_binds_premise]: THE WHOLE PREMISE OF THE THEOREM, as one
     conjunction over a machine: the laws of the states
     ([gstate_laws], SimplifyStateLawsMachineSpec.v), the two forms
     of the law of the texts, the law of the reading of a variable
     ([creading_follows], the same file), the two shared claims of
     text of a value and the two claims of text of this file, the
     three groups of claims, the two conditions on the model's
     values, and, of the state of the call: it has [ok], it holds
     the inputs, and the start condition. The typing environment of
     an accumulator that the start and the nest take is the
     composition of the readings of the claims of text.
   Nothing is proved here. This file follows no file of the
   compiler. *)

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
  SimplifyValueTextsMachineSpec.

(* What an answer of the reification is: "cannot", a lifting, a
   simple, or "invalid". *)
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

  (* The simple [v] that the reification answered, from the state [s]
     to the state [s'], reads as [s_m]: it was held at [s] and reads
     there as [s_m]; or the table of constants of [s'] gives it a
     description that reads as a constant, and [s_m] is that
     constant. *)
  Definition greified_reads (St : gstates) (smp_c : code)
      {Dacc Te Ty BVar D : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty (El smp_c) BVar)
      (tc : gtable_view MC (El smp_c) D) (cr : D -> const -> Prop)
      (s s' : m_state MC) (v : El smp_c) (s_m : simple) : Prop :=
    (gheld St s v /\ r_simple (Rs s) v = Some s_m)
    \/ exists (d : D) (c : const),
         glookup tc s' v = Some d /\ cr d c /\ s_m = Const c.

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
    g_simple_of_variable_ok :
      forall v : El vr_c,
        gif_returns_ok St v (simple_var v)
          (fun s sv s' => r_simple (Rs s') sv = Some (Var (Vs s v)));
    g_simple_equal_self_ok :
      forall s : El smp_c,
        gif_returns_ok St s (simple_equal s s) (fun _ e _ => e = true);
    g_alias_type_ok :
      forall (k : El kd_c) (s : El smp_c) (s_m : simple),
        gif_returns_ok St (k, s) (alias_of k s)
          (fun st ty s' =>
             r_simple (Rs st) s = Some s_m ->
             r_type (Rs s') ty = Some (alias_type_of (kind_of k) s_m));
    g_create_simple_ok :
      forall s : El smp_c,
        gif_returns_ok St s (create_simple s)
          (fun _ named _ => named = named_simple s);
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
    (* The view of the names and the reading of a kind: the level of
       the find reads a name and a kind. *)
    Variable ND : Type.
    Variable tnm : gtable_view MC (El nm_c) ND.
    Variable nmr : ND -> name -> Prop.
    Variable kind_of : El kd_c -> flambda_kind.
    (* The typing environment of an accumulator, read through the text
       of the accumulator at a state. *)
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

    (* The alias equation keeps: the kind of the type, the alias type
       of the simple, the name of the variable, the equation. [te0] is
       the typing environment of the accumulator. *)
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

    (* What the answer of the reification asks, from the states that
       follow [s0], the state after the reification. *)
    Definition ganswer_binds_calls (te0 : El te_c) (mode : El mode_c)
        (v : El vr_c) (ty : El ty_c) (allow_lifting : bool)
        (answer : El answer_c) (s0 : m_state MC) : Prop :=
      match answer_case answer with
      | shape_cannot => True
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

    (* WHAT THE NEST ASKS OF THE ONE CALL OF THE FIND, of the typing
       environment [te] and the name [nm] given, from the state [sc]
       of the call to the state [s'] after: where [te] reads at [sc]
       as [tenv1], and [nm] reads there through the view as the name
       of [x_m], and [tenv1] knows that name, THERE IS A TYPE that
       the model's [find] gives the name in [tenv1] at the kind read,
       and the type answered reads as it at [s']. *)
    Definition gfound_type_reads (te : El te_c) (nm : El nm_c)
        (kind : El kd_c) (tenv1 : Typing_env.t) (x_m : variable)
        (sc : m_state MC) (ty : El ty_c) (s' : m_state MC) : Prop :=
      r_env (Rs sc) te tenv1 ->
      greads_at tnm nmr sc nm (Name_var x_m) ->
      Typing_env.mem None tenv1 (Name_var x_m) = true ->
      exists t : flambda_type,
        Typing_env.find tenv1 (Name_var x_m) (Some (kind_of kind)) = Some t
        /\ r_type (Rs s') ty = Some t.

    (* THE NEST OF THE THEOREM: the calls of the text, in the order of
       the text. [sa] is the state of the first call of the nest: the
       typing environment of the accumulator is read through its text
       there. THE LEVEL OF THE FIND has, beside the next level, the
       reading of the type found ([gfound_type_reads], of the state
       [sc] of that call), for the model's environment [tenv1] and
       variable [x_m] of the start. The reification is ONE call on
       the environment, the typing environment and the type: no
       function is an argument. *)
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

    (* THE NEST OF THE COMPANION: the same calls down to the
       reification; where the answer is a lifting, [is_normal] of the
       name mode and the flag are not both true. It reads nothing as
       the model's. *)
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

    (* From a state that follows [s0] and holds a bound variable, the
       variable that its first projection answers reads as [x_m] at
       the state after. *)
    Definition gbound_variable_var_reads
        (Vs : m_state MC -> El vr_c -> variable) (x : El bvar_c)
        (x_m : variable) (s0 : m_state MC) : Prop :=
      glater_ok St s0 x (bv_var x) (fun _ v s' => Vs s' v = x_m).

    (* THE START CONDITION OF THE THEOREM, of the state [s] of the
       call: the typing environment that the texts give the
       accumulator at [s] reads there as [tenv1] (no call is asked);
       after [s] the variable of the bound variable reads as [x_m];
       and THE NEST, asked from the states that follow [s]. *)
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
(* 3. The claims of text that the proofs of the unit use                    *)
(* ======================================================================== *)

(* [da_text] and [de_text]: the text of an accumulator and of an
   environment, read at a state. Of each claim, a declared call and
   THE TEXT THAT IT RUNS AS: at the instance of Simplify's Rocq text,
   a function of that text; at a toy, a computation of the toy. EACH
   CLAIM IS OF EVERY FUEL AND EVERY STATE, AND OF THE TEXT READ AT ANY
   STATE [sx]. The two claims of text of a value that the proofs of
   the unit use beside these are [gvalue_text_claims] of
   SimplifyValueTextsMachineSpec.v, a file that this unit shares with
   others. *)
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

  (* THE TEXT OF A VALUE HELD IS HELD, of the two texts that the
     proofs of the unit read: the text of an accumulator and the text
     of an environment, each read at a state. *)
  Record greify_text_held (St : gstates) (dacc_c dat_c denv_c det_c : code)
      (da_text : m_state MC -> El dacc_c -> El dat_c)
      (de_text : m_state MC -> El denv_c -> El det_c) : Prop := {
    g_da_text_held : creading_held St dacc_c dat_c da_text;
    g_de_text_held : creading_held St denv_c det_c de_text
  }.

  Variable St : gstates.
  (* The codes: of the types of the group of the reification and of
     the nests; of a number, a set of numbers and a set of pairs (the
     laws of the states); of the texts of an accumulator and of an
     environment. *)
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
  (* The two declared calls of the claims of text of this file, and
     their texts. *)
  Variable add_eq_var :
    El denv_c -> El vr_c -> El ty_c -> m_comp MC (El denv_c).
  Variable add_eq_var_text :
    El det_c -> El vr_c -> El ty_c -> m_comp MC (El det_c).
  Variable with_denv : El dacc_c -> El denv_c -> m_comp MC (El dacc_c).
  Variable with_denv_text : El dat_c -> El denv_c -> m_comp MC (El dat_c).

  (* THE WHOLE PREMISE OF THE THEOREM, of the inputs of a call of the
     text and of the state [s] of that call. THE TYPING ENVIRONMENT OF
     AN ACCUMULATOR THAT THE START AND THE NEST TAKE is the
     composition of the readings of the claims of text: the typing
     environment of the text of the environment of the text of the
     accumulator. *)
  Definition greify_binds_premise (dacc : El dacc_c) (x : El bvar_c)
      (kind : El kd_c) (allow_lifting : bool) (tenv1 : Typing_env.t)
      (x_m : variable) (s : m_state MC) : Prop :=
    (* the laws *)
    gstate_laws O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c num_c
      nset_c pset_c kd_c St Rs Ns tc cr tn nr alias_of elements
      pair_elements
    /\ greify_text_held St dacc_c dat_c denv_c det_c da_text de_text
    /\ creading_follows St vr_c Vs
    (* the claims of text: the shared two of a value, and the two of
       a declared call and its text *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ greify_text_claims MC da_text de_text add_eq_var add_eq_var_text
         with_denv with_denv_text
    (* the three groups of claims *)
    /\ greification_ok O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c
         vr_c kd_c denv_c answer_c named_c mw_c sn_c Rs Vs kind_of tc cr
         answer_simple answer_invalid named_simple created_is reify
         simple_var simple_equal alias_of create_simple create_term
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* the two conditions on the model's values *)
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
