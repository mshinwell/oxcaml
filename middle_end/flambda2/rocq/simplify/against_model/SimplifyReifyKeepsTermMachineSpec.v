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

(* This file gives the premise of a statement about [try_to_reify]
   (lifting/Reification.v 281 to 333), over any machine with states over
   codes (SimplifyCodesSpec.v). At the machine of the text, if
   [try_to_reify] returns under this premise, its result is (Ok [term],
   [dacc]) for the given term and accumulator. The premise asks nothing more
   of an answer that cannot reify. For a lifting, if [is_normal] returns
   true, lifting must not be allowed; for a simple, if [simple_var] and then
   [simple_equal] return, the comparison must return true. An Invalid answer
   is excluded. The statement is [try_to_reify_keeps_term_machine_statement]
   (SimplifyReifyKeepsTermStatesSpec.v). Nothing is proved here, and the
   file follows no file of the compiler. README.md explains the terms
   machine, codes, nest of premises on calls, anchored and Rocq text of
   Simplify.
   The nest has the eight calls of [greify_does_not_lift_calls]
   (SimplifyReifyBindsMachineSpec.v); what it asks of the answer follows
   [answer_keeps] (SimplifyReifyKeepsSpec.v 188 to 202). The opening of the
   section, the variables of the calls and parts of the two nests are lines
   of SimplifyReifyBindsMachineSpec.v, white space apart. *)

From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyReifyBindsMachineSpec.

Section Reify_keeps_term.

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
  Variables dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c denv_c answer_c
    mode_c : code.
  Variable answer_case : El answer_c -> answer_shape (El smp_c).
  (* The calls, in the order of the text. *)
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

  (* This is what the nest asks of the answer of the reification, by its
     shape, from the states after [s0], the state after the reification.
     [mode] and [v] are the name mode and variable that earlier calls gave. *)
  Definition ganswer_keeps_term_calls (mode : El mode_c) (v : El vr_c)
      (allow_lifting : bool) (answer : El answer_c) (s0 : m_state MC)
      : Prop :=
    match answer_case answer with
    | shape_cannot => True
    (* CR-someday mshinwell: These arms exclude a lifting when [is_normal]
       returns true and lifting is allowed, a simple when the comparison with
       the variable's simple returns false, and an Invalid answer. *)
    | shape_lift =>
      glater_ok St s0 mode (is_normal mode)
        (fun _ normal _ => normal && allow_lifting = false)
    | shape_simple s =>
      glater_ok St s0 v (simple_var v)
        (fun _ sv s1 =>
           glater_ok St s1 (s, sv) (simple_equal s sv)
             (fun _ same _ => same = true))
    | shape_invalid => False
    end.

  (* The nest: the declared calls of [try_to_reify] down to the reification,
     in the order of the text, then [ganswer_keeps_term_calls]. Each call is
     anchored where the call before returned, the first at [s0]. *)
  Definition greify_keeps_term_calls (dacc : El dacc_c) (x : El bvar_c)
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
                              ganswer_keeps_term_calls mode v
                                allow_lifting answer s8)))))))).

  (* The whole premise, at the state [s] of the call of [try_to_reify]: [gok]
     holds of [s], [s] holds [dacc], [x] and [kind], and the nest is anchored
     at [s]. *)
  Definition greify_keeps_term_premise (dacc : El dacc_c) (x : El bvar_c)
      (kind : El kd_c) (allow_lifting : bool) (s : m_state MC) : Prop :=
    gok St s
    /\ gheld St s (dacc, x, kind)
    /\ greify_keeps_term_calls dacc x kind allow_lifting s.

End Reify_keeps_term.
