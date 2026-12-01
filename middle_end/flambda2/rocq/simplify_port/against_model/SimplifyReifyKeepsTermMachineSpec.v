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

(* REIFICATION KEEPS THE TERM AND THE ACCUMULATOR, IN THREE CASES
   ([try_to_reify] of Simplify's Rocq text, lifting/Reification.v 241
   to 306): THE NEST OF PREMISES ON THE CALLS OF THE TEXT, OVER A
   MACHINE AND OVER CODES ([greify_keeps_term_calls]), AND THE WHOLE
   PREMISE OF THE STATEMENT AS ONE CONJUNCTION
   ([greify_keeps_term_premise]). NOTHING IS PROVED HERE, AND NO
   STATEMENT IS IN THIS FILE: the statement is of Simplify's Rocq
   text (SimplifyReifyKeepsTermStatesSpec.v); it is proved in
   SimplifyReifyKeepsTermStatesProofs.v.

   THE FORM IS THAT OF THE UNIT OF [try_to_reify_binds_states]
   (SimplifyReifyBindsMachineSpec.v), of the same text. That unit
   has a companion, the theorem [try_to_reify_keeps_states]. It is
   about the states: under a nest (a premise on what the declared
   calls answer) that asks only that the text does not lift, it
   concludes of the state after and not which pair is returned; it
   takes no group of claims and no reading. The statement that
   takes the nest of this file concludes which pair is returned.
   The nest of the companion
   ([greify_does_not_lift_calls]) is, level by level, the calls of
   the text down to the reification, each asked by [glater_ok] from
   the states with [gok] that follow the state after the call before
   and hold its arguments; the first from the states that follow
   [s0]. The reification is ONE call on the environment, the typing
   environment and the type: no function is an argument.
   [glater_ok St s0 x m Q] is, by definition,
   [gif_returns_okp St (fun s => gstays St s0 s) x m Q]
   (SimplifyCodesSpec.v).

   THE NEST OF THIS FILE HAS THE SAME EIGHT LEVELS. WHAT IT ASKS OF
   THE ANSWER OF THE REIFICATION IS ANOTHER THING
   ([ganswer_keeps_term_calls]), by the four shapes of an answer
   ([answer_shape], of that file):
    - "cannot": nothing is asked;
    - a lifting: of what [is_normal] returns of the name mode, from
      the states that follow the state after the reification and
      hold the name mode, IF IT RETURNS, that it and the permission
      to lift are not both true (as the companion's nest);
    - a simple: of what [simple_var] returns of the variable, from
      the states that follow the state after the reification and
      hold the variable, and then of what [simple_equal] returns of
      the simple of the answer and that simple, from the states that
      follow the state after that call and hold the two, IF EACH
      RETURNS, that the second answers true (the companion's nest
      asks nothing of a simple);
    - "invalid": False. AN ANSWER THAT IS INVALID IS SHUT OUT (the
      companion's nest asks nothing of it).
   IN THESE THREE CASES, IF THE TEXT RETURNS, ITS RESULT IS THE PAIR
   (Ok term, dacc) OF THE GIVEN VALUES. Of the cases shut out (a constant
   is lifted; a term is made of the simple of the answer; invalid)
   nothing is said in this file or by the statement that takes its
   nest: not that what the text returns there is another pair.

   WHAT THE NEST DOES NOT SAY: that a call returns; which permitted
   answer reification returns; that the state after a call follows the state
   of the call (over an arbitrary record of states the bare nest does
   not give it; at the states of record the keeping of each call of
   the list gives it). THE NEST ASKS OF EVERY FUTURE of each state
   that it is anchored at, at every fuel: IT IS A PREMISE, AND NO
   RECORD OF ONE RUN.

   THE WHOLE PREMISE ([greify_keeps_term_premise]), of the inputs of a
   call of the text and of the state [s] of that call: the state has
   [gok]; it holds the accumulator, the bound variable and the kind;
   and the nest, asked from the states that follow [s]. THE NEST IS
   ITSELF A PREMISE ON WHAT THE CALLS RETURN. No additional state
   law, separate call claim, text claim or reading is assumed beyond
   the displayed nest and imported framework. That the state holds
   the term or the debugging information is not asked.

   NOT IN THIS FILE: the instance at Simplify's Rocq text and the
   statement (SimplifyReifyKeepsTermStatesSpec.v). NO EXAMPLE OF THIS
   PREMISE IS GIVEN: none of the files of this statement has a
   machine and a state at which it is shown to hold.

   This file follows no file of the compiler. THE NEST FOLLOWS THE
   BODY OF [try_to_reify] IN THE ROCQ TEXT OF SIMPLIFY
   (lifting/Reification.v 241 to 306): its declared calls down to
   the reification, in their order, as the functions of the
   section; the four cases of the answer; the test of the name
   mode and of the permission to lift; the two calls of the case
   of a simple. IT IS A PROPOSITION ABOUT WHAT THOSE CALLS RETURN,
   AND NOT A TRANSCRIPTION OF THE BODY OF THAT FUNCTION: it does
   not compute what the function returns. LINES OF THIS FILE ARE
   LINES OF SimplifyReifyBindsMachineSpec.v, white space apart: the
   opening of the section and the variables of the calls; in
   [ganswer_keeps_term_calls], the nine lines from "match" down to
   the call of [simple_equal], which are lines of
   [ganswer_binds_calls]; in [greify_keeps_term_calls], the
   nineteen lines after its first, down to the reification, which
   are lines of [greify_does_not_lift_calls]. What is asked of the
   answer follows [answer_keeps] (SimplifyReifyKeepsSpec.v 188 to
   202), over a machine and in the form of a call after another. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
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

  (* WHAT THE ANSWER OF THE REIFICATION ASKS, from the states that
     follow [s0], the state after the reification. [mode] and [v] are
     the name mode and the variable that the calls before it
     returned. *)
  Definition ganswer_keeps_term_calls (mode : El mode_c) (v : El vr_c)
      (allow_lifting : bool) (answer : El answer_c) (s0 : m_state MC)
      : Prop :=
    match answer_case answer with
    | shape_cannot => True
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

  (* THE NEST: the calls of the text, in the order of the text, down
     to the reification; then what its answer asks. It reads nothing
     as the model's. *)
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

  (* THE WHOLE PREMISE OF THE STATEMENT, of the inputs of a call of the
     text and of the state [s] of that call. *)
  Definition greify_keeps_term_premise (dacc : El dacc_c) (x : El bvar_c)
      (kind : El kd_c) (allow_lifting : bool) (s : m_state MC) : Prop :=
    gok St s
    /\ gheld St s (dacc, x, kind)
    /\ greify_keeps_term_calls dacc x kind allow_lifting s.

End Reify_keeps_term.
