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

(* THE PROOFS OF THE THREE STATEMENTS OF FlambdaModelEntriesSpec.v:
   [entry_good_always], [exits_admit_outside_shown],
   [entries_admit_shown].

   The second: at an exit, [exits_shown] gives a use and a valuation
   that starts under the environment of the use and keeps what the
   place knew; the variables of the place bind what may occur in
   terms under the environment of the place; [source_shown] gives
   the target at that valuation with the parameters bound; what the
   place knew is kept there ([within_extended]); [entry_good] gives
   the property, the world of the exit being in range
   ([exit_in_range]). The third: a handler that has an environment,
   by the second, from the body (no variable bound) and from each
   handler that has an environment (its parameters bound); a handler
   that has none, by the landed [exits_admit_outside_none].

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in
   Rocq. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRangeSpec
  FlambdaApplyProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelEntriesSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsProofs.
Import ListNotations.

Theorem entry_good_always : entry_good_always_statement.
Proof.
  intros params uses target use statics valuation valuation' vs _ _ _ _ _ _ _.
  exact I.
Qed.

Theorem exits_admit_outside_shown : exits_admit_outside_shown_statement.
Proof.
  intros good tenv tenv_from bound e k params metadata uses target Hwf Hbound
    Hparams Hscope Hsource Hentry Hshown def_vars bound_values vars statics hp
    rd w handler_vars valuation Hbv Hstart Hclosed Hrange Hexit Hk Hkinds
    Hsubkinds Hbind.
  (* A use, and a valuation that keeps what the place knew. *)
  destruct (Hshown def_vars vars statics hp rd w valuation Hstart Hclosed
              Hrange Hexit Hk Hkinds Hsubkinds)
    as (use & vars_use & valuation_u & Hin & Hstart_u & _ & _).
  destruct Hstart_u as (_ & Hsat_u & _ & Hgood_u & Hsat_t & Hagrees_t).
  destruct Hstart as (Hbound_from & _).
  (* The variables of the place bind what may occur in terms under
     its environment. *)
  assert (Hbound_def : bound_in_terms tenv def_vars).
  { intros x Hx. destruct (Hbound_from x (Hscope x Hx)) as [v Hv].
    exists v. rewrite <- Hv. symmetry.
    apply
      (FlambdaModelExitsProofs.bind_params_lookup_other bound bound_values
         def_vars vars x Hbv).
    intro Hxin. pose proof (Hbound x Hxin) as Hf.
    rewrite (FlambdaModelExitsProofs.in_scope_known tenv x Hx) in Hf.
    discriminate Hf. }
  (* The valuation of the use with the parameters bound. *)
  destruct (bind_params_some params (exit_values w) valuation_u)
    as [valuation' Hbind'].
  { symmetry.
    exact
      (bind_params_length params (exit_values w) def_vars handler_vars Hbind).
  }
  destruct (Hsource (exit_statics w) def_vars valuation_u (exit_values w)
              handler_vars valuation' Hbound_def Hsat_t Hagrees_t Hkinds
              Hsubkinds Hbind Hbind')
    as (Hsat' & Hbound' & Hagrees').
  destruct (FlambdaModelExitsProofs.exit_in_range e vars statics hp rd w
              Hrange Hexit)
    as (Hvs & Hstatics & _).
  exists valuation'.
  split; [exact Hbound' | split; [exact Hsat' | split; [exact Hagrees' | ]]].
  (* What the place knew is kept: the parameters are not known to its
     environment. *)
  apply
    (FlambdaModelExitsProofs.within_extended (fun _ _ _ => True) good tenv
       def_vars tenv target (exit_statics w) valuation_u valuation' Hwf
       (fun x Hx => Hx)).
  - intros x Hx.
    apply
      (FlambdaModelExitsProofs.bind_params_lookup_other params (exit_values w)
         valuation_u valuation' x Hbind').
    intro Hxin. rewrite (Hparams x Hxin) in Hx. discriminate Hx.
  - exact (conj I (conj Hsat_t Hagrees_t)).
  - exact
      (Hentry use (exit_statics w) valuation_u valuation' (exit_values w) Hin
         Hsat_u Hgood_u Hstatics Hvs Hbind' Hsat').
Qed.

Theorem entries_admit_shown : entries_admit_shown_statement.
Proof.
  intros good tenv target handlers body uses_of_body uses_of_handler Hwf Hh
    Hbody Hhandlers Hnone k params metadata handler Hlk.
  destruct (target k) as [target_env | ] eqn:Et.
  - (* A handler that has an environment. *)
    destruct (Hh k params metadata handler target_env Hlk Et)
      as (Hfresh & Hsc & Hsrc & Heg_b & Heg_h).
    split.
    + exact
        (exits_admit_outside_shown good tenv tenv [] body k params metadata
           (uses_of_body k) target_env Hwf
           (fun x Hx => False_ind _ Hx) Hfresh (fun x Hx => Hx) Hsrc Heg_b
           (fun def_vars => Hbody k params metadata handler def_vars Hlk)).
    + intros k_from params_from metadata_from handler_from target_from Hlf
        Etf.
      destruct (Hh k_from params_from metadata_from handler_from target_from
                  Hlf Etf)
        as (Hfresh_f & Hsc_f & _).
      exact
        (exits_admit_outside_shown good tenv target_from params_from
           handler_from k params metadata (uses_of_handler k_from k)
           target_env Hwf Hfresh_f Hfresh Hsc_f Hsrc (Heg_h k_from)
           (fun def_vars =>
              Hhandlers k_from params_from metadata_from handler_from
                target_from k params metadata handler def_vars Hlf Etf Hlk)).
  - (* A handler that has none: no use, so no entry. *)
    destruct (Hnone k params metadata handler Hlk Et) as [Hb Hhn].
    split.
    + apply FlambdaModelExitsProofs.exits_admit_outside_none.
      intro def_vars. rewrite <- Hb.
      exact (Hbody k params metadata handler def_vars Hlk).
    + intros k_from params_from metadata_from handler_from target_from Hlf
        Etf.
      apply FlambdaModelExitsProofs.exits_admit_outside_none.
      intro def_vars.
      rewrite <- (Hhn k_from params_from metadata_from handler_from
                    target_from Hlf Etf).
      exact
        (Hhandlers k_from params_from metadata_from handler_from target_from
           k params metadata handler def_vars Hlf Etf Hlk).
Qed.
