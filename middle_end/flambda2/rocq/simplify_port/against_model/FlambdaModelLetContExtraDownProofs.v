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

(* THE ORIGIN OF THIS FILE. The proofs of the two rules are the
   proofs of [let_cont_exits_shown] and [let_cont_rec_exits_shown] of
   the same writer's FlambdaModelExitsProofs.v, written again for
   entries that bind extra parameters: [group_masked_exits_covered]
   is [group_exits_covered] of that file, with [entered_masked] and
   its lemmas of FlambdaModelLetContExtraMaskedProofs.v (of the same
   writer) in the place of [entered] and its lemmas. [exit_covered]
   and what a [Let_cont] does when it is run ([let_cont_alone],
   [let_cont_recursive_alone]) are that file's and are applied as
   they are. Lemmas of the model are applied by name and not
   followed. No file of the compiler was read for this file. *)

(* The proofs of the statements of FlambdaModelLetContExtraDownSpec.v.
   Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsProofs FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaRunUnderProofs FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaUnusedParamsProofs FlambdaWellFormedSpec FlambdaRangeSpec
  FlambdaRangeProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraProofs
  FlambdaModelLetContExtraMaskedSpec FlambdaModelLetContExtraMaskedProofs
  FlambdaModelLetContExtraDownSpec.
Import ListNotations.

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

Theorem let_cont_masked_exits_shown : let_cont_masked_exits_shown_statement.
Proof.
  intros good tenv target k k0 params metadata metadata0 handler extra passes
    body uses_body uses_handler Hcode Hadmit Hbody Hhandler vars statics hp
    rd w0 valuation Hstart Hstatics Hrange HP Hk0 Hkinds0 Hsubkinds0.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
  { exfalso.
    pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
    discriminate Heq. }
  destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hnek].
  - (* The body left by [k], and the handler by [k0]. *)
    apply (Pk w Hw Hk (Leaves w0)) in HP.
    destruct (handler_start params metadata vars w) as [hv | ] eqn:Hstart_h;
      [ | discriminate HP ].
    destruct (handler_start_some params metadata vars w hv Hstart_h)
      as (Hkinds & Hsubkinds & Hbind).
    destruct
      (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange_body
         Hw Hk Hkinds Hsubkinds Hbind)
      as [[extras Hpasses] Hall].
    destruct (Hall extras Hpasses)
      as (Hextras_range & all_vars & valuation' & Hbind_all & Hstart'
          & Hreads).
    destruct
      (let_cont_handler_in_range k params metadata handler body vars statics
         hp rd w hv Hrange Hw Hbind)
      as (Hnumbers & Hhv & Hstatics_w & Hheap_w).
    (* The handler of the term ends from the variables with the extra
       parameters bound as it does without them. *)
    assert
      (HP' :
        exits_world
          (alone handler all_vars (exit_statics w) (exit_heap w)
             (exit_reads w))
          w0).
    { apply
        (agree_ends handler all_vars hv (exit_statics w) (exit_heap w)
           (exit_reads w) (Leaves w0) Hreads).
      exact HP. }
    destruct
      (Hhandler all_vars (exit_statics w) (exit_heap w) (exit_reads w) w0
         valuation' Hstart'
         (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw)
         (conj Hnumbers
            (conj
               (bind_params_in_range extra extras hv all_vars Hextras_range
                  Hhv Hbind_all)
               (conj Hstatics_w Hheap_w)))
         HP' Hk0 Hkinds0 Hsubkinds0)
      as (use & vars_use & valuation'' & Hin & Huse & Hargs).
    exists use, vars_use, valuation''.
    split; [ apply in_or_app; right; exact Hin | split; assumption ].
  - (* The body left by [k0]. *)
    apply (Pother w Hw Hnek (Leaves w0)) in HP. injection HP as ->.
    destruct
      (Hbody vars statics hp rd w valuation Hstart Hstatics Hrange_body Hw
         Hk0 Hkinds0 Hsubkinds0)
      as (use & vars_use & valuation' & Hin & Huse & Hargs).
    exists use, vars_use, valuation'.
    split; [ apply in_or_app; left; exact Hin | split; assumption ].
Qed.

Theorem exits_admit_masked_plain : exits_admit_masked_plain_statement.
Proof.
  intros good good' tenv e k params metadata handler target Hadmit vars
    statics hp rd w handler_vars valuation Hstart Hstatics Hrange Hw Hk Hkinds
    Hsubkinds Hbind.
  destruct
    (Hadmit vars statics hp rd w handler_vars valuation Hstart Hstatics Hrange
       Hw Hk Hkinds Hsubkinds Hbind)
    as [valuation' Hstart'].
  split; [ exists []; reflexivity | ].
  intros extras ->. split; [ reflexivity | ].
  exists handler_vars, valuation'. split; [ reflexivity | ].
  split; [ exact Hstart' | ].
  intros y _. reflexivity.
Qed.

Theorem exits_admit_masked_of_extra : exits_admit_masked_of_extra_statement.
Proof.
  intros good good' tenv e k params metadata handler extra passes target
    Hfresh Hadmit vars statics hp rd w handler_vars valuation Hstart Hstatics
    Hrange Hw Hk Hkinds Hsubkinds Hbind.
  destruct
    (Hadmit vars statics hp rd w handler_vars valuation Hstart Hstatics Hrange
       Hw Hk Hkinds Hsubkinds Hbind)
    as [Hsome Hall].
  split; [ exact Hsome | ].
  intros extras Hpasses.
  destruct (Hall extras Hpasses)
    as (Hextras_range & all_vars & valuation' & Hbind_all & Hstart').
  split; [ exact Hextras_range | ].
  exists all_vars, valuation'. split; [ exact Hbind_all | ].
  split; [ exact Hstart' | ].
  exact
    (handler_reads_same_new extra extras handler handler_vars all_vars Hfresh
       Hbind_all).
Qed.

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

(* THE WAY DOWN, after an exit from which the group goes on: an exit
   of the group is one of the uses, if the exit of the body or of the
   handler that it is, is. The handler is run by the machine with its
   own parameters bound; it ends in the same way with its extra
   parameters bound to some values that may be passed, and that run
   is one that the judgement of the handler counts. *)
Lemma group_masked_exits_covered
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> env -> exit_world -> list value -> Prop)
    (k0 : continuation) (metadata0 : handler_metadata)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (uses : list (Typing_env.t * list simple)) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  entries_admit_masked good tenv target extra_at passes_at handlers body ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr) (target_env : Typing_env.t),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k = Some target_env ->
    ∀ def_vars : env,
      exits_shown (within good tenv def_vars) target_env handler k0 metadata0
        uses) ->
  ∀ (w : exit_world) (o : ending),
    group_ends handlers def_vars w o ->
    ∀ (w0 : exit_world) (from_vars : env),
      o = Leaves w0 ->
      entered_masked good tenv target extra_at passes_at handlers def_vars
        from_vars w ->
      exit_covered good k0 metadata0 uses w ->
      exit_covered good k0 metadata0 uses w0.
Proof.
  intros Hclosed Hnumbers Hvars Hentries Hshown w o Hgroup.
  induction Hgroup
    as [w Hlookup | w params metadata handler Hlookup Hstart
        | w params metadata handler hv Hlookup Hstart Hwrong
        | w w1 params metadata handler hv o Hlookup Hstart Hw1 Hgroup1 IH];
    intros w0 from_vars Heq Hentered Hcovered.
  - injection Heq as <-. exact Hcovered.
  - discriminate Heq.
  - discriminate Heq.
  - pose proof Hentered
      as (Hstatics_w & Hvalues & Hstatics_range & Hheap & Hstarts).
    destruct (Hstarts params metadata handler hv Hlookup Hstart)
      as (target_env & Htarget & [extras Hpasses] & Hall).
    destruct (Hall extras Hpasses)
      as (Hextras_range & all_vars & valuation & Hbind_all & Hstart_h
          & Hreads).
    destruct (handler_start_some params metadata def_vars w hv Hstart)
      as (_ & _ & Hbind).
    assert (Hrange_h : start_in_range handler all_vars (exit_statics w)
                         (exit_heap w)).
    { split;
        [ exact (lookup_forallb handler_numbers_in_range _ _ handlers Hnumbers
                   Hlookup) | ].
      split; [ | split; [ exact Hstatics_range | exact Hheap ] ].
      apply
        (bind_params_in_range (extra_at (exit_cont w)) extras hv all_vars
           Hextras_range);
        [ | exact Hbind_all ].
      exact (bind_params_in_range params (exit_values w) def_vars hv Hvalues
               Hvars Hbind). }
    assert
      (Hw1' :
        exits_world
          (alone handler all_vars (exit_statics w) (exit_heap w)
             (exit_reads w))
          w1).
    { apply
        (agree_ends handler all_vars hv (exit_statics w) (exit_heap w)
           (exit_reads w) (Leaves w1) Hreads).
      exact Hw1. }
    apply (IH w0 all_vars Heq).
    + exact
        (entered_masked_next good tenv target extra_at passes_at handlers body
           def_vars from_vars w params metadata handler hv extras all_vars w1
           Hentries Hclosed Hnumbers Hvars Hentered Hlookup Hstart Hpasses
           Hbind_all Hw1).
    + intros Hk0 Hkinds0 Hsubkinds0.
      destruct
        (Hshown (exit_cont w) params metadata handler target_env Hlookup
           Htarget def_vars all_vars (exit_statics w) (exit_heap w)
           (exit_reads w) w1 valuation Hstart_h Hstatics_w Hrange_h Hw1' Hk0
           Hkinds0 Hsubkinds0)
        as (use & vars_use & valuation' & Hin & Hstart_use & Hrest).
      exists use, vars_use, valuation'. split; [ exact Hin | ].
      split; [ | exact Hrest ].
      exact (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_use).
Qed.

Theorem let_cont_rec_masked_shown : let_cont_rec_masked_shown_statement.
Proof.
  intros good tenv target extra_at passes_at k0 metadata0 handlers body uses
    Hcode Hentries Hshown_body Hshown_handlers vars statics hp rd w0 valuation
    Hstart Hstatics Hrange Hw0 Hk0 Hkinds0 Hsubkinds0.
  destruct (handlers_bind_statics handlers) eqn:Hbinds.
  { exfalso.
    pose proof
      (ends_unique _ (Leaves w0) Fails Hw0
         (let_cont_recursive_statics_wrong handlers body vars statics hp rd
            Hbinds))
      as H.
    discriminate H. }
  destruct
    (proj1
       (let_cont_recursive_alone handlers body vars statics hp rd Hcode
          Hstatics Hbinds (Leaves w0))
       Hw0)
    as [[_ Heq] | (w & Hw & Hgroup)]; [ discriminate Heq | ].
  simpl in Hcode. apply andb_true_iff in Hcode.
  destruct Hcode as [Hclosed Hbody_closed].
  destruct Hrange as (He & Hvars & Hstatics_range & Hheap). simpl in He.
  apply andb_true_iff in He. destruct He as [Hnumbers Hbody_numbers].
  pose proof
    (conj Hbody_numbers (conj Hvars (conj Hstatics_range Hheap)))
    as Hrange_body.
  exact
    (group_masked_exits_covered good tenv target extra_at passes_at k0
       metadata0 handlers body uses vars Hclosed Hnumbers Hvars Hentries
       Hshown_handlers w (Leaves w0) Hgroup w0 vars eq_refl
       (entered_masked_body good tenv target extra_at passes_at handlers body
          vars statics hp rd valuation w Hentries Hbody_closed Hstart Hstatics
          Hrange_body Hw)
       (Hshown_body vars statics hp rd w valuation Hstart Hstatics Hrange_body
          Hw)
       Hk0 Hkinds0 Hsubkinds0).
Qed.

(* The premise of the first form, of a handler defined outside the
   term, gives the premise here. *)
Lemma outside_masked_of_extra
    (good : env -> Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (bound : list variable) (e : expr)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler : expr) (extra : list variable)
    (passes : exit_world -> list value -> Prop)
    (target : option Typing_env.t) :
  (∀ z : variable, z ∈ extra -> ~ var_free_in_expr z handler) ->
  exits_admit_extra_outside good tenv bound e k params metadata extra passes
    target ->
  exits_admit_masked_outside good tenv bound e k params metadata handler extra
    (fun _ : env => passes) target.
Proof.
  intros Hfresh Hadmit def_vars bound_values vars statics hp rd w handler_vars
    valuation Hbound Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds Hbind.
  pose proof
    (Hadmit def_vars bound_values vars statics hp rd w handler_vars valuation
       Hbound Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds Hbind)
    as H.
  revert H. destruct target as [target_env | ]; [ | intros [] ].
  intros [Hsome Hall]. split; [ exact Hsome | ].
  intros extras Hpasses.
  destruct (Hall extras Hpasses)
    as (Hextras_range & all_vars & valuation' & Hbind_all & Hstart').
  split; [ exact Hextras_range | ].
  exists all_vars, valuation'. split; [ exact Hbind_all | ].
  split; [ exact Hstart' | ].
  exact
    (handler_reads_same_new extra extras handler handler_vars all_vars Hfresh
       Hbind_all).
Qed.

Theorem entries_admit_masked_of_extra : entries_admit_masked_of_extra_statement.
Proof.
  intros good tenv target extra_at passes_at handlers body Hfresh Hentries k
    params metadata handler Hlookup.
  destruct (Hentries k params metadata handler Hlookup) as [Hbody Hfrom].
  assert
    (Hnew : ∀ z : variable, z ∈ extra_at k -> ~ var_free_in_expr z handler).
  { intros z Hz. exact (Hfresh k params metadata handler z Hlookup Hz). }
  split.
  - exact
      (outside_masked_of_extra (within good tenv) tenv [] body k params
         metadata handler (extra_at k) (passes_at k) (target k) Hnew Hbody).
  - intros k_from params_from metadata_from handler_from target_from
      Hlookup_from Htarget_from.
    exact
      (outside_masked_of_extra (within good tenv) target_from
         (params_from ++ extra_at k_from) handler_from k params metadata
         handler (extra_at k) (passes_at k) (target k) Hnew
         (Hfrom k_from params_from metadata_from handler_from target_from
            Hlookup_from Htarget_from)).
Qed.
