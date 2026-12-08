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

(* THE ORIGIN OF THIS FILE. The proofs go as the proofs of
   FlambdaModelExitsProofs.v of this folder go, and apply its lemmas by
   name: the proof of [let_cont_extra_rebuilt] is the proof of
   [let_cont_kept_rebuilt] of that file written again for a rebuilt
   handler that has extra parameters; [entered_extra] and the lemmas
   on it, [group_extra_ends], [group_extra_progress] and the proof of
   [let_cont_rec_extra_rebuilt] are [entered] and its lemmas,
   [group_rebuilt_ends], [group_rebuilt_progress] and the proof of
   [let_cont_rec_rebuilt] of that file, so written again. What a
   [Let_cont] does when it is run ([let_cont_alone], [group_ends],
   [let_cont_recursive_alone]) is that file's and is applied as it
   is. Lemmas of the model are applied by name and not followed,
   among them [bind_params_masked] and [eval_simples_masked] of
   rewrites/params/FlambdaUnusedParamsProofs.v, [bind_params_in_range]
   of wellformed/FlambdaRangeProofs.v, [kinds_eqb_eq] of
   semantics/FlambdaSemanticsLawsProofs.v and [lookup_none_among] of
   semantics/FlambdaRunUnderProofs.v, files of this project. The
   lemmas on [at_places] and on the variables that a list of
   parameters binds ([pushed]) are written for this file. No file of
   the compiler was read for this file. *)

(* The proofs of the statements of FlambdaModelLetContExtraSpec.v.
   Nothing here needs review. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaRunUnderProofs FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaUnusedParamsProofs FlambdaWellFormedSpec FlambdaRangeSpec
  FlambdaRangeProofs.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec.
Import ListNotations.

(* ======================================================================== *)
(* The variables that a list of parameters binds                            *)
(* ======================================================================== *)

(* What [bind_params] makes, where it makes something. *)
Fixpoint pushed (xs : list variable) (vs : list value) (vars : env) : env :=
  match xs, vs with
  | x :: xs, v :: vs => pushed xs vs ((x, v) :: vars)
  | _, _ => vars
  end.

Lemma bind_params_pushed (xs : list variable) :
  ∀ (vs : list value) (vars hv : env),
    bind_params xs vs vars = Some hv ->
    hv = pushed xs vs vars ∧ length xs = length vs.
Proof.
  induction xs as [ | x xs IH]; intros [ | v vs] vars hv; simpl;
    try discriminate.
  - intros [= <-]. split; reflexivity.
  - intros Hbind. destruct (IH vs _ hv Hbind) as [-> Hlength].
    split; [ reflexivity | f_equal; exact Hlength ].
Qed.

Lemma pushed_bind_params (xs : list variable) :
  ∀ (vs : list value) (vars : env),
    length xs = length vs ->
    bind_params xs vs vars = Some (pushed xs vs vars).
Proof.
  induction xs as [ | x xs IH]; intros [ | v vs] vars; simpl;
    try discriminate.
  - reflexivity.
  - intros [= Hlength]. exact (IH vs _ Hlength).
Qed.

Lemma bind_params_app (params : list variable) :
  ∀ (vs : list value) (extra : list variable) (extras : list value)
    (vars hv all_vars : env),
    bind_params params vs vars = Some hv ->
    bind_params extra extras hv = Some all_vars ->
    bind_params (params ++ extra) (vs ++ extras) vars = Some all_vars.
Proof.
  induction params as [ | x params IH];
    intros [ | v vs] extra extras vars hv all_vars; simpl; try discriminate.
  - intros [= <-] Hextra. exact Hextra.
  - intros Hbind Hextra. exact (IH vs extra extras _ hv all_vars Hbind Hextra).
Qed.

(* Two environments that have the same value for a variable have the
   same for it with the same parameters bound. *)
Lemma lookup_pushed_same (y : variable) (xs : list variable) :
  ∀ (vs : list value) (vars vars' : env),
    lookup y vars = lookup y vars' ->
    lookup y (pushed xs vs vars) = lookup y (pushed xs vs vars').
Proof.
  induction xs as [ | x xs IH]; intros [ | v vs] vars vars' Hsame; simpl;
    try exact Hsame.
  apply IH. simpl. destruct (Pos.eqb y x); [ reflexivity | exact Hsame ].
Qed.

(* A variable that is not among the parameters keeps its value. *)
Lemma lookup_pushed_other (y : variable) (xs : list variable) :
  ∀ (vs : list value) (vars : env),
    y ∉ xs -> lookup y (pushed xs vs vars) = lookup y vars.
Proof.
  induction xs as [ | x xs IH]; intros [ | v vs] vars Hnot; simpl;
    try reflexivity.
  rewrite (IH vs _ (fun Hin => Hnot (or_intror Hin))). simpl.
  destruct (Pos.eqb_spec y x) as [-> | _]; [ | reflexivity ].
  exfalso. apply Hnot. left. reflexivity.
Qed.

(* A binding of a variable that is not among the parameters may be
   made after they are bound, or before. *)
Lemma lookup_pushed_moved (y z : variable) (e : value) (xs : list variable) :
  ∀ (vs : list value) (vars : env),
    z ∉ xs ->
    lookup y (pushed xs vs ((z, e) :: vars))
    = lookup y ((z, e) :: pushed xs vs vars).
Proof.
  induction xs as [ | x xs IH]; intros [ | v vs] vars Hnot; simpl;
    try reflexivity.
  rewrite
    (lookup_pushed_same y xs vs ((x, v) :: (z, e) :: vars)
       ((z, e) :: (x, v) :: vars)).
  - exact (IH vs ((x, v) :: vars) (fun Hin => Hnot (or_intror Hin))).
  - simpl. destruct (Pos.eqb_spec y x) as [-> | _]; [ | reflexivity ].
    destruct (Pos.eqb_spec x z) as [-> | _]; [ | reflexivity ].
    exfalso. apply Hnot. left. reflexivity.
Qed.

(* ======================================================================== *)
(* The places of the parameters that stay and of the extra ones             *)
(* ======================================================================== *)

Lemma at_places_length {A B : Type} (places : list bool) :
  ∀ (kept : list A) (kept' : list B) (extras : list A) (extras' : list B),
    length kept = length kept' ->
    length extras = length extras' ->
    length (at_places places kept extras)
    = length (at_places places kept' extras').
Proof.
  induction places as [ | [ | ] places IH];
    intros kept kept' extras extras' Hkept Hextras; simpl.
  - reflexivity.
  - destruct kept as [ | a kept], kept' as [ | b kept']; simpl in Hkept;
      try discriminate Hkept; [ reflexivity | ].
    simpl. f_equal. injection Hkept as Hkept.
    exact (IH kept kept' extras extras' Hkept Hextras).
  - destruct extras as [ | a extras], extras' as [ | b extras'];
      simpl in Hextras; try discriminate Hextras; [ reflexivity | ].
    simpl. f_equal. injection Hextras as Hextras.
    exact (IH kept kept' extras extras' Hkept Hextras).
Qed.

(* The values of [Simple]s at their places. *)
Lemma eval_simples_at_places (vars : env) (places : list bool) :
  ∀ (kept extra_args : list simple) (kept_values extras : list value),
    eval_simples vars kept = Some kept_values ->
    eval_simples vars extra_args = Some extras ->
    eval_simples vars (at_places places kept extra_args)
    = Some (at_places places kept_values extras).
Proof.
  induction places as [ | [ | ] places IH];
    intros kept extra_args kept_values extras Hkept Hextras; simpl.
  - reflexivity.
  - destruct kept as [ | s kept]; simpl in Hkept.
    + injection Hkept as <-. reflexivity.
    + destruct (eval_simple vars s) as [v | ] eqn:Hs; [ | discriminate Hkept ].
      destruct (eval_simples vars kept) as [rest | ] eqn:Hrest;
        [ | discriminate Hkept ].
      simpl in Hkept. injection Hkept as <-. simpl.
      rewrite Hs, (IH kept extra_args rest extras Hrest Hextras). reflexivity.
  - destruct extra_args as [ | s extra_args]; simpl in Hextras.
    + injection Hextras as <-. reflexivity.
    + destruct (eval_simple vars s) as [v | ] eqn:Hs;
        [ | discriminate Hextras ].
      destruct (eval_simples vars extra_args) as [rest | ] eqn:Hrest;
        [ | discriminate Hextras ].
      simpl in Hextras. injection Hextras as <-. simpl.
      rewrite Hs, (IH kept extra_args kept_values rest Hkept Hrest).
      reflexivity.
Qed.

(* The parameters that stay and the extra ones, bound at their places,
   give every variable the value that it has where those that stay
   are bound first and the extra ones after them. *)
Lemma lookup_pushed_at_places (y : variable) (places : list bool) :
  ∀ (kept : list variable) (kept_values : list value)
    (extra : list variable) (extras : list value) (vars : env),
    places_fit places (length kept) (length extra) ->
    length kept = length kept_values ->
    length extra = length extras ->
    (∀ z : variable, z ∈ extra -> z ∉ kept) ->
    lookup y
      (pushed (at_places places kept extra)
         (at_places places kept_values extras) vars)
    = lookup y (pushed extra extras (pushed kept kept_values vars)).
Proof.
  induction places as [ | [ | ] places IH];
    intros kept kept_values extra extras vars [Hfit_kept Hfit_extra] Hkept
      Hextra Hapart; simpl in Hfit_kept, Hfit_extra.
  - destruct kept; [ | discriminate Hfit_kept ].
    destruct extra; [ | discriminate Hfit_extra ].
    destruct kept_values; [ | discriminate Hkept ].
    destruct extras; [ | discriminate Hextra ].
    reflexivity.
  - destruct kept as [ | a kept]; [ discriminate Hfit_kept | ].
    destruct kept_values as [ | v kept_values]; [ discriminate Hkept | ].
    simpl. injection Hfit_kept as Hfit_kept. injection Hkept as Hkept.
    apply (IH kept kept_values extra extras ((a, v) :: vars));
      [ split; assumption | exact Hkept | exact Hextra | ].
    intros z Hz Hin. exact (Hapart z Hz (or_intror Hin)).
  - destruct extra as [ | z extra]; [ discriminate Hfit_extra | ].
    destruct extras as [ | e extras]; [ discriminate Hextra | ].
    simpl. injection Hfit_extra as Hfit_extra. injection Hextra as Hextra.
    rewrite (IH kept kept_values extra extras ((z, e) :: vars));
      [ | split; assumption | exact Hkept | exact Hextra
        | intros z' Hz'; exact (Hapart z' (or_intror Hz')) ].
    apply lookup_pushed_same. apply lookup_pushed_moved.
    exact (Hapart z (or_introl eq_refl)).
Qed.

(* What a mask keeps is among what it is given. *)
Lemma keep_all_or_in {A : Type} (mask : option (list bool)) (l : list A)
    (a : A) :
  a ∈ keep_all_or mask l -> a ∈ l.
Proof.
  destruct mask as [mask | ]; simpl; [ | intros Hin; exact Hin ].
  revert l. induction mask as [ | used mask IH]; intros [ | b l]; simpl;
    try (intros []).
  - destruct used; intros [].
  - destruct used.
    + intros [<- | Hin]; [ left; reflexivity | right; exact (IH l Hin) ].
    + intros Hin. right. exact (IH l Hin).
Qed.

(* Where the handler with all its parameters starts, and the extra
   parameters are bound over its variables to values that the rebuilt
   handler accepts at their places: the rebuilt handler starts; the
   variables with all bound are those of the handler for what the
   handler uses, and those of the rebuilt handler for what the
   rebuilt handler uses. *)
Lemma handler_start_at_places (mask : option (list bool))
    (places : list bool) (params extra : list variable)
    (metadata metadata' : handler_metadata) (handler handler' : expr)
    (vars : env) (w : exit_world) (extras : list value) (hv all_vars : env) :
  mask_fits mask params handler' ->
  places_fit places (length (keep_all_or mask params)) (length extra) ->
  (∀ z : variable, z ∈ extra -> z ∉ params ∧ ~ var_free_in_expr z handler) ->
  handler_start params metadata vars w = Some hv ->
  bind_params extra extras hv = Some all_vars ->
  accepts metadata' (world_at_places mask places extras w) ->
  ∃ hv' : env,
    handler_start (at_places places (keep_all_or mask params) extra) metadata'
      vars (world_at_places mask places extras w)
    = Some hv'
    ∧ (∀ y : variable,
        var_free_in_expr y handler -> lookup y all_vars = lookup y hv)
    ∧ (∀ y : variable,
        var_free_in_expr y handler' -> lookup y all_vars = lookup y hv').
Proof.
  intros Hfits Hplaces Hfresh Hstart Hextra Haccepts.
  destruct (handler_start_some params metadata vars w hv Hstart)
    as (_ & _ & Hbind).
  destruct
    (bind_params_masked mask params metadata' handler' (exit_values w) vars
       vars hv Hfits Hbind (fun _ _ => eq_refl))
    as (hk & Hbind_kept & Hagree).
  destruct (bind_params_pushed _ _ vars hk Hbind_kept) as [-> Hlength_kept].
  destruct (bind_params_pushed extra extras hv all_vars Hextra)
    as [-> Hlength_extra].
  unfold accepts in Haccepts.
  cbn [world_at_places world_with exit_values exit_statics] in Haccepts.
  destruct Haccepts as [Hkinds Hsubkinds].
  exists
    (pushed (at_places places (keep_all_or mask params) extra)
       (at_places places (keep_all_or mask (exit_values w)) extras) vars).
  split; [ | split ].
  - unfold handler_start.
    cbn [world_at_places world_with exit_values exit_statics].
    rewrite (proj2 (kinds_eqb_eq _ _) Hkinds), Hsubkinds. simpl.
    apply pushed_bind_params.
    exact (at_places_length places _ _ _ _ Hlength_kept Hlength_extra).
  - intros y Hy. apply lookup_pushed_other. intros Hin.
    exact (proj2 (Hfresh y Hin) Hy).
  - intros y Hy.
    rewrite
      (lookup_pushed_at_places y places (keep_all_or mask params)
         (keep_all_or mask (exit_values w)) extra extras vars Hplaces
         Hlength_kept Hlength_extra).
    + apply lookup_pushed_same. exact (Hagree y Hy).
    + intros z Hz Hin.
      exact (proj1 (Hfresh z Hz) (keep_all_or_in mask params z Hin)).
Qed.

(* ======================================================================== *)
(* A [Let] of a new variable before a rebuilt term                          *)
(* ======================================================================== *)

Theorem let_new_rebuilt : let_new_rebuilt_statement.
Proof.
  intros good good' tenv tenv' after x kind d e e' Hfresh Hvalue Hstarts
    Hstable Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange.
  destruct Hrange as (Hnumbers & Hvars & Hstatics_range & Hheap).
  destruct
    (Hvalue statics hp rd vars valuation Hstart Hstatics Hvars Hstatics_range
       Hheap)
    as (v & Hexec & Hkind & Hv).
  destruct
    (Hstarts statics hp hp rd rd vars valuation v Hstart
       (conj Hvars (conj Hstatics_range (conj Hheap (conj Hv Hheap)))) Hexec
       Hkind)
    as [valuation' Hstart'].
  assert (Hrange' : start_in_range e ((x, v) :: vars) statics hp).
  { split; [ exact Hnumbers | ]. split; [ | split; assumption ].
    intros y u [[= <- <-] | Hin]; [ exact Hv | exact (Hvars y u Hin) ]. }
  destruct
    (Hrebuilt ((x, v) :: vars) statics hp rd valuation' Hstart' Hstatics
       Hrange')
    as [Hprogress Hends].
  assert
    (Hsource :
      ∀ o : ending,
        ends (alone e vars statics hp rd) o
        <-> ends (alone e ((x, v) :: vars) statics hp rd) o).
  { intros o. apply agree_ends. intros y Hy. simpl.
    destruct (Pos.eqb_spec y x) as [-> | _]; [ | reflexivity ].
    contradiction (Hfresh Hy). }
  assert
    (Htarget :
      ∀ o : ending,
        ends (alone (Let x kind d e') vars statics hp rd) o
        <-> ends (alone e' ((x, v) :: vars) statics hp rd) o).
  { intros o. rewrite (let_alone x kind d e' vars statics hp rd o), Hexec.
    rewrite Hkind, kind_eqb_refl. reflexivity. }
  assert
    (Hafter :
      ∀ (w : exit_world) (o : ending),
        after ((x, v) :: vars) w o <-> after vars w o).
  { intros w o. exact (Hstable vars ((x, v) :: vars) [v] eq_refl w o). }
  split.
  - intros w Hw [o Ho] Hnot. apply (Hsource (Leaves w)) in Hw.
    destruct (Hprogress w Hw) as [o' Ho'].
    { exists o. apply (Hafter w o). exact Ho. }
    { intros Hfails. apply Hnot. apply (Hafter w Fails). exact Hfails. }
    exists o'. apply (Htarget o'). exact Ho'.
  - intros o Ho. apply (Htarget o) in Ho.
    destruct (Hends o Ho) as [Hwrong | (w & Hw & Hanswer)].
    + left. apply (Hsource Fails). exact Hwrong.
    + right. exists w.
      split; [ apply (Hsource (Leaves w)); exact Hw | ].
      apply (Hafter w o). exact Hanswer.
Qed.

(* ======================================================================== *)
(* A [Let_cont] that is not recursive                                       *)
(* ======================================================================== *)

Lemma extra_at_k (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers)
    (vars : env) (w : exit_world) (o : ending) :
  exit_cont w = k ->
  answers_extra_at k metadata mask places passes after vars w o
  <-> (accepts metadata w ->
       ∃ extras : list value,
         passes w extras ∧ o = Leaves (world_at_places mask places extras w)).
Proof.
  intros Hk. unfold answers_extra_at. rewrite Hk, Pos.eqb_refl. reflexivity.
Qed.

Lemma extra_at_other (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : exit_world -> list value -> Prop) (after : answers)
    (vars : env) (w : exit_world) (o : ending) :
  exit_cont w <> k ->
  answers_extra_at k metadata mask places passes after vars w o
  <-> after vars w o.
Proof.
  intros Hne. unfold answers_extra_at.
  rewrite (proj2 (Pos.eqb_neq _ _) Hne). reflexivity.
Qed.

Theorem extra_at_parts : extra_at_parts_statement.
Proof.
  intros k metadata mask places passes after vars w o. split.
  - exact (extra_at_k k metadata mask places passes after vars w o).
  - exact (extra_at_other k metadata mask places passes after vars w o).
Qed.

Theorem extra_at_avoid : extra_at_avoid_statement.
Proof.
  intros k k0 metadata mask places passes after Havoid vars w w' Hne Hafter
    Hk o.
  destruct (Pos.eq_dec (exit_cont w) k0) as [Hk0 | Hne0].
  - apply (extra_at_k k0 metadata mask places passes after vars w o Hk0).
    intros Haccepts.
    destruct
      (proj1 (extra_at_k k0 metadata mask places passes after vars w _ Hk0)
         Hafter Haccepts)
      as (extras & _ & Heq).
    injection Heq as ->. contradiction (Hne Hk).
  - apply (extra_at_other k0 metadata mask places passes after vars w o Hne0).
    apply (extra_at_other k0 metadata mask places passes after vars w _ Hne0)
      in Hafter.
    exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem extra_at_stable : extra_at_stable_statement.
Proof.
  intros params k metadata mask places passes after Hstable vars handler_vars
    vs Hbind w o.
  unfold answers_extra_at.
  destruct (Pos.eqb (exit_cont w) k); [ reflexivity | ].
  exact (Hstable vars handler_vars vs Hbind w o).
Qed.

Theorem extra_at_fail_any : extra_at_fail_any_statement.
Proof.
  intros k metadata mask places passes after Hfail vars w Hfails o.
  unfold answers_extra_at in Hfails |- *.
  destruct (Pos.eqb (exit_cont w) k).
  - intros Haccepts. destruct (Hfails Haccepts) as (extras & _ & Heq).
    discriminate Heq.
  - exact (Hfail vars w Hfails o).
Qed.

(* The application with the arguments at their places leaves with the
   values at their places. *)
Lemma apply_cont_at_places_alone (ac : apply_cont)
    (mask : option (list bool)) (places : list bool)
    (extra_args : list simple) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (vs extras : list value) (o : ending) :
  eval_simples vars (ac_args ac) = Some vs ->
  eval_simples vars extra_args = Some extras ->
  ends
    (alone
       (Apply_cont
          (Apply_cont_expr (ac_continuation ac)
             (at_places places (keep_all_or mask (ac_args ac)) extra_args)
             (ac_trap_action ac)))
       vars statics hp rd)
    o
  <-> o
      = Leaves
          (world_at_places mask places extras
             (Exit_world (ac_continuation ac) vs statics hp rd)).
Proof.
  intros Hargs Hextras.
  rewrite apply_cont_alone. cbn [ac_args ac_continuation].
  rewrite
    (eval_simples_at_places vars places (keep_all_or mask (ac_args ac))
       extra_args (keep_all_or mask vs) extras
       (eval_simples_masked mask (ac_args ac) vars vars vs Hargs
          (fun _ _ => eq_refl))
       Hextras).
  reflexivity.
Qed.

Theorem apply_cont_extra_at : apply_cont_extra_at_statement.
Proof.
  intros good tenv after metadata mask places passes ac extra_args Hextra vars
    statics hp rd valuation Hstart Hstatics Hrange.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  assert
    (Hat :
      ∀ o : ending,
        answers_extra_at (ac_continuation ac) metadata mask places passes
          after vars w o
        <-> (accepts metadata w ->
             ∃ extras : list value,
               passes w extras
               ∧ o = Leaves (world_at_places mask places extras w))).
  { intros o. apply extra_at_k. reflexivity. }
  split.
  - intros w0 Hw0 _ Hnot.
    rewrite (exits_world_unique _ _ _ Hw0 Hw) in Hnot.
    destruct (accepts_dec metadata w) as [Haccepts | Hrefuses].
    + destruct
        (Hextra statics hp rd vars valuation vs Hstart Hstatics Hrange Hargs
           Haccepts)
        as (extras & Hextras & _).
      exists (Leaves (world_at_places mask places extras w)).
      exact
        (proj2
           (apply_cont_at_places_alone ac mask places extra_args vars statics
              hp rd vs extras _ Hargs Hextras)
           eq_refl).
    + exfalso. apply Hnot. apply (Hat Fails). intros Haccepts.
      contradiction (Hrefuses Haccepts).
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply (Hat o). intros Haccepts.
    destruct
      (Hextra statics hp rd vars valuation vs Hstart Hstatics Hrange Hargs
         Haccepts)
      as (extras & Hextras & Hpasses).
    exists extras. split; [ exact Hpasses | ].
    exact
      (proj1
         (apply_cont_at_places_alone ac mask places extra_args vars statics hp
            rd vs extras o Hargs Hextras)
         Ho).
Qed.

(* The rule of a [Let_cont] that stays and whose handler loses
   parameters and gains extra ones. *)
Theorem let_cont_extra_rebuilt : let_cont_extra_rebuilt_statement.
Proof.
  intros good good' tenv target after k params metadata metadata' mask places
    extra passes handler handler' body body' Hcode Hcode' Havoid Hstable Hfits
    Hplaces Hfresh Haccepts' Hadmit Hbody Hhandler vars statics hp rd
    valuation Hstart Hstatics Hrange.
  pose proof
    (let_cont_body_in_range k params metadata handler body vars statics hp
       Hrange)
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  destruct
    (let_cont_alone k params metadata handler body vars statics hp rd Hcode
       Hstatics)
    as (Pwrong & Pended & Pk & Pother).
  destruct
    (let_cont_alone k (at_places places (keep_all_or mask params) extra)
       metadata' handler' body' vars statics hp rd Hcode' Hstatics)
    as (Pwrong' & Pended' & Pk' & Pother').
  assert (Hat_k :
    ∀ (w : exit_world) (o : ending),
      exit_cont w = k ->
      answers_extra_at k metadata mask places passes after vars w o
      <-> (accepts metadata w ->
           ∃ extras : list value,
             passes w extras
             ∧ o = Leaves (world_at_places mask places extras w))).
  { intros w o Hk.
    exact (extra_at_k k metadata mask places passes after vars w o Hk). }
  assert (Hat_other :
    ∀ (w : exit_world) (o : ending),
      exit_cont w <> k ->
      answers_extra_at k metadata mask places passes after vars w o
      <-> after vars w o).
  { intros w o Hne.
    exact (extra_at_other k metadata mask places passes after vars w o Hne). }
  (* What the entries premise gives at an exit of the body by [k],
     where the handler starts. *)
  assert (Hentry :
    ∀ (w : exit_world) (hv : env),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      handler_start params metadata vars w = Some hv ->
      (∃ extras : list value, passes w extras)
      ∧ ∀ extras : list value,
          passes w extras ->
          forallb value_in_range extras = true
          ∧ ∃ all_vars valuation' : env,
              bind_params extra extras hv = Some all_vars
              ∧ starts good' target (exit_statics w) all_vars valuation').
  { intros w hv Hw Hk Hhs.
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (Hkinds & Hsubkinds & Hbind).
    exact
      (Hadmit vars statics hp rd w hv valuation Hstart Hstatics Hrange_body Hw
         Hk Hkinds Hsubkinds Hbind). }
  (* Where the body leaves by [k] with values that the handler
     accepts, the rebuilt body leaves by [k] with the values at their
     places, for some values that may be passed. *)
  assert (Hpassed :
    ∀ (w : exit_world) (hv : env),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      handler_start params metadata vars w = Some hv ->
      ∃ extras : list value,
        passes w extras
        ∧ exits_world (alone body' vars statics hp rd)
            (world_at_places mask places extras w)).
  { intros w hv Hw Hk Hhs.
    pose proof (handler_start_accepts params metadata vars w hv Hhs)
      as Haccepts.
    destruct (proj1 (Hentry w hv Hw Hk Hhs)) as [extras0 Hpasses0].
    destruct (Hbody_progress w Hw) as [o1 Ho1].
    { exists (Leaves (world_at_places mask places extras0 w)).
      apply (Hat_k w _ Hk). intros _. exists extras0.
      split; [ exact Hpasses0 | reflexivity ]. }
    { intros Hfails.
      destruct (proj1 (Hat_k w Fails Hk) Hfails Haccepts)
        as (extras & _ & Heq).
      discriminate Heq. }
    destruct (Hbody_ends o1 Ho1) as [Hwrong | (w2 & Hw2 & Hanswer)].
    { exfalso.
      pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
      discriminate Heq. }
    rewrite (exits_world_unique _ _ _ Hw2 Hw) in Hanswer.
    destruct (proj1 (Hat_k w o1 Hk) Hanswer Haccepts)
      as (extras & Hpasses & ->).
    exists extras. split; [ exact Hpasses | exact Ho1 ]. }
  (* The two handlers, from an exit of the body by [k] and values
     that may be passed. *)
  assert (Hh :
    ∀ (w : exit_world) (hv : env) (extras : list value),
      exits_world (alone body vars statics hp rd) w ->
      exit_cont w = k ->
      handler_start params metadata vars w = Some hv ->
      passes w extras ->
      ∃ hv' : env,
        handler_start (at_places places (keep_all_or mask params) extra)
          metadata' vars (world_at_places mask places extras w)
        = Some hv'
        ∧ (∀ w0 : exit_world,
            exits_world
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              w0
            ->
            (∃ o : ending, after vars w0 o) ->
            ~ after vars w0 Fails ->
            ∃ o : ending,
              ends
                (alone handler' hv' (exit_statics w) (exit_heap w)
                   (exit_reads w))
                o)
        ∧ (∀ o : ending,
            ends
              (alone handler' hv' (exit_statics w) (exit_heap w)
                 (exit_reads w))
              o ->
            behaves
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              Goes_wrong
            ∨ ∃ w0 : exit_world,
                exits_world
                  (alone handler hv (exit_statics w) (exit_heap w)
                     (exit_reads w))
                  w0
                ∧ after vars w0 o)).
  { intros w hv extras Hw Hk Hhs Hpasses.
    destruct (handler_start_some params metadata vars w hv Hhs)
      as (_ & _ & Hbind).
    destruct (proj2 (Hentry w hv Hw Hk Hhs) extras Hpasses)
      as (Hextras_range & all_vars & valuation' & Hbind_all & Hstart').
    destruct
      (handler_start_at_places mask places params extra metadata metadata'
         handler handler' vars w extras hv all_vars Hfits Hplaces Hfresh Hhs
         Hbind_all
         (Haccepts' w extras
            (handler_start_accepts params metadata vars w hv Hhs) Hpasses))
      as (hv' & Hhs' & Hsource & Htarget).
    exists hv'. split; [ exact Hhs' | ].
    destruct
      (let_cont_handler_in_range k params metadata handler body vars statics
         hp rd w hv Hrange Hw Hbind)
      as (Hnumbers & Hhv & Hstatics_w & Hheap_w).
    destruct
      (Hhandler all_vars (exit_statics w) (exit_heap w) (exit_reads w)
         valuation' Hstart'
         (exits_statics_closed body vars statics hp rd w Hcode Hstatics Hw)
         (conj Hnumbers
            (conj
               (bind_params_in_range extra extras hv all_vars Hextras_range
                  Hhv Hbind_all)
               (conj Hstatics_w Hheap_w))))
      as [Hprogress Hends].
    pose proof
      (fun o : ending =>
         agree_ends handler all_vars hv (exit_statics w) (exit_heap w)
           (exit_reads w) o Hsource)
      as Hsame.
    pose proof
      (fun o : ending =>
         agree_ends handler' all_vars hv' (exit_statics w) (exit_heap w)
           (exit_reads w) o Htarget)
      as Hsame'.
    pose proof
      (Hstable vars all_vars (exit_values w ++ extras)
         (bind_params_app params (exit_values w) extra extras vars hv all_vars
            Hbind Hbind_all))
      as Hafter.
    split.
    - intros w0 Hw0 [o Ho] Hnot. apply (Hsame (Leaves w0)) in Hw0.
      destruct (Hprogress w0 Hw0) as [o' Ho'].
      { exists o. apply (Hafter w0 o). exact Ho. }
      { intros Hfails. apply Hnot. apply (Hafter w0 Fails). exact Hfails. }
      exists o'. apply (Hsame' o'). exact Ho'.
    - intros o Ho. apply (Hsame' o) in Ho.
      destruct (Hends o Ho) as [Hwrong | (w0 & Hw0 & Hanswer)].
      + left. apply (Hsame Fails). exact Hwrong.
      + right. exists w0.
        split; [ apply (Hsame (Leaves w0)); exact Hw0 | ].
        apply (Hafter w0 o). exact Hanswer. }
  split.
  - (* Where the [Let_cont] exits and the answers do not let the
       rebuilt one fail, the rebuilt one ends. *)
    intros w0 HP [o0 Ho0] Hnot0.
    destruct (Pended (Leaves w0) HP) as [Hwrong | [w Hw]].
    { exfalso.
      pose proof (ends_unique _ (Leaves w0) Fails HP (Pwrong Hwrong)) as Heq.
      discriminate Heq. }
    destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
    + apply (Pk w Hw Hk (Leaves w0)) in HP.
      destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs;
        [ | discriminate HP ].
      destruct (Hpassed w hv Hw Hk Hhs) as (extras & Hpasses & Hw').
      destruct (Hh w hv extras Hw Hk Hhs Hpasses)
        as (hv' & Hhs' & Hprogress & _).
      destruct (Hprogress w0 HP) as [o Ho];
        [ exists o0; exact Ho0 | exact Hnot0 | ].
      exists o.
      apply (Pk' (world_at_places mask places extras w) Hw' Hk o).
      rewrite Hhs'. exact Ho.
    + apply (Pother w Hw Hne (Leaves w0)) in HP. injection HP as ->.
      destruct (Hbody_progress w Hw) as [o1 Ho1].
      { exists o0. apply (Hat_other w o0 Hne). exact Ho0. }
      { intros Hfails. apply Hnot0. apply (Hat_other w Fails Hne).
        exact Hfails. }
      destruct (Hbody_ends o1 Ho1) as [Hwrong | (w2 & Hw2 & Hafter)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
        discriminate Heq. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw) in Hafter.
      apply (Hat_other w o1 Hne) in Hafter.
      destruct o1 as [w1 | ]; [ | contradiction (Hnot0 Hafter) ].
      destruct (Pos.eq_dec (exit_cont w1) k) as [Hk1 | Hne1].
      * exfalso. apply Hnot0. exact (Havoid vars w w1 Hne Hafter Hk1 Fails).
      * exists (Leaves w1). apply (Pother' w1 Ho1 Hne1 (Leaves w1)).
        reflexivity.
  - (* Where the rebuilt [Let_cont] ends. *)
    intros o HP'.
    destruct (Pended' o HP') as [Hwrong' | [w1 Hw1]].
    + assert (Ho : o = Fails)
        by exact (ends_unique _ o Fails HP' (Pwrong' Hwrong')).
      subst o.
      destruct (Hbody_ends Fails Hwrong') as [Hwrong | (w & Hw & Hafter)];
        [ left; exact (Pwrong Hwrong) | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
      * pose proof (Pk w Hw Hk) as HP.
        destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
        -- destruct
             (proj1 (Hat_k w Fails Hk) Hafter
                (handler_start_accepts params metadata vars w hv Hhs))
             as (extras & _ & Heq).
           discriminate Heq.
        -- left. exact (proj2 (HP Fails) eq_refl).
      * apply (Hat_other w Fails Hne) in Hafter. right. exists w.
        split; [ | exact Hafter ].
        apply (Pother w Hw Hne (Leaves w)). reflexivity.
    + destruct (Hbody_ends (Leaves w1) Hw1)
        as [Hwrong | (w & Hw & Hafter)];
        [ left; exact (Pwrong Hwrong) | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hk | Hne].
      * pose proof (Pk w Hw Hk) as HP.
        destruct (handler_start params metadata vars w) as [hv | ] eqn:Hhs.
        -- destruct
             (proj1 (Hat_k w (Leaves w1) Hk) Hafter
                (handler_start_accepts params metadata vars w hv Hhs))
             as (extras & Hpasses & Heq).
           injection Heq as ->.
           apply (Pk' (world_at_places mask places extras w) Hw1 Hk o) in HP'.
           destruct (Hh w hv extras Hw Hk Hhs Hpasses)
             as (hv' & Hhs' & _ & Hen).
           rewrite Hhs' in HP'.
           destruct (Hen o HP') as [Hwrong | (w0 & Hw0 & Hafter0)].
           ++ left. exact (proj2 (HP Fails) Hwrong).
           ++ right. exists w0.
              split; [ exact (proj2 (HP (Leaves w0)) Hw0) | exact Hafter0 ].
        -- left. exact (proj2 (HP Fails) eq_refl).
      * apply (Hat_other w (Leaves w1) Hne) in Hafter.
        destruct (Pos.eq_dec (exit_cont w1) k) as [Hk1 | Hne1].
        -- right. exists w.
           split; [ apply (Pother w Hw Hne (Leaves w)); reflexivity | ].
           exact (Havoid vars w w1 Hne Hafter Hk1 o).
        -- apply (Pother' w1 Hw1 Hne1 o) in HP'. subst o.
           right. exists w. split; [ | exact Hafter ].
           apply (Pother w Hw Hne (Leaves w)). reflexivity.
Qed.

(* ======================================================================== *)
(* A recursive [Let_cont]                                                   *)
(* ======================================================================== *)

Lemma extra_among_in (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (after : answers)
    (vars : env) (w : exit_world) (o : ending) (h : continuation_handler) :
  lookup (exit_cont w) handlers = Some h ->
  answers_extra_among mask_at places_at passes_at (map fst handlers) after
    vars w o
  <-> ∃ extras : list value,
        passes_at (exit_cont w) w extras
        ∧ o
          = Leaves
              (world_at_places (mask_at (exit_cont w))
                 (places_at (exit_cont w)) extras w).
Proof.
  intros Hlookup. unfold answers_extra_among.
  assert (Hin : among (exit_cont w) (map fst handlers) = true)
    by exact (lookup_some_among _ _ _ Hlookup).
  rewrite Hin. reflexivity.
Qed.

Lemma extra_among_out (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (after : answers)
    (vars : env) (w : exit_world) (o : ending) :
  lookup (exit_cont w) handlers = None ->
  answers_extra_among mask_at places_at passes_at (map fst handlers) after
    vars w o
  <-> after vars w o.
Proof.
  intros Hlookup. unfold answers_extra_among.
  assert (Hout : among (exit_cont w) (map fst handlers) = false)
    by exact (lookup_none_among _ _ Hlookup).
  rewrite Hout. reflexivity.
Qed.

Theorem extra_among_parts : extra_among_parts_statement.
Proof.
  intros mask_at places_at passes_at ks after vars w o.
  unfold answers_extra_among. split; intros H; rewrite H; reflexivity.
Qed.

Theorem extra_among_avoid : extra_among_avoid_statement.
Proof.
  intros k mask_at places_at passes_at ks after Havoid vars w w' Hne Hafter Hk
    o.
  unfold answers_extra_among in Hafter |- *.
  destruct (among (exit_cont w) ks).
  - destruct Hafter as (extras & _ & Heq). injection Heq as ->.
    contradiction (Hne Hk).
  - exact (Havoid vars w w' Hne Hafter Hk o).
Qed.

Theorem extra_among_stable : extra_among_stable_statement.
Proof.
  intros params mask_at places_at passes_at ks after Hstable vars handler_vars
    vs Hbind w o.
  unfold answers_extra_among.
  destruct (among (exit_cont w) ks); [ reflexivity | ].
  exact (Hstable vars handler_vars vs Hbind w o).
Qed.

Theorem extra_among_fail_any : extra_among_fail_any_statement.
Proof.
  intros mask_at places_at passes_at ks after Hfail vars w.
  unfold answers_extra_among.
  destruct (among (exit_cont w) ks);
    [ intros (extras & _ & Heq); discriminate Heq | exact (Hfail vars w) ].
Qed.

Theorem apply_cont_extra_among : apply_cont_extra_among_statement.
Proof.
  intros good tenv mask_at places_at passes_at ks after ac extra_args Hamong
    Hextra vars statics hp rd valuation Hstart Hstatics Hrange.
  pose proof (apply_cont_alone ac vars statics hp rd) as Halone.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | apply wrong_rebuilt_here; exact (proj2 (Halone Fails) eq_refl) ].
  set (w := Exit_world (ac_continuation ac) vs statics hp rd) in *.
  assert (Hw : exits_world (alone (Apply_cont ac) vars statics hp rd) w)
    by exact (proj2 (Halone (Leaves w)) eq_refl).
  destruct
    (Hextra statics hp rd vars valuation vs Hstart Hstatics Hrange Hargs)
    as (extras & Hextras & Hpasses).
  pose proof
    (apply_cont_at_places_alone ac (mask_at (ac_continuation ac))
       (places_at (ac_continuation ac)) extra_args vars statics hp rd vs
       extras)
    as Halone'.
  assert
    (Hat :
      ∀ o : ending,
        answers_extra_among mask_at places_at passes_at ks after vars w o
        <-> ∃ extras0 : list value,
              passes_at (ac_continuation ac) w extras0
              ∧ o
                = Leaves
                    (world_at_places (mask_at (ac_continuation ac))
                       (places_at (ac_continuation ac)) extras0 w)).
  { intros o. unfold answers_extra_among. cbn [w exit_cont].
    rewrite Hamong. reflexivity. }
  split.
  - intros w0 _ _ _.
    exists
      (Leaves
         (world_at_places (mask_at (ac_continuation ac))
            (places_at (ac_continuation ac)) extras w)).
    exact (proj2 (Halone' _ Hargs Hextras) eq_refl).
  - intros o Ho. right. exists w. split; [ exact Hw | ].
    apply (Hat o). exists extras. split; [ exact Hpasses | ].
    exact (proj1 (Halone' o Hargs Hextras) Ho).
Qed.

(* An exit of the body or of a handler from which the group goes on
   as the rules suppose, with the extra parameters: its world is in
   range and its static code is closed; and where a handler of the
   group starts on it, that handler has an environment, some values
   may be passed for its extra parameters, and whatever values may
   be, they are in range and a run starts under the environment with
   the parameters and the extra parameters bound. *)
Definition entered_extra (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (def_vars : env)
    (w : exit_world) : Prop :=
  static_code_closed (exit_statics w)
  ∧ forallb value_in_range (exit_values w) = true
  ∧ statics_in_range (exit_statics w)
  ∧ heap_in_range (exit_heap w)
  ∧ ∀ (params : list variable) (metadata : handler_metadata) (handler : expr)
      (hv : env),
      lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
      handler_start params metadata def_vars w = Some hv ->
      ∃ target_env : Typing_env.t,
        target (exit_cont w) = Some target_env
        ∧ (∃ extras : list value, passes_at (exit_cont w) w extras)
        ∧ ∀ extras : list value,
            passes_at (exit_cont w) w extras ->
            forallb value_in_range extras = true
            ∧ ∃ all_vars valuation : env,
                bind_params (extra_at (exit_cont w)) extras hv = Some all_vars
                ∧ starts (within good tenv def_vars) target_env
                    (exit_statics w) all_vars valuation.

(* An exit of the body is one. *)
Lemma entered_extra_body (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env) (w : exit_world) :
  entries_admit_extra good tenv target extra_at passes_at handlers body ->
  code_closed body = true ->
  starts good tenv statics vars valuation ->
  static_code_closed statics ->
  start_in_range body vars statics hp ->
  exits_world (alone body vars statics hp rd) w ->
  entered_extra good tenv target extra_at passes_at handlers vars w.
Proof.
  intros Hentries Hcode Hstart Hstatics Hrange Hw.
  destruct
    (exits_in_range _ w
       (proj1 (start_in_range_alone body vars statics hp rd) Hrange) Hw)
    as (Hvalues & Hstatics_w & Hheap_w).
  split; [ exact (exits_statics_closed body vars statics hp rd w Hcode
                    Hstatics Hw) | ].
  split; [ exact Hvalues | ]. split; [ exact Hstatics_w | ].
  split; [ exact Hheap_w | ].
  intros params metadata handler hv Hlookup Hhs.
  destruct (handler_start_some params metadata vars w hv Hhs)
    as (Hkinds & Hsubkinds & Hbind).
  destruct (Hentries (exit_cont w) params metadata handler Hlookup)
    as [Hbody _].
  destruct Hstart as (Hbound & Hsat & Hagrees & Hgood).
  pose proof
    (Hbody vars [] vars statics hp rd w hv valuation eq_refl
       (conj Hbound
          (conj Hsat (conj Hagrees (conj Hgood (conj Hsat Hagrees)))))
       Hstatics Hrange Hw eq_refl Hkinds Hsubkinds Hbind)
    as Hadmit.
  revert Hadmit.
  destruct (target (exit_cont w)) as [target_env | ]; [ | intros [] ].
  intros [Hsome Hall]. exists target_env.
  split; [ reflexivity | split; [ exact Hsome | exact Hall ] ].
Qed.

(* An exit of a handler that started on such an exit is one again.
   The handler does not use its extra parameters. *)
Lemma entered_extra_next (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (handlers : list (continuation * continuation_handler)) (body : expr)
    (def_vars : env) (w : exit_world) (params : list variable)
    (metadata : handler_metadata) (handler : expr) (hv : env)
    (w' : exit_world) :
  entries_admit_extra good tenv target extra_at passes_at handlers body ->
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ z : variable, z ∈ extra_at (exit_cont w) -> ~ var_free_in_expr z handler)
  ->
  entered_extra good tenv target extra_at passes_at handlers def_vars w ->
  lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
  handler_start params metadata def_vars w = Some hv ->
  exits_world (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
    w' ->
  entered_extra good tenv target extra_at passes_at handlers def_vars w'.
Proof.
  intros Hentries Hclosed Hnumbers Hvars Hfresh
    (Hstatics & Hvalues & Hstatics_range & Hheap & Hstarts) Hlookup Hstart
    Hw'.
  destruct (Hstarts params metadata handler hv Hlookup Hstart)
    as (target_env & Htarget & [extras Hpasses] & Hall).
  destruct (Hall extras Hpasses)
    as (Hextras_range & all_vars & valuation & Hbind_all & Hstart_h).
  destruct (handler_start_some params metadata def_vars w hv Hstart)
    as (_ & _ & Hbind).
  assert (Hrange : start_in_range handler all_vars (exit_statics w)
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
    (Hw'' :
      exits_world
        (alone handler all_vars (exit_statics w) (exit_heap w) (exit_reads w))
        w').
  { apply
      (agree_ends handler all_vars hv (exit_statics w) (exit_heap w)
         (exit_reads w) (Leaves w'));
      [ | exact Hw' ].
    intros y Hy.
    destruct (bind_params_pushed _ extras hv all_vars Hbind_all) as [-> _].
    apply lookup_pushed_other. intros Hin. exact (Hfresh y Hin Hy). }
  destruct
    (exits_in_range _ w'
       (proj1 (start_in_range_alone handler all_vars _ _ (exit_reads w))
          Hrange)
       Hw'')
    as (Hvalues' & Hstatics_range' & Hheap').
  pose proof (lookup_forallb handler_code_closed _ _ handlers Hclosed Hlookup)
    as Hcode.
  split; [ exact (exits_statics_closed handler all_vars _ _ _ w' Hcode
                    Hstatics Hw'') | ].
  split; [ exact Hvalues' | ]. split; [ exact Hstatics_range' | ].
  split; [ exact Hheap' | ].
  intros params' metadata' handler' hv' Hlookup' Hstart'.
  destruct (handler_start_some params' metadata' def_vars w' hv' Hstart')
    as (Hkinds & Hsubkinds & Hbind').
  destruct (Hentries (exit_cont w') params' metadata' handler' Hlookup')
    as [_ Hfrom].
  pose proof
    (Hfrom (exit_cont w) params metadata handler target_env Hlookup Htarget
       def_vars (exit_values w ++ extras) all_vars (exit_statics w)
       (exit_heap w) (exit_reads w) w' hv' valuation
       (bind_params_app params (exit_values w) _ extras def_vars hv all_vars
          Hbind Hbind_all)
       Hstart_h Hstatics Hrange Hw'' eq_refl Hkinds Hsubkinds Hbind')
    as Hadmit.
  revert Hadmit.
  destruct (target (exit_cont w')) as [target_env' | ]; [ | intros [] ].
  intros [Hsome' Hall']. exists target_env'.
  split; [ reflexivity | split; [ exact Hsome' | exact Hall' ] ].
Qed.

(* Where the group leaves after an exit by one of its continuations,
   the handler of that continuation started. *)
Lemma group_leaves_started
    (handlers : list (continuation * continuation_handler)) (def_vars : env)
    (w wf : exit_world) (params : list variable)
    (metadata : handler_metadata) (handler : expr) :
  group_ends handlers def_vars w (Leaves wf) ->
  lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
  ∃ hv : env, handler_start params metadata def_vars w = Some hv.
Proof.
  intros Hgroup Hlookup. remember (Leaves wf) as o eqn:Ho.
  destruct Hgroup
    as [w Hl | w params0 metadata0 handler0 Hl _
        | w params0 metadata0 handler0 hv Hl _ _
        | w w' params0 metadata0 handler0 hv o Hl Hstart _ _].
  - rewrite Hlookup in Hl. discriminate Hl.
  - discriminate Ho.
  - discriminate Ho.
  - rewrite Hlookup in Hl. injection Hl as <- <- <-. exists hv. exact Hstart.
Qed.

(* The two handlers of a continuation of the group, from an exit by
   it from which the group goes on and values that may be passed: the
   rebuilt handler starts on the values at their places, and it ends
   as the judgement of the handlers says of the handler of the group,
   run from where the machine starts it. *)
Lemma handlers_extra_here (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (def_vars : env) (w : exit_world) (extras : list value)
    (params : list variable) (metadata : handler_metadata) (handler : expr)
    (hv : env) :
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ (k : continuation) (params0 : list variable)
     (metadata0 : handler_metadata) (handler0 : expr),
    lookup k handlers = Some (Handler params0 metadata0 handler0) ->
    target k <> None ->
    answers_stable (params0 ++ extra_at k) after) ->
  handlers_rebuilt_extra good target mask_at places_at extra_at passes_at
    (answers_extra_among mask_at places_at passes_at (map fst handlers) after)
    handlers handlers' ->
  passes_at (exit_cont w) w extras ->
  lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
  entered_extra good tenv target extra_at passes_at handlers def_vars w ->
  handler_start params metadata def_vars w = Some hv ->
  ∃ (metadata' : handler_metadata) (handler' : expr) (hv' all_vars : env),
    lookup (exit_cont w) handlers'
    = Some
        (Handler
           (at_places (places_at (exit_cont w))
              (keep_all_or (mask_at (exit_cont w)) params)
              (extra_at (exit_cont w)))
           metadata' handler')
    ∧ handler_start
        (at_places (places_at (exit_cont w))
           (keep_all_or (mask_at (exit_cont w)) params)
           (extra_at (exit_cont w)))
        metadata' def_vars
        (world_at_places (mask_at (exit_cont w)) (places_at (exit_cont w))
           extras w)
      = Some hv'
    ∧ (∀ z : variable,
        z ∈ extra_at (exit_cont w) -> ~ var_free_in_expr z handler)
    ∧ (∀ w1 : exit_world,
        exits_world
          (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w)) w1
        ->
        (∃ o : ending,
          answers_extra_among mask_at places_at passes_at (map fst handlers)
            after all_vars w1 o) ->
        ~ answers_extra_among mask_at places_at passes_at (map fst handlers)
            after all_vars w1 Fails ->
        ∃ o : ending,
          ends
            (alone handler' hv' (exit_statics w) (exit_heap w) (exit_reads w))
            o)
    ∧ (∀ o : ending,
        ends
          (alone handler' hv' (exit_statics w) (exit_heap w) (exit_reads w)) o
        ->
        behaves
          (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
          Goes_wrong
        ∨ ∃ w1 : exit_world,
            exits_world
              (alone handler hv (exit_statics w) (exit_heap w) (exit_reads w))
              w1
            ∧ answers_extra_among mask_at places_at passes_at
                (map fst handlers) after all_vars w1 o)
    ∧ ∀ (w0 : exit_world) (o : ending),
        after all_vars w0 o <-> after def_vars w0 o.
Proof.
  intros Hnumbers Hvars Hstables Hrebuilt Hpasses Hlookup
    (Hstatics_w & Hvalues & Hstatics_range & Hheap & Hstarts) Hstart.
  destruct (Hstarts params metadata handler hv Hlookup Hstart)
    as (target_env & Htarget & _ & Hall).
  destruct (Hall extras Hpasses)
    as (Hextras_range & all_vars & valuation & Hbind_all & Hstart_h).
  destruct
    (Hrebuilt (exit_cont w) params metadata handler target_env Hlookup Htarget)
    as (metadata' & handler' & Hlookup' & Hfits & Hplaces & Hfresh & Haccepts'
        & Hhandler).
  destruct
    (handler_start_at_places (mask_at (exit_cont w)) (places_at (exit_cont w))
       params (extra_at (exit_cont w)) metadata metadata' handler handler'
       def_vars w extras hv all_vars Hfits Hplaces Hfresh Hstart Hbind_all
       (Haccepts' w extras
          (handler_start_accepts params metadata def_vars w hv Hstart)
          Hpasses))
    as (hv' & Hstart' & Hsource & Htarget_agree).
  destruct (handler_start_some params metadata def_vars w hv Hstart)
    as (_ & _ & Hbind).
  assert (Hrange : start_in_range handler all_vars (exit_statics w)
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
  destruct
    (Hhandler all_vars (exit_statics w) (exit_heap w) (exit_reads w) valuation
       (starts_weaker _ good _ _ _ _ (fun H => proj1 H) Hstart_h) Hstatics_w
       Hrange)
    as [Hprogress Hends].
  pose proof
    (fun o : ending =>
       agree_ends handler all_vars hv (exit_statics w) (exit_heap w)
         (exit_reads w) o Hsource)
    as Hsame.
  pose proof
    (fun o : ending =>
       agree_ends handler' all_vars hv' (exit_statics w) (exit_heap w)
         (exit_reads w) o Htarget_agree)
    as Hsame'.
  assert (Hhas : target (exit_cont w) <> None)
    by (rewrite Htarget; discriminate).
  exists metadata', handler', hv', all_vars.
  split; [ exact Hlookup' | ]. split; [ exact Hstart' | ].
  split; [ intros z Hz; exact (proj2 (Hfresh z Hz)) | ].
  split; [ | split ].
  - intros w1 Hw1 Hsome Hnot. apply (Hsame (Leaves w1)) in Hw1.
    destruct (Hprogress w1 Hw1 Hsome Hnot) as [o Ho].
    exists o. apply (Hsame' o). exact Ho.
  - intros o Ho. apply (Hsame' o) in Ho.
    destruct (Hends o Ho) as [Hwrong | (w1 & Hw1 & Hanswer)].
    + left. apply (Hsame Fails). exact Hwrong.
    + right. exists w1.
      split; [ apply (Hsame (Leaves w1)); exact Hw1 | exact Hanswer ].
  - exact
      (Hstables _ _ _ _ Hlookup Hhas def_vars all_vars
         (exit_values w ++ extras)
         (bind_params_app params (exit_values w) _ extras def_vars hv all_vars
            Hbind Hbind_all)).
Qed.

(* THE WAY UP, after an exit by a continuation of the group from
   which both groups go on, the rebuilt one from the values at their
   places: where the rebuilt group ends, the group goes wrong, or it
   leaves and the answers permit how the rebuilt group ended. *)
Lemma group_extra_ends (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k <> None ->
    answers_stable (params ++ extra_at k) after) ->
  entries_admit_extra good tenv target extra_at passes_at handlers body ->
  handlers_rebuilt_extra good target mask_at places_at extra_at passes_at
    (answers_extra_among mask_at places_at passes_at (map fst handlers) after)
    handlers handlers' ->
  ∀ (w' : exit_world) (o' : ending),
    group_ends handlers' def_vars w' o' ->
    ∀ (w : exit_world) (extras : list value) (params : list variable)
      (metadata : handler_metadata) (handler : expr),
      w'
      = world_at_places (mask_at (exit_cont w)) (places_at (exit_cont w))
          extras w ->
      passes_at (exit_cont w) w extras ->
      lookup (exit_cont w) handlers = Some (Handler params metadata handler) ->
      entered_extra good tenv target extra_at passes_at handlers def_vars w ->
      group_ends handlers def_vars w Fails
      ∨ ∃ wf : exit_world,
          group_ends handlers def_vars w (Leaves wf) ∧ after def_vars wf o'.
Proof.
  intros Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt w' o'
    Hgroup'.
  induction Hgroup'
    as [w' Hlookup' | w' params' metadata' handler' Hlookup' Hstart'
        | w' params' metadata' handler' hv' Hlookup' Hstart' Hwrong'
        | w' w1' params' metadata' handler' hv' o' Hlookup' Hstart' Hw1'
            Hgroup1' IH];
    intros w extras params metadata handler Hw' Hpasses Hlookup Hentered;
    subst w';
    (destruct (handler_start params metadata def_vars w) as [hv | ] eqn:Hstart;
     [ | left;
         exact
           (Group_no_start handlers def_vars w params metadata handler Hlookup
              Hstart) ]);
    destruct
      (handlers_extra_here good tenv target mask_at places_at extra_at
         passes_at after handlers handlers' def_vars w extras params metadata
         handler hv Hnumbers Hvars Hstables Hrebuilt Hpasses Hlookup Hentered
         Hstart)
      as (metadata0 & handler0 & hv0 & all_vars & Hlookup0 & Hstart0 & Hfresh
          & _ & Hends & Hafter);
    cbn [world_at_places world_with exit_cont] in Hlookup';
    rewrite Hlookup0 in Hlookup'.
  - discriminate Hlookup'.
  - injection Hlookup' as <- <- <-. rewrite Hstart0 in Hstart'.
    discriminate Hstart'.
  - injection Hlookup' as <- <- <-. rewrite Hstart0 in Hstart'.
    injection Hstart' as <-.
    destruct (Hends Fails Hwrong') as [Hwrong | (w1 & Hw1 & HA)].
    + left.
      exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + destruct (lookup (exit_cont w1) handlers) as [h1 | ] eqn:Hlookup1.
      * destruct
          (proj1 (extra_among_in mask_at places_at passes_at handlers after
                    all_vars w1 Fails h1 Hlookup1) HA)
          as (extras1 & _ & Heq).
        discriminate Heq.
      * pose proof
          (proj1 (extra_among_out mask_at places_at passes_at handlers after
                    all_vars w1 Fails Hlookup1) HA)
          as HA'.
        right. exists w1. split.
        -- exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves w1) Hlookup Hstart Hw1
                (Group_leaves handlers def_vars w1 Hlookup1)).
        -- exact (proj1 (Hafter w1 Fails) HA').
  - injection Hlookup' as <- <- <-. rewrite Hstart0 in Hstart'.
    injection Hstart' as <-.
    destruct (Hends (Leaves w1') Hw1') as [Hwrong | (w1 & Hw1 & HA)].
    + left.
      exact
        (Group_wrong handlers def_vars w params metadata handler hv Hlookup
           Hstart Hwrong).
    + pose proof
        (entered_extra_next good tenv target extra_at passes_at handlers body
           def_vars w params metadata handler hv w1 Hentries Hclosed Hnumbers
           Hvars Hfresh Hentered Hlookup Hstart Hw1)
        as Hentered1.
      destruct (lookup (exit_cont w1) handlers)
        as [[params1 metadata1 handler1] | ] eqn:Hlookup1.
      * destruct
          (proj1 (extra_among_in mask_at places_at passes_at handlers after
                    all_vars w1 (Leaves w1') _ Hlookup1) HA)
          as (extras1 & Hpasses1 & Heq).
        injection Heq as Heq.
        destruct
          (IH w1 extras1 params1 metadata1 handler1 Heq Hpasses1 Hlookup1
             Hentered1)
          as [Hfails | (wf & Hgroup & Hafter_f)].
        -- left.
           exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                Fails Hlookup Hstart Hw1 Hfails).
        -- right. exists wf. split; [ | exact Hafter_f ].
           exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves wf) Hlookup Hstart Hw1 Hgroup).
      * pose proof
          (proj1 (extra_among_out mask_at places_at passes_at handlers after
                    all_vars w1 (Leaves w1') Hlookup1) HA)
          as HA'.
        pose proof (proj1 (Hafter w1 (Leaves w1')) HA') as HA''.
        right. exists w1. split.
        -- exact
             (Group_step handlers def_vars w w1 params metadata handler hv
                (Leaves w1) Hlookup Hstart Hw1
                (Group_leaves handlers def_vars w1 Hlookup1)).
        -- exact
             (group_outside_answers after handlers handlers' def_vars w1 w1'
                o' Hnone Havoid Hlookup1 HA'' Hgroup1').
Qed.

(* THE WAY UP, the other part: where the group leaves, by an exit
   that the answers answer and do not let the rebuilt term fail at,
   the rebuilt group ends, run from the values at their places,
   whatever values were passed that may be. *)
Lemma group_extra_progress
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (target : continuation -> option Typing_env.t)
    (mask_at : continuation -> option (list bool))
    (places_at : continuation -> list bool)
    (extra_at : continuation -> list variable)
    (passes_at : continuation -> exit_world -> list value -> Prop)
    (after : answers)
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (def_vars : env) :
  forallb (fun '(_, h) => handler_code_closed h) handlers = true ->
  forallb (fun '(_, h) => handler_numbers_in_range h) handlers = true ->
  env_in_range def_vars ->
  (∀ k : continuation, lookup k handlers = None -> lookup k handlers' = None)
  ->
  (∀ k : continuation, lookup k handlers' <> None -> answers_avoid k after) ->
  (∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
     (handler : expr),
    lookup k handlers = Some (Handler params metadata handler) ->
    target k <> None ->
    answers_stable (params ++ extra_at k) after) ->
  entries_admit_extra good tenv target extra_at passes_at handlers body ->
  handlers_rebuilt_extra good target mask_at places_at extra_at passes_at
    (answers_extra_among mask_at places_at passes_at (map fst handlers) after)
    handlers handlers' ->
  ∀ (w : exit_world) (o : ending),
    group_ends handlers def_vars w o ->
    ∀ (wf : exit_world) (h : continuation_handler) (extras : list value),
      o = Leaves wf ->
      lookup (exit_cont w) handlers = Some h ->
      passes_at (exit_cont w) w extras ->
      entered_extra good tenv target extra_at passes_at handlers def_vars w ->
      (∃ o0 : ending, after def_vars wf o0) ->
      ~ after def_vars wf Fails ->
      ∃ o' : ending,
        group_ends handlers' def_vars
          (world_at_places (mask_at (exit_cont w)) (places_at (exit_cont w))
             extras w)
          o'.
Proof.
  intros Hclosed Hnumbers Hvars Hnone Havoid Hstables Hentries Hrebuilt w o
    Hgroup.
  induction Hgroup
    as [w Hlookup | w params metadata handler Hlookup Hstart
        | w params metadata handler hv Hlookup Hstart Hwrong
        | w w1 params metadata handler hv o Hlookup Hstart Hw1 Hgroup1 IH];
    intros wf h extras Heq Hin Hpasses Hentered Hsome Hnot.
  - rewrite Hlookup in Hin. discriminate Hin.
  - discriminate Heq.
  - discriminate Heq.
  - subst o. clear h Hin.
    destruct
      (handlers_extra_here good tenv target mask_at places_at extra_at
         passes_at after handlers handlers' def_vars w extras params metadata
         handler hv Hnumbers Hvars Hstables Hrebuilt Hpasses Hlookup Hentered
         Hstart)
      as (metadata' & handler' & hv' & all_vars & Hlookup' & Hstart' & Hfresh
          & Hprogress & Hends & Hafter).
    pose proof
      (entered_extra_next good tenv target extra_at passes_at handlers body
         def_vars w params metadata handler hv w1 Hentries Hclosed Hnumbers
         Hvars Hfresh Hentered Hlookup Hstart Hw1)
      as Hentered1.
    destruct (lookup (exit_cont w1) handlers)
      as [[params1 metadata1 handler1] | ] eqn:Hlookup1.
    + (* The handler leaves by a continuation of the group. *)
      destruct
        (group_leaves_started handlers def_vars w1 wf params1 metadata1
           handler1 Hgroup1 Hlookup1)
        as [hv1 Hstart1].
      pose proof Hentered1 as (_ & _ & _ & _ & Hstarts1).
      destruct (Hstarts1 params1 metadata1 handler1 hv1 Hlookup1 Hstart1)
        as (target1 & _ & [extras0 Hpasses0] & _).
      destruct (Hprogress w1 Hw1) as [oh Hoh].
      { exists
          (Leaves
             (world_at_places (mask_at (exit_cont w1))
                (places_at (exit_cont w1)) extras0 w1)).
        apply
          (extra_among_in mask_at places_at passes_at handlers after all_vars
             w1 _ _ Hlookup1).
        exists extras0. split; [ exact Hpasses0 | reflexivity ]. }
      { intros HF.
        destruct
          (proj1 (extra_among_in mask_at places_at passes_at handlers after
                    all_vars w1 Fails _ Hlookup1) HF)
          as (extras1 & _ & Heq).
        discriminate Heq. }
      destruct (Hends oh Hoh) as [Hwrong | (w2 & Hw2 & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w1) Fails Hw1 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw1) in HA.
      destruct
        (proj1 (extra_among_in mask_at places_at passes_at handlers after
                  all_vars w1 oh _ Hlookup1) HA)
        as (extras1 & Hpasses1 & ->).
      destruct
        (IH wf (Handler params1 metadata1 handler1) extras1 eq_refl eq_refl
           Hpasses1 Hentered1 Hsome Hnot)
        as [o' Hgroup'].
      exists o'.
      exact
        (Group_step handlers' def_vars
           (world_at_places (mask_at (exit_cont w)) (places_at (exit_cont w))
              extras w)
           (world_at_places (mask_at (exit_cont w1)) (places_at (exit_cont w1))
              extras1 w1)
           (at_places (places_at (exit_cont w))
              (keep_all_or (mask_at (exit_cont w)) params)
              (extra_at (exit_cont w)))
           metadata' handler' hv' o' Hlookup' Hstart' Hoh Hgroup').
    + (* The handler leaves the group: that exit is the one of the
         group. *)
      pose proof
        (group_leaves_inv handlers def_vars w1 (Leaves wf) Hgroup1 Hlookup1)
        as Heq.
      injection Heq as ->.
      destruct (Hprogress w1 Hw1) as [oh Hoh].
      { destruct Hsome as [o0 Ho0]. exists o0.
        apply
          (proj2 (extra_among_out mask_at places_at passes_at handlers after
                    all_vars w1 o0 Hlookup1)).
        exact (proj2 (Hafter w1 o0) Ho0). }
      { intros HF. apply Hnot.
        exact
          (proj1 (Hafter w1 Fails)
             (proj1 (extra_among_out mask_at places_at passes_at handlers
                       after all_vars w1 Fails Hlookup1) HF)). }
      destruct (Hends oh Hoh) as [Hwrong | (w2 & Hw2 & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w1) Fails Hw1 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw2 Hw1) in HA.
      pose proof
        (proj1 (Hafter w1 oh)
           (proj1 (extra_among_out mask_at places_at passes_at handlers after
                     all_vars w1 oh Hlookup1) HA))
        as HA'.
      destruct oh as [w1' | ]; [ | contradiction (Hnot HA') ].
      exists (Leaves w1').
      exact
        (Group_step handlers' def_vars
           (world_at_places (mask_at (exit_cont w)) (places_at (exit_cont w))
              extras w)
           w1'
           (at_places (places_at (exit_cont w))
              (keep_all_or (mask_at (exit_cont w)) params)
              (extra_at (exit_cont w)))
           metadata' handler' hv' (Leaves w1') Hlookup' Hstart' Hoh
           (group_outside_leaves after handlers handlers' def_vars w1 w1'
              Hnone Havoid Hlookup1 HA' Hnot)).
Qed.

Theorem let_cont_rec_extra_rebuilt : let_cont_rec_extra_rebuilt_statement.
Proof.
  intros good tenv target mask_at places_at extra_at passes_at after handlers
    handlers' body body' Hcode Hcode' Hbind Hnone Havoid Hstables Hentries
    Hbody Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange.
  destruct (handlers_bind_statics handlers) eqn:Hbinds.
  { apply wrong_rebuilt_here.
    exact (let_cont_recursive_statics_wrong handlers body vars statics hp rd
             Hbinds). }
  pose proof
    (let_cont_recursive_alone handlers body vars statics hp rd Hcode Hstatics
       Hbinds)
    as Hsource.
  pose proof
    (let_cont_recursive_alone handlers' body' vars statics hp rd Hcode'
       Hstatics (Hbind eq_refl))
    as Htarget.
  simpl in Hcode. apply andb_true_iff in Hcode.
  destruct Hcode as [Hclosed Hbody_closed].
  destruct Hrange as (He & Hvars & Hstatics_range & Hheap). simpl in He.
  apply andb_true_iff in He. destruct He as [Hnumbers Hbody_numbers].
  pose proof
    (conj Hbody_numbers (conj Hvars (conj Hstatics_range Hheap)))
    as Hrange_body.
  destruct (Hbody vars statics hp rd valuation Hstart Hstatics Hrange_body)
    as [Hbody_progress Hbody_ends].
  pose proof
    (entered_extra_body good tenv target extra_at passes_at handlers body vars
       statics hp rd valuation)
    as Hentered.
  split.
  - (* Where the group leaves, the rebuilt group ends. *)
    intros wf Hwf [o0 Ho0] Hnot.
    destruct (proj1 (Hsource (Leaves wf)) Hwf)
      as [[_ Heq] | (w0 & Hw0 & Hgroup)]; [ discriminate Heq | ].
    pose proof
      (Hentered w0 Hentries Hbody_closed Hstart Hstatics Hrange_body Hw0)
      as Hentered0.
    destruct (lookup (exit_cont w0) handlers)
      as [[params0 metadata0 handler0] | ] eqn:Hlookup0.
    + destruct
        (group_leaves_started handlers vars w0 wf params0 metadata0 handler0
           Hgroup Hlookup0)
        as [hv0 Hstart0].
      pose proof Hentered0 as (_ & _ & _ & _ & Hstarts0).
      destruct (Hstarts0 params0 metadata0 handler0 hv0 Hlookup0 Hstart0)
        as (target0 & _ & [extras0 Hpasses0] & _).
      destruct (Hbody_progress w0 Hw0) as [ob Hob].
      { exists
          (Leaves
             (world_at_places (mask_at (exit_cont w0))
                (places_at (exit_cont w0)) extras0 w0)).
        apply
          (extra_among_in mask_at places_at passes_at handlers after vars w0 _
             _ Hlookup0).
        exists extras0. split; [ exact Hpasses0 | reflexivity ]. }
      { intros HF.
        destruct
          (proj1 (extra_among_in mask_at places_at passes_at handlers after
                    vars w0 Fails _ Hlookup0) HF)
          as (extras1 & _ & Heq).
        discriminate Heq. }
      destruct (Hbody_ends ob Hob) as [Hwrong | (w & Hw & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w0) Fails Hw0 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw Hw0) in HA.
      destruct
        (proj1 (extra_among_in mask_at places_at passes_at handlers after vars
                  w0 ob _ Hlookup0) HA)
        as (extras & Hpasses & ->).
      destruct
        (group_extra_progress good tenv target mask_at places_at extra_at
           passes_at after handlers handlers' body vars Hclosed Hnumbers Hvars
           Hnone Havoid Hstables Hentries Hrebuilt w0 (Leaves wf) Hgroup wf
           (Handler params0 metadata0 handler0) extras eq_refl Hlookup0
           Hpasses Hentered0 (ex_intro _ o0 Ho0) Hnot)
        as [o' Hgroup'].
      exists o'. apply (proj2 (Htarget o')). right.
      exists
        (world_at_places (mask_at (exit_cont w0)) (places_at (exit_cont w0))
           extras w0).
      split; [ exact Hob | exact Hgroup' ].
    + pose proof
        (group_leaves_inv handlers vars w0 (Leaves wf) Hgroup Hlookup0)
        as Heq.
      injection Heq as ->.
      destruct (Hbody_progress w0 Hw0) as [ob Hob].
      { exists o0.
        exact
          (proj2 (extra_among_out mask_at places_at passes_at handlers after
                    vars w0 o0 Hlookup0) Ho0). }
      { intros HF. apply Hnot.
        exact
          (proj1 (extra_among_out mask_at places_at passes_at handlers after
                    vars w0 Fails Hlookup0) HF). }
      destruct (Hbody_ends ob Hob) as [Hwrong | (w & Hw & HA)].
      { exfalso.
        pose proof (ends_unique _ (Leaves w0) Fails Hw0 Hwrong) as H.
        discriminate H. }
      rewrite (exits_world_unique _ _ _ Hw Hw0) in HA.
      pose proof
        (proj1 (extra_among_out mask_at places_at passes_at handlers after
                  vars w0 ob Hlookup0) HA)
        as HA'.
      destruct ob as [w0' | ]; [ | contradiction (Hnot HA') ].
      exists (Leaves w0'). apply (proj2 (Htarget (Leaves w0'))). right.
      exists w0'. split; [ exact Hob | ].
      exact
        (group_outside_leaves after handlers handlers' vars w0 w0' Hnone
           Havoid Hlookup0 HA' Hnot).
  - (* Where the rebuilt group ends, the group goes wrong, or leaves
       and the answers permit that ending. *)
    intros o' Ho'.
    destruct (proj1 (Htarget o') Ho')
      as [[Hwrong' ->] | (w0' & Hw0' & Hgroup')].
    + destruct (Hbody_ends Fails Hwrong') as [Hwrong | (w0 & Hw0 & HA)].
      * left. apply (proj2 (Hsource Fails)). left.
        split; [ exact Hwrong | reflexivity ].
      * destruct (lookup (exit_cont w0) handlers) as [h0 | ] eqn:Hlookup0.
        { destruct
            (proj1 (extra_among_in mask_at places_at passes_at handlers after
                      vars w0 Fails h0 Hlookup0) HA)
            as (extras1 & _ & Heq).
          discriminate Heq. }
        right. exists w0. split.
        -- apply (proj2 (Hsource (Leaves w0))). right. exists w0.
           split; [ exact Hw0 | exact (Group_leaves handlers vars w0
                                         Hlookup0) ].
        -- exact
             (proj1 (extra_among_out mask_at places_at passes_at handlers
                       after vars w0 Fails Hlookup0) HA).
    + destruct (Hbody_ends (Leaves w0') Hw0') as [Hwrong | (w0 & Hw0 & HA)].
      * left. apply (proj2 (Hsource Fails)). left.
        split; [ exact Hwrong | reflexivity ].
      * pose proof
          (Hentered w0 Hentries Hbody_closed Hstart Hstatics Hrange_body Hw0)
          as Hentered0.
        destruct (lookup (exit_cont w0) handlers)
          as [[params0 metadata0 handler0] | ] eqn:Hlookup0.
        -- destruct
             (proj1 (extra_among_in mask_at places_at passes_at handlers after
                       vars w0 (Leaves w0') _ Hlookup0) HA)
             as (extras & Hpasses & Heq).
           injection Heq as Heq.
           destruct
             (group_extra_ends good tenv target mask_at places_at extra_at
                passes_at after handlers handlers' body vars Hclosed Hnumbers
                Hvars Hnone Havoid Hstables Hentries Hrebuilt w0' o' Hgroup'
                w0 extras params0 metadata0 handler0 Heq Hpasses Hlookup0
                Hentered0)
             as [Hfails | (wf & Hgroup & Hafter)].
           ++ left. apply (proj2 (Hsource Fails)). right. exists w0.
              split; [ exact Hw0 | exact Hfails ].
           ++ right. exists wf. split; [ | exact Hafter ].
              apply (proj2 (Hsource (Leaves wf))). right. exists w0.
              split; [ exact Hw0 | exact Hgroup ].
        -- pose proof
             (proj1 (extra_among_out mask_at places_at passes_at handlers
                       after vars w0 (Leaves w0') Hlookup0) HA)
             as HA'.
           right. exists w0. split.
           ++ apply (proj2 (Hsource (Leaves w0))). right. exists w0.
              split; [ exact Hw0 | exact (Group_leaves handlers vars w0
                                            Hlookup0) ].
           ++ exact
                (group_outside_answers after handlers handlers' vars w0 w0' o'
                   Hnone Havoid Hlookup0 HA' Hgroup').
Qed.
