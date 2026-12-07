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


(* Proofs of the statements of FlambdaInlineOtherCodeSpec.v. Nothing here
   needs review.

   The code renamed first: [open_code] swaps variables only and the
   renaming moves continuations only, so the two renamings of the body
   commute. Code the same up to bound names: the comparison of the two
   pieces of code, with their older versions forgotten, accepts them;
   the comparison that does not read the older version
   (FlambdaCompareAnyVersionProofs.v) then lets the binding of the one
   replace the binding of the other, in a static environment or in a
   [Let_static], and the call is inlined at the second code. A body
   that refines another: the two inlined terms are one context of
   [Let]s around the two bodies renamed by one renaming, and a
   renaming and such a context keep the refinement. *)

From Stdlib Require Import ZArith List Bool Setoid.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaBindersSpec FlambdaBindersProofs FlambdaFreeNamesSpec
  FlambdaFreeNamesProofs FlambdaContextSpec FlambdaContextProofs
  FlambdaNominalSpec FlambdaNominalProofs FlambdaAlphaSpec FlambdaAlphaProofs
  FlambdaInlineSpec FlambdaFreshQuantifierSpec FlambdaFreshQuantifierProofs
  FlambdaFreshBindersSpec FlambdaAlphaFreshSpec FlambdaAlphaFreshProofs
  FlambdaCompareSpec FlambdaCompareProofs FlambdaCompareAlphaSpec
  FlambdaCompareAlphaProofs FlambdaInlineFreshSpec FlambdaInlineFreshProofs
  FlambdaForgetVersionsSpec FlambdaForgetVersionsProofs
  FlambdaForgetVersionsRenameProofs FlambdaCompareAnyVersionProofs
  FlambdaEquivarianceSpec FlambdaEquivarianceProofs FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaExitWorldActionsSpec
  FlambdaExitWorldActionsProofs FlambdaLocationsSpec
  FlambdaLocationsMachineSpec FlambdaRefinesModuloSpec
  FlambdaRefinesModuloProofs FlambdaContextModuloProofs
  FlambdaInlineOtherCodeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two continuations of the code renamed first                          *)
(* ======================================================================== *)

Section Continuations_first.

Variable rho : renaming.

Hypothesis Hrho : ∀ x : variable, rename_variable rho x = x.

(* [rho] leaves a list of variables as it is. *)
Lemma map_fixed_variables (xs : list variable) :
  map (rename_variable rho) xs = xs.
Proof. rewrite (map_ext _ (fun x => x) Hrho). apply map_id. Qed.

(* The code renamed by [rho] has the variables of the code. *)
Lemma renamed_code_variables (c : code) :
  code_variables (rename_code rho c) = code_variables c.
Proof.
  destruct c as [params my_closure ret exn metadata body].
  unfold code_variables. cbn [rename_code code_my_closure code_params].
  rewrite Hrho, map_fixed_variables. reflexivity.
Qed.

(* A swap of variables commutes with [rho], which moves continuations
   only. *)
Lemma swap_commutes (xs ys : list variable) (e : expr) :
  rename_expr (swap_variables xs ys) (rename_expr rho e)
  = rename_expr rho (rename_expr (swap_variables xs ys) e).
Proof.
  rewrite <- !rename_expr_compose. apply rename_expr_ext.
  - intros x. rewrite !rename_variable_compose, !Hrho. reflexivity.
  - intros k. rewrite !rename_continuation_compose. reflexivity.
Qed.

End Continuations_first.

Theorem inlined_at_renamed_code : inlined_at_renamed_code_statement.
Proof.
  intros fresh c r rho ap Hrho.
  unfold inlined_at, open_code. rewrite (renamed_code_variables rho Hrho c).
  destruct c as [params my_closure ret exn metadata body].
  unfold inlined_body.
  cbn [rename_code code_my_closure code_params code_params_kinds
    code_params_arity code_body].
  rewrite (Hrho my_closure), (map_fixed_variables rho Hrho params),
    (swap_commutes rho Hrho), rename_expr_compose.
  reflexivity.
Qed.

Theorem inlinable_at_fresh_renamed_code :
  inlinable_at_fresh_renamed_code_statement.
Proof.
  intros ap c r rho Hrho.
  assert (Hfix :
    (∀ x : variable, rename_variable r x = x)
    <-> (∀ x : variable, rename_variable (compose_renaming r rho) x = x)).
  { split; intros Hfixed x.
    - rewrite rename_variable_compose, Hrho. apply Hfixed.
    - specialize (Hfixed x).
      rewrite rename_variable_compose, Hrho in Hfixed. exact Hfixed. }
  pose proof (code_is_closed_renamed rho c) as Hclosed.
  pose proof (renamed_code_variables rho Hrho c) as Hvariables.
  destruct c as [params my_closure ret exn metadata body].
  unfold inlinable_at_fresh. rewrite Hclosed, Hvariables, Hfix.
  cbn [rename_code code_return_continuation code_exn_continuation
    code_params code_params_arity code_body code_is_tupled].
  rewrite length_map, rename_binds_statics, !rename_continuation_compose.
  reflexivity.
Qed.

(* ======================================================================== *)
(* Code that is the same up to bound names                                  *)
(* ======================================================================== *)

(* The names that a permutation moves are among those of its pairs. *)
Lemma moved_combine (xs : list positive) :
  ∀ (zs : list positive) (y : positive),
    In y (moved (combine xs zs)) -> In y xs ∨ In y zs.
Proof.
  induction xs as [ | a xs IH]; intros [ | b zs] y Hin;
    cbn [combine moved In] in Hin; try contradiction.
  destruct Hin as [<- | [<- | Hin]];
    [ left; left; reflexivity | right; left; reflexivity | ].
  destruct (IH zs y Hin) as [Hxs | Hzs];
    [ left; right; exact Hxs | right; right; exact Hzs ].
Qed.

(* The swap of the names [xs] with fresh names [zs] takes each name of
   [xs] to one of [zs], also where [xs] repeats a name. *)
Lemma permute_combine_into (xs : list positive) :
  ∀ (zs : list positive) (x : positive),
    length zs = length xs ->
    distinct_outside xs zs ->
    among x xs = true ->
    among (permute (combine xs zs) x) zs = true.
Proof.
  induction xs as [ | a xs IH]; intros zs x Hlength Houtside Hx;
    [ cbn in Hx; discriminate Hx | ].
  destruct zs as [ | b zs]; [ discriminate Hlength | ].
  injection Hlength as Hlength.
  destruct Houtside as [Hdistinct Houtside].
  cbn [distinct] in Hdistinct.
  apply andb_true_iff in Hdistinct as [Hb Hdistinct].
  apply negb_true_iff in Hb.
  (* A name of [b :: zs] is not one of [a :: xs]. *)
  assert (Hother : ∀ name : positive,
    among name (b :: zs) = true -> Pos.eqb name a = false
                                   ∧ among name xs = false).
  { intros name Hname. pose proof (Houtside name Hname) as Hnot.
    rewrite among_cons in Hnot. apply orb_false_iff in Hnot. exact Hnot. }
  assert (Hrest : distinct_outside xs zs).
  { split; [ exact Hdistinct | ]. intros name Hname.
    apply Hother. rewrite among_cons, Hname. apply orb_true_r. }
  cbn [combine permute].
  destruct (among x xs) eqn:Hxs.
  - pose proof (IH zs x Hlength Hrest Hxs) as Hz.
    set (z := permute (combine xs zs) x) in *.
    assert (Hin : among z (b :: zs) = true)
      by (rewrite among_cons, Hz; apply orb_true_r).
    destruct (Hother z Hin) as [Hza _].
    assert (Hzb : Pos.eqb z b = false).
    { destruct (Pos.eqb_spec z b) as [-> | _]; [ congruence | reflexivity ]. }
    unfold swap. rewrite Hza, Hzb. exact Hin.
  - rewrite among_cons, Hxs, orb_false_r in Hx. apply Pos.eqb_eq in Hx.
    subst x. rewrite permute_not_moved.
    + unfold swap. rewrite Pos.eqb_refl, among_cons, Pos.eqb_refl.
      reflexivity.
    + intros Hin. apply moved_combine in Hin as [Hin | Hin];
        apply among_In in Hin; [ congruence | ].
      assert (Hin' : among a (b :: zs) = true)
        by (rewrite among_cons, Hin; apply orb_true_r).
      destruct (Hother a Hin') as [Hnot _].
      rewrite Pos.eqb_refl in Hnot. discriminate Hnot.
Qed.

(* A permutation [q] carries a swap to the swap of the images. *)
Lemma swap_conjugate (q : permutation) (a b y : positive) :
  swap (permute q a) (permute q b) (permute q y) = permute q (swap a b y).
Proof.
  unfold swap. rewrite !permute_eqb.
  destruct (Pos.eqb y a); [ reflexivity | ].
  destruct (Pos.eqb y b); reflexivity.
Qed.

Lemma permute_conjugate (q p : permutation) (x : positive) :
  permute (map (fun '(a, b) => (permute q a, permute q b)) p) (permute q x)
  = permute q (permute p x).
Proof.
  induction p as [ | [a b] p IH]; cbn [map permute]; [ reflexivity | ].
  rewrite IH. apply swap_conjugate.
Qed.

(* The pairs of names renamed by [q] with fresh names that [q] fixes
   are the pairs renamed. *)
Lemma combine_fixed (q : permutation) (xs : list positive) :
  ∀ zs : list positive,
    (∀ z : positive, among z zs = true -> permute q z = z) ->
    combine (map (permute q) xs) zs
    = map (fun '(a, b) => (permute q a, permute q b)) (combine xs zs).
Proof.
  induction xs as [ | a xs IH]; intros [ | b zs] Hfixed; cbn [map combine];
    try reflexivity.
  rewrite (Hfixed b) by (rewrite among_cons, Pos.eqb_refl; reflexivity).
  rewrite IH; [ reflexivity | ]. intros z Hz. apply Hfixed.
  rewrite among_cons, Hz. apply orb_true_r.
Qed.

(* Opening the names [xs], renamed by [q], at fresh names that [q]
   fixes is opening [xs] at them, on a name of [xs]. *)
Lemma permute_opened (q : permutation) (xs zs : list positive)
    (x : positive) :
  length zs = length xs ->
  distinct_outside xs zs ->
  (∀ z : positive, among z zs = true -> permute q z = z) ->
  among x xs = true ->
  permute (combine (map (permute q) xs) zs) (permute q x)
  = permute (combine xs zs) x.
Proof.
  intros Hlength Houtside Hfixed Hx.
  rewrite (combine_fixed q xs zs Hfixed), permute_conjugate.
  apply Hfixed, permute_combine_into; assumption.
Qed.

(* Fresh names outside those that a permutation moves are fixed by it. *)
Lemma fresh_fixed (q : permutation) (zs : list positive) :
  distinct_outside (moved q) zs ->
  ∀ z : positive, among z zs = true -> permute q z = z.
Proof.
  intros [_ Hnot] z Hz. apply permute_not_moved. intros Hin.
  apply among_In in Hin. rewrite (Hnot z Hz) in Hin. discriminate Hin.
Qed.

(* At fresh names that the renaming fixes, opening the renamed code is
   opening the code: the two renamings of the body agree on its free
   names, which are binders of the code. *)
Theorem alpha_code_renamed : alpha_code_renamed_statement.
Proof.
  intros r c Hclosed.
  pose proof (closed_code_variables c) as Hvariables.
  destruct (proj1 (closed_code c) Hclosed) as [Hamong Hclosed_body].
  unfold names_among in Hamong.
  apply andb_true_iff in Hamong as [_ Hamong_continuations].
  destruct c as [params my_closure ret exn metadata body].
  cbn [rename_code alpha_code].
  split; [ symmetry; apply length_map | ]. split; [ reflexivity | ].
  exists ((my_closure :: params) ++ moved (variable_permutation r)).
  intros zs Hcount Houtside.
  apply distinct_outside_app in Houtside as [Houtside Hmoved].
  exists ([ret; exn] ++ moved (continuation_permutation r)).
  intros zks Hcount' Houtside'.
  apply distinct_outside_app in Houtside' as [Houtside' Hmoved'].
  rewrite <- rename_expr_compose.
  apply alpha_renamings_agree; [ exact Hclosed_body | | ].
  - intros x Hx. apply (var_free_agrees x _ Hclosed_body) in Hx.
    apply (Hvariables x Hclosed) in Hx.
    rewrite rename_variable_compose.
    exact
      (eq_sym
         (permute_opened (variable_permutation r) (my_closure :: params) zs
            x Hcount Houtside (fresh_fixed _ zs Hmoved) Hx)).
  - intros k Hk. apply (cont_free_agrees k _ Hclosed_body) in Hk.
    apply (proj1 (all_among _ _) Hamong_continuations) in Hk.
    rewrite rename_continuation_compose.
    exact
      (eq_sym
         (permute_opened (continuation_permutation r) [ret; exn] zks k
            Hcount' Houtside' (fresh_fixed _ zks Hmoved') Hk)).
Qed.

Theorem code_eqb_iff_alpha_code : code_eqb_iff_alpha_code_statement.
Proof.
  intros c c' Hclosed Hclosed' Hdistinct Hdistinct'. split.
  - apply code_eqb_alpha_code; assumption.
  - intros Halpha.
    pose proof
      (alpha_code_bound c c' Hclosed Hclosed' Hdistinct Hdistinct' Halpha
         [] 1%positive [] Invalid)
      as Hbound.
    apply alpha_equivalent_accepted in Hbound.
    cbn [expr_eqb] in Hbound.
    apply andb_true_iff in Hbound as [Hgroup _].
    apply forall2b_middle in Hgroup. cbn [binding_eqb] in Hgroup.
    apply andb_true_iff in Hgroup as [_ Hcode]. exact Hcode.
Qed.

(* [forget_versions] on a context: the metadata of the code of the
   context state no older version. *)
Fixpoint forget_versions_context (c : context) : context :=
  match c with
  | Hole => Hole
  | Let_body x kind d body => Let_body x kind d (forget_versions_context body)
  | Let_set_of_closures_body bound_vars decls slots body =>
    Let_set_of_closures_body bound_vars decls slots
      (forget_versions_context body)
  | Let_static_body bindings body =>
    Let_static_body (map forget_versions_binding bindings)
      (forget_versions_context body)
  | Let_static_code before id params my_closure ret exn metadata code_body
      after body =>
    Let_static_code (map forget_versions_binding before) id params my_closure
      ret exn (no_older_version metadata) (forget_versions_context code_body)
      (map forget_versions_binding after) (forget_versions body)
  | Let_cont_non_recursive_body k h body =>
    Let_cont_non_recursive_body k (forget_versions_handler h)
      (forget_versions_context body)
  | Let_cont_non_recursive_handler k params metadata handler body =>
    Let_cont_non_recursive_handler k params metadata
      (forget_versions_context handler) (forget_versions body)
  | Let_cont_recursive_body handlers body =>
    Let_cont_recursive_body
      (map (fun '(k, h) => (k, forget_versions_handler h)) handlers)
      (forget_versions_context body)
  | Let_cont_recursive_handler before k params metadata handler after body =>
    Let_cont_recursive_handler
      (map (fun '(k, h) => (k, forget_versions_handler h)) before) k params
      metadata (forget_versions_context handler)
      (map (fun '(k, h) => (k, forget_versions_handler h)) after)
      (forget_versions body)
  end.

(* [forget_versions] goes into the hole of a context. *)
Lemma forget_versions_plug (c : context) (e : expr) :
  forget_versions (plug c e)
  = plug (forget_versions_context c) (forget_versions e).
Proof.
  induction c
    as [ | x kind d c IH | bound_vars decls slots c IH | bindings c IH
       | before id params my_closure ret exn metadata c IH after body
       | k h c IH | k params metadata c IH body | handlers c IH
       | before k params metadata c IH after body ];
    simpl; rewrite ?IH; try reflexivity.
  - rewrite map_app. simpl. rewrite IH. reflexivity.
  - rewrite map_app. simpl. rewrite IH. reflexivity.
Qed.

(* Alpha-equivalent terms are alpha-equivalent with their older versions
   forgotten: by induction on the rules, each of which [forget_versions]
   keeps. *)
Lemma alpha_equivalent_forget_versions (e e' : expr) :
  alpha_equivalent e e' ->
  alpha_equivalent (forget_versions e) (forget_versions e').
Proof.
  intros Halpha.
  induction Halpha
    as [ e | e e' _ IH | e e' e'' _ IH _ IH' | c e e' _ IH
       | r e Hclosed Hfixes | r x kind d body Hclosed Hfixes
       | r bound_vars decls slots body Hclosed Hfixes
       | r k h body Hclosed Hfixes
       | r k params metadata handler body Hclosed Hfixes
       | r before k params metadata handler after body Hclosed Hfixes
       | r before id c after body Hclosed ].
  - apply Alpha_refl.
  - apply Alpha_sym, IH.
  - exact (Alpha_trans _ _ _ IH IH').
  - rewrite !forget_versions_plug. apply Alpha_context, IH.
  - rewrite forget_versions_renamed. apply Alpha_rename.
    + rewrite forget_versions_code_closed. exact Hclosed.
    + rewrite forget_versions_free_variables,
        forget_versions_free_continuations.
      exact Hfixes.
  - simpl. rewrite forget_versions_renamed. apply Alpha_let.
    + rewrite forget_versions_code_closed. exact Hclosed.
    + rewrite forget_versions_free_variables,
        forget_versions_free_continuations.
      exact Hfixes.
  - simpl. rewrite forget_versions_renamed. apply Alpha_let_set.
    + rewrite forget_versions_code_closed. exact Hclosed.
    + rewrite forget_versions_free_variables,
        forget_versions_free_continuations.
      exact Hfixes.
  - simpl. rewrite forget_versions_renamed. apply Alpha_let_cont.
    + rewrite forget_versions_code_closed. exact Hclosed.
    + rewrite forget_versions_free_variables,
        forget_versions_free_continuations.
      exact Hfixes.
  - simpl. rewrite forget_versions_renamed.
    apply (Alpha_handler r k params metadata (forget_versions handler)).
    + rewrite forget_versions_code_closed. exact Hclosed.
    + cbn [free_variables_of_handler].
      rewrite forget_versions_free_variables,
        forget_versions_free_continuations.
      exact Hfixes.
  - simpl. rewrite !map_app. simpl. rewrite forget_versions_renamed.
    apply (Alpha_recursive_handler r _ k params metadata
             (forget_versions handler)).
    + rewrite forget_versions_code_closed. exact Hclosed.
    + cbn [free_variables_of_handler].
      rewrite forget_versions_free_variables,
        forget_versions_free_continuations.
      exact Hfixes.
  - simpl. rewrite !map_app. simpl. rewrite forget_versions_code_renamed.
    apply Alpha_code. rewrite forget_versions_code_is_closed. exact Hclosed.
Qed.

Theorem alpha_code_forget_versions : alpha_code_forget_versions_statement.
Proof.
  intros [params my_closure ret exn metadata body]
    [params' my_closure' ret' exn' metadata' body'] Halpha.
  cbn [forget_versions_code alpha_code] in *.
  destruct Halpha as (Hlength & Hmetadata & avoid & Hfresh).
  split; [ exact Hlength | ].
  split; [ rewrite Hmetadata; reflexivity | ].
  exists avoid. intros fresh Hcount Houtside.
  destruct (Hfresh fresh Hcount Houtside) as [avoid' Hfresh'].
  exists avoid'. intros fresh_continuations Hcount' Houtside'.
  rewrite <- !forget_versions_renamed.
  apply alpha_equivalent_forget_versions, Hfresh'; assumption.
Qed.

(* ======================================================================== *)
(* A call inlined at code the same up to bound names                        *)
(* ======================================================================== *)

(* [forget_versions] leaves the binders of a term as they are. *)
Fixpoint forget_versions_binders_distinct (e : expr) :
  binders_distinct (forget_versions e) = binders_distinct e
with forget_versions_handler_binders_distinct (h : continuation_handler) :
  handler_binders_distinct (forget_versions_handler h)
  = handler_binders_distinct h
with forget_versions_binding_binders_distinct (binding : static_binding) :
  binding_binders_distinct (forget_versions_binding binding)
  = binding_binders_distinct binding
with forget_versions_code_binders_distinct (c : code) :
  code_binders_distinct (forget_versions_code c) = code_binders_distinct c.
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      cbn [forget_versions binders_distinct]; try reflexivity.
    + apply forget_versions_binders_distinct.
    + rewrite forget_versions_binders_distinct. reflexivity.
    + rewrite forget_versions_binders_distinct. f_equal.
      induction bindings as [ | binding bindings IH]; cbn [map forallb];
        [ reflexivity | ].
      rewrite forget_versions_binding_binders_distinct, IH. reflexivity.
    + rewrite forget_versions_handler_binders_distinct,
        forget_versions_binders_distinct.
      reflexivity.
    + rewrite map_fst_forget, forget_versions_binders_distinct.
      assert (Hall :
        forallb (fun '(_, h) => handler_binders_distinct h)
          (map (fun '(k, h) => (k, forget_versions_handler h)) handlers)
        = forallb (fun '(_, h) => handler_binders_distinct h) handlers).
      { clear body.
        induction handlers as [ | [k h] handlers IH]; cbn [map forallb];
          [ reflexivity | ].
        rewrite forget_versions_handler_binders_distinct, IH.
        reflexivity. }
      rewrite Hall. destruct handlers; reflexivity.
  - destruct h as [params metadata handler].
    cbn [forget_versions_handler handler_binders_distinct].
    rewrite forget_versions_binders_distinct. reflexivity.
  - destruct binding as [id c | id | sym const];
      cbn [forget_versions_binding binding_binders_distinct];
      [ apply forget_versions_code_binders_distinct | reflexivity
      | reflexivity ].
  - destruct c as [params my_closure ret exn metadata body].
    cbn [forget_versions_code code_binders_distinct].
    rewrite forget_versions_binders_distinct. reflexivity.
Qed.

(* Code that is closed, whose binders repeat no name and that is the
   same as other such code up to bound names once the older versions
   are forgotten: the comparison accepts the two with their older
   versions forgotten. *)
Lemma forgotten_code_eqb (c c' : code) :
  code_is_closed c = true ->
  code_is_closed c' = true ->
  code_binders_distinct c = true ->
  code_binders_distinct c' = true ->
  alpha_code (forget_versions_code c) (forget_versions_code c') ->
  code_eqb (forget_versions_code c) (forget_versions_code c') = true.
Proof.
  intros Hclosed Hclosed' Hdistinct Hdistinct' Halpha.
  apply code_eqb_iff_alpha_code;
    rewrite ?forget_versions_code_is_closed,
      ?forget_versions_code_binders_distinct;
    assumption.
Qed.

(* [expr_refines] is transitive. *)
Lemma expr_refines_chain (e1 e2 e3 : expr) :
  expr_refines e1 e2 -> expr_refines e2 e3 -> expr_refines e1 e3.
Proof.
  intros Hfirst Hsecond vars conts statics hp rd.
  exact (refines_trans _ _ _ (Hfirst vars conts statics hp rd)
           (Hsecond vars conts statics hp rd)).
Qed.

(* Where the comparison that does not read the older version accepts
   [d] against [d'], the binding of [d'] refines the binding of [d]
   around any term. *)
Lemma let_code_says_any (called : code_id) (d d' : code) (e : expr) :
  code_says_any d d' = true ->
  expr_refines (Let_static [Bind_code called d] e)
    (Let_static [Bind_code called d'] e).
Proof.
  intros Hsays. apply expr_says_any_sound.
  cbn [expr_says_any forall2b binding_says_any].
  rewrite Pos.eqb_refl, Hsays,
    (expr_eqb_says_any [] [] e e
       (expr_eqb_refl e [] [] reflexive_map_nil reflexive_map_nil)).
  reflexivity.
Qed.

(* Where the comparison accepts [d] against [d'] with their older
   versions forgotten, the binding of [d'] refines the binding of [d]. *)
Lemma let_code_forgotten (called : code_id) (d d' : code) (e : expr) :
  code_eqb (forget_versions_code d) (forget_versions_code d') = true ->
  expr_refines (Let_static [Bind_code called d] e)
    (Let_static [Bind_code called d'] e).
Proof.
  intros Heq.
  apply (expr_refines_chain _
           (Let_static [Bind_code called (forget_versions_code d)] e));
    [ apply let_code_says_any, code_says_forget | ].
  apply (expr_refines_chain _
           (Let_static [Bind_code called (forget_versions_code d')] e));
    [ apply let_code_says_any, code_eqb_says_any, Heq | ].
  apply let_code_says_any, forget_code_says.
Qed.

Theorem inline_at_alpha_code : inline_at_alpha_code_statement.
Proof.
  intros ap called c c' r fresh Hkind Hclosed Hdistinct Hdistinct' Halpha
    Hinlinable Hlength Houtside.
  pose proof Hinlinable as (Hclosed' & _).
  pose proof
    (forgotten_code_eqb c c' Hclosed Hclosed' Hdistinct Hdistinct' Halpha)
    as Heq.
  apply (expr_refines_chain _ (Let_static [Bind_code called c'] (Apply ap)));
    [ apply let_code_forgotten, Heq | ].
  apply (expr_refines_chain _
           (Let_static [Bind_code called c'] (inlined_at fresh c' r ap)));
    [ apply (inline_at ap called c' r fresh); assumption | ].
  apply let_code_forgotten, code_eqb_flip, Heq.
Qed.

(* The static environment with the first binding of [called] bound to
   [d] in its place. *)
Definition statics_with (called : code_id) (d : code) (statics : static_env)
    : static_env :=
  Static_env (replace_code called d (static_code statics))
    (static_values statics).

(* Code bound in place of itself leaves the list as it is. *)
Lemma replace_code_found (called : code_id) (c : code)
    (codes : list (code_id * code)) :
  lookup called codes = Some c -> replace_code called c codes = codes.
Proof.
  induction codes as [ | [id first] codes IH]; cbn [lookup replace_code];
    [ discriminate | ].
  destruct (Pos.eqb called id); intros Hcode.
  - injection Hcode as ->. reflexivity.
  - rewrite (IH Hcode). reflexivity.
Qed.

(* The comparison that does not read the older version accepts a list
   of code against itself. *)
Lemma codes_ordered_same (codes : list (code_id * code)) :
  Forall2
    (fun ic ic' => fst ic = fst ic' ∧ code_says_any (snd ic) (snd ic') = true)
    codes codes.
Proof.
  induction codes as [ | ic codes IH]; constructor; [ | exact IH ].
  split; [ reflexivity | apply code_eqb_says_any, code_eqb_refl ].
Qed.

(* It accepts the list with [d'] in place of the first binding of
   [called] against the list with [d] there, where it accepts [d']
   against [d]. *)
Lemma replace_codes_ordered (called : code_id) (d d' : code)
    (codes : list (code_id * code)) :
  code_says_any d d' = true ->
  Forall2
    (fun ic ic' => fst ic = fst ic' ∧ code_says_any (snd ic) (snd ic') = true)
    (replace_code called d codes) (replace_code called d' codes).
Proof.
  intros Hsays.
  induction codes as [ | [id first] codes IH]; cbn [replace_code];
    [ constructor | ].
  destruct (Pos.eqb called id).
  - constructor; [ split; [ reflexivity | exact Hsays ] | ].
    apply codes_ordered_same.
  - constructor; [ | exact IH ].
    split; [ reflexivity | apply code_eqb_says_any, code_eqb_refl ].
Qed.

(* Where the comparison that does not read the older version accepts
   [d] against [d'], a state under the static environment with [d']
   refines the state under the one with [d]. *)
Lemma statics_with_refines (called : code_id) (d d' : code) (e : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  code_says_any d d' = true ->
  refines (State e vars conts (statics_with called d statics) hp rd)
    (State e vars conts (statics_with called d' statics) hp rd).
Proof.
  intros Hsays. apply ordered_refines. apply (State_ordered [] []).
  - apply expr_eqb_says_any, expr_eqb_refl; apply reflexive_map_nil.
  - apply envs_match_same.
  - apply conts_ordered_same.
  - unfold statics_with. split; cbn [static_code static_values];
      [ apply replace_codes_ordered, Hsays | reflexivity ].
Qed.

(* The same where the comparison accepts the two with their older
   versions forgotten. *)
Lemma statics_forgotten_refines (called : code_id) (d d' : code) (e : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  code_eqb (forget_versions_code d) (forget_versions_code d') = true ->
  refines (State e vars conts (statics_with called d statics) hp rd)
    (State e vars conts (statics_with called d' statics) hp rd).
Proof.
  intros Heq.
  apply (refines_trans _
           (State e vars conts
              (statics_with called (forget_versions_code d) statics) hp rd));
    [ apply statics_with_refines, code_says_forget | ].
  apply (refines_trans _
           (State e vars conts
              (statics_with called (forget_versions_code d') statics) hp rd));
    [ apply statics_with_refines, code_eqb_says_any, Heq | ].
  apply statics_with_refines, forget_code_says.
Qed.

Theorem inline_at_alpha_code_state : inline_at_alpha_code_state_statement.
Proof.
  intros ap called c c' r fresh vars conts statics hp rd Hkind Hcode Hclosed
    Hdistinct Hdistinct' Halpha Hinlinable Hlength Houtside.
  pose proof Hinlinable as (Hclosed' & _).
  pose proof
    (forgotten_code_eqb c c' Hclosed Hclosed' Hdistinct Hdistinct' Halpha)
    as Heq.
  assert (Hsame : statics_with called c statics = statics).
  { unfold statics_with. rewrite (replace_code_found called c _ Hcode).
    destruct statics; reflexivity. }
  apply (refines_trans _
           (State (Apply ap) vars conts (statics_with called c' statics) hp
              rd)).
  { rewrite <- Hsame at 1. apply statics_forgotten_refines, Heq. }
  apply (refines_trans _
           (State (inlined_at fresh c' r ap) vars conts
              (statics_with called c' statics) hp rd)).
  { apply (inline_at_state ap called c' r fresh); try assumption.
    exact (lookup_replace_code called c c' _ Hcode). }
  rewrite <- Hsame at 2.
  apply statics_forgotten_refines, code_eqb_flip, Heq.
Qed.

(* ======================================================================== *)
(* A call inlined at code whose body refines the body of the code called    *)
(* ======================================================================== *)

(* The context that inlining puts around the body renamed: the [Let] of
   the variable for [my_closure], where the call has a callee, and the
   [Let]s of the parameters. *)
Definition inlined_context (fresh : list variable) (c : code)
    (ap : apply_expr) : context :=
  let params :=
    let_params_context (code_params (open_code fresh c))
      (code_params_kinds c) (ap_args ap)
  in
  match ap_callee ap with
  | Some callee =>
    Let_body (code_my_closure (open_code fresh c)) Value (Simple callee)
      params
  | None => params
  end.

(* The inlined term is that context around the body, renamed. *)
Lemma inlined_at_plug (fresh : list variable) (c : code) (r : renaming)
    (ap : apply_expr) :
  inlined_at fresh c r ap
  = plug (inlined_context fresh c ap)
      (rename_expr r
         (rename_expr (swap_variables (code_variables c) fresh)
            (code_body c))).
Proof.
  unfold inlined_at, inlined_body, inlined_context. cbv zeta.
  rewrite open_code_kinds, open_code_body.
  destruct (ap_callee ap) as [callee | ]; cbn [plug];
    rewrite plug_let_params; reflexivity.
Qed.

(* A context that is only [Let]s. *)
Fixpoint only_lets (c : context) : Prop :=
  match c with
  | Hole => True
  | Let_body _ _ _ c => only_lets c
  | _ => False
  end.

(* The contexts of the [Let]s of the parameters, and of inlining, are
   only [Let]s, and their holes run once. *)
Lemma let_params_context_lets (params : list variable) :
  ∀ (kinds : list flambda_kind) (args : list simple),
    only_lets (let_params_context params kinds args).
Proof.
  induction params as [ | param params IH]; intros kinds [ | arg args];
    cbn [let_params_context only_lets]; try exact I.
  apply IH.
Qed.

Lemma inlined_context_lets (fresh : list variable) (c : code)
    (ap : apply_expr) :
  only_lets (inlined_context fresh c ap).
Proof.
  unfold inlined_context. cbv zeta.
  destruct (ap_callee ap); cbn [only_lets]; apply let_params_context_lets.
Qed.

Lemma lets_run_once (c : context) :
  only_lets c -> hole_runs_many_times c = false.
Proof.
  induction c; cbn [only_lets hole_runs_many_times]; try contradiction;
    [ reflexivity | exact IHc ].
Qed.

(* A context of [Let]s keeps the refinement at any relation between
   worlds: the two states take the same step, or both are undefined. *)
Lemma lets_refine_world (R : exit_world -> exit_world -> Prop)
    (c : context) (source target : expr) :
  only_lets c ->
  expr_refines_world R source target ->
  expr_refines_world R (plug c source) (plug c target).
Proof.
  intros Hlets Hrefines.
  induction c as [ | x kind d c IH | | | | | | | ];
    cbn [only_lets] in Hlets; try contradiction; cbn [plug];
    [ exact Hrefines | ].
  intros vars conts statics hp rd Hbound.
  apply refines_world_by_step; [ exact Hbound | | ].
  - intros source' Hstep Hbound'. rewrite step_let_exec in Hstep |- *.
    destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ];
      [ | discriminate ].
    destruct (kind_eqb (kind_of_value v) kind); [ | discriminate ].
    injection Hstep as <-. eexists. split; [ reflexivity | ].
    apply IH; [ exact Hlets | exact Hbound' ].
  - intros k vs hp' rd'. rewrite step_let_exec.
    destruct (exec_named statics hp rd vars d) as [[[v hp''] rd''] | ];
      [ destruct (kind_eqb (kind_of_value v) kind) | ]; discriminate.
Qed.

(* Two pieces of code with the same binders and the same kinds of
   parameters are inlined in the same context. *)
Lemma inlined_context_kinds (fresh : list variable) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata metadata' : code_metadata) (body body' : expr)
    (ap : apply_expr) :
  code_params_kinds (Code params my_closure ret exn metadata' body')
  = code_params_kinds (Code params my_closure ret exn metadata body) ->
  inlined_context fresh (Code params my_closure ret exn metadata' body') ap
  = inlined_context fresh (Code params my_closure ret exn metadata body) ap.
Proof.
  intros Hkinds. unfold inlined_context. rewrite Hkinds. reflexivity.
Qed.

(* The locations of a state do not change when it is renamed. *)
Lemma locations_of_env_renamed (q : renaming) (vars : env) :
  locations_of_env (rename_env q vars) = locations_of_env vars.
Proof.
  unfold locations_of_env, rename_env.
  induction vars as [ | [x v] vars IH]; simpl; [ reflexivity | ].
  rewrite IH. reflexivity.
Qed.

Fixpoint locations_of_cont_value_renamed (q : renaming) (c : cont_value) :
  locations_of_cont_value (rename_cont_value q c)
  = locations_of_cont_value c.
Proof.
  destruct c
    as [h vars conts recursive | k | c extra
       | remaining remaining_arity return_arity return_to exn_to
       | kinds return_to];
    cbn [rename_cont_value locations_of_cont_value].
  - rewrite locations_of_env_renamed. f_equal.
    induction conts as [ | [k c] conts IH]; simpl; [ reflexivity | ].
    rewrite (locations_of_cont_value_renamed q c), IH. reflexivity.
  - reflexivity.
  - rewrite (locations_of_cont_value_renamed q c). reflexivity.
  - rewrite (locations_of_cont_value_renamed q return_to),
      (locations_of_cont_value_renamed q exn_to).
    reflexivity.
  - apply locations_of_cont_value_renamed.
Qed.

Lemma locations_of_cont_env_renamed (q : renaming) (conts : cont_env) :
  locations_of_cont_env (rename_cont_env q conts)
  = locations_of_cont_env conts.
Proof.
  unfold locations_of_cont_env, rename_cont_env.
  induction conts as [ | [k c] conts IH]; simpl; [ reflexivity | ].
  rewrite locations_of_cont_value_renamed, IH. reflexivity.
Qed.

Lemma state_locations_bound_renamed (q : renaming) (s : state) :
  state_locations_bound (rename_state q s) -> state_locations_bound s.
Proof.
  destruct s as [e vars conts statics hp rd].
  unfold state_locations_bound, locations_of_state, rename_state.
  cbn [state_expr state_vars state_conts state_statics state_heap
    state_reads].
  rewrite locations_of_env_renamed, locations_of_cont_env_renamed.
  intros Hbound. exact Hbound.
Qed.

(* A renaming keeps the refinement modulo a comparison of exits, which
   reads no name. *)
Lemma expr_refines_modulo_renamed (E : exit_comparison) (q : renaming)
    (e e' : expr) :
  expr_refines_modulo E e e' ->
  expr_refines_modulo E (rename_expr q e) (rename_expr q e').
Proof.
  intros Hrefines vars conts statics hp rd Hbound.
  assert (Hstate : ∀ f : expr,
    rename_state q
      (State f (rename_env (inverse_renaming q) vars)
         (rename_cont_env (inverse_renaming q) conts)
         (rename_static_env (inverse_renaming q) statics) hp rd)
    = State (rename_expr q f) vars conts statics hp rd).
  { intros f.
    pose proof
      (proj2
         (rename_state_inverse q
            (State (rename_expr q f) vars conts statics hp rd)))
      as Hinverse.
    unfold rename_state at 2 in Hinverse.
    cbn [state_expr state_vars state_conts state_statics state_heap
      state_reads] in Hinverse.
    rewrite rename_expr_inverse in Hinverse. exact Hinverse. }
  rewrite <- !Hstate. rewrite <- Hstate in Hbound.
  apply refines_world_kept.
  - intros w w' [Hcont Hcompare]. split; [ | exact Hcompare ].
    cbn [rename_exit_world exit_cont]. rewrite Hcont. reflexivity.
  - apply Hrefines. exact (state_locations_bound_renamed q _ Hbound).
Qed.

(* A refinement followed by a refinement modulo [E] is a refinement
   modulo [E], whatever [E] is. *)
Lemma refines_then_modulo (E : exit_comparison) (s1 s2 s3 : state) :
  refines s1 s2 -> refines_modulo E s2 s3 -> refines_modulo E s1 s3.
Proof.
  intros Hfirst Hsecond.
  apply (refines_world_weaken
           (fun w w'' =>
              ∃ w' : exit_world, same_exit w w' ∧ worlds_modulo E w' w'')).
  - intros w w'' (w' & (Hcont & Hvalues & Hheap) & Hcont' & Hcompare).
    split; [ congruence | rewrite Hvalues, Hheap; exact Hcompare ].
  - apply (refines_world_trans same_exit (worlds_modulo E) s1 s2 s3);
      [ apply refines_world_same, Hfirst | exact Hsecond ].
Qed.

Theorem inline_at_refined_body_state : inline_at_refined_body_state_statement.
Proof.
  intros ap called params my_closure ret exn metadata metadata' body body' r
    fresh vars conts statics hp rd.
  intros c c' Hkind Hcode Hkinds Hbody Hinlinable Hlength Houtside.
  apply (refines_trans _
           (State (inlined_at fresh c r ap) vars conts statics hp rd));
    [ apply (inline_at_state ap called c r fresh); assumption | ].
  subst c c'. rewrite !inlined_at_plug, (inlined_context_kinds _ _ _ _ _ _
    _ _ _ _ Hkinds).
  cbn [code_variables code_my_closure code_params code_body].
  refine (plug_refines _ _ _ _ _ vars conts statics hp rd).
  - intros Hmany. rewrite lets_run_once in Hmany;
      [ discriminate Hmany | apply inlined_context_lets ].
  - apply expr_refines_equivariant, expr_refines_equivariant, Hbody.
Qed.

Theorem inline_at_refined_body_modulo_state :
  inline_at_refined_body_modulo_state_statement.
Proof.
  intros E ap called params my_closure ret exn metadata metadata' body body'
    r fresh vars conts statics hp rd.
  intros c c' Hkind Hcode Hkinds Hbody Hinlinable Hlength Houtside Hbound.
  apply (refines_then_modulo E _
           (State (inlined_at fresh c r ap) vars conts statics hp rd));
    [ apply (inline_at_state ap called c r fresh); assumption | ].
  subst c c'. rewrite !inlined_at_plug, (inlined_context_kinds _ _ _ _ _ _
    _ _ _ _ Hkinds).
  cbn [code_variables code_my_closure code_params code_body].
  exact
    (lets_refine_world (worlds_modulo E) _ _ _ (inlined_context_lets _ _ _)
       (expr_refines_modulo_renamed E r _ _
          (expr_refines_modulo_renamed E _ _ _ Hbody))
       vars conts statics hp rd Hbound).
Qed.
