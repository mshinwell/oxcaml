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


(* The proof of the statement (D) of SimplifyApplyContSpec.v. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of contracts
   and the premises of the statement are premises of the theorem.

   THE ORDER. 1. Rules of the monad for computations that run as a text.
   2. The meets with the subkinds, as a chain of environments, from the
   contracts of the typing environment and the premise that each meet
   of the run keeps its environment. 3. The
   text of [Continuation_uses_env.add_continuation_use]. 4. The
   accumulator's environment, and [simplify_simples]. 5. The uses after
   [DA.record_continuation_use]. 6. [simplify_apply_cont] on the side of
   Simplify. 7. The exits of the [Apply_cont] in the model. 8. (D). *)

(* ======================================================================== *)
(* Part 1                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec.
Import ListNotations.

Lemma rat_if_returns {A C : Type} (m : M A) (read : A -> C) (text : M C)
    (Q : C -> Prop) :
  runs_as_text m read text -> if_returns text Q ->
  if_returns m (fun a => Q (read a)).
Proof.
  intros H HQ n s. specialize (HQ n s). specialize (H n s).
  unfold wp, ends in *. rewrite <- H in HQ. rewrite run_bind in HQ.
  destruct (run m n s) as [a s' | e s' | ]; [ | exact I | exact I].
  rewrite run_ret in HQ. exact HQ.
Qed.

Lemma rat_ret {A C : Type} (m : M A) (read : A -> C) (c : C) :
  runs_as_text m read (ret c) -> if_returns m (fun a => read a = c).
Proof.
  intros H. apply (rat_if_returns m read (ret c) (fun x => x = c) H).
  apply if_returns_ret. reflexivity.
Qed.

(* A projection returns on every run. *)
Lemma rat_ret_returns {A C : Type} (m : M A) (read : A -> C) (c : C)
    (n : nat) (s : ocaml_state) :
  runs_as_text m read (ret c) ->
  exists a : A, run m n s = Returned a s /\ read a = c.
Proof.
  intros H. specialize (H n s). rewrite run_bind, run_ret in H.
  destruct (run m n s) as [a s' | e s' | ]; try discriminate.
  rewrite run_ret in H. injection H as <- <-. exists a. split; reflexivity.
Qed.

Lemma if_returns_try_with {P A : Type} {C : Carried P} (body : unit -> M A)
    (e : exception P) (handler : P -> M A) (Q : A -> Prop) :
  if_returns (body tt) Q -> (forall p : P, if_returns (handler p) Q) ->
  if_returns (try_with body e handler) Q.
Proof.
  intros Hb Hh n s. apply wp_try_with.
  eapply wp_weaken; [exact (Hb n s) | intros a s' Ha; exact Ha | ].
  intros x s' _. unfold handled. destruct (exn_match e x) as [p | ];
    [exact (Hh p n s') | exact I].
Qed.

Lemma if_returns_match_exn {P A B : Type} {C : Carried P}
    (body : unit -> M A) (e : exception P) (handler : P -> M B)
    (k : A -> M B) (R : A -> Prop) (Q : B -> Prop) :
  if_returns (body tt) R -> (forall p : P, if_returns (handler p) Q) ->
  (forall a : A, R a -> if_returns (k a) Q) ->
  if_returns (match_exn body e handler k) Q.
Proof.
  intros Hb Hh Hk n s. apply wp_match_exn.
  eapply wp_weaken; [exact (Hb n s) | intros a s' Ha; exact (Hk a Ha n s') | ].
  intros x s' _. unfold handled. destruct (exn_match e x) as [p | ];
    [exact (Hh p n s') | exact I].
Qed.

(* A computation that never returns. *)
Lemma if_returns_never {A : Type} (m : M A) (Q : A -> Prop) :
  (forall (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state),
     run m n s <> Returned a s') ->
  if_returns m Q.
Proof.
  intros H n s. apply wp_never_returns; [exact (H n s) | intros e s'; exact I].
Qed.

(* ======================================================================== *)
(* Part 2                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaBindingTime FlambdaTypeWellFormedSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeMeaningProofs
  FlambdaMeetEnvProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyTypingEnvContractsSpec
  SimplifyApplyContSpec.
Import ListNotations.

(* What else the types met have. *)
Lemma tag_names_alias (t : flambda_type) (c : simple) :
  get_alias_opt t = Some c -> tag_names t = [].
Proof.
  intros H. destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [h | s] | ]; try discriminate H; reflexivity.
Qed.

Lemma equation_names_alias (t : flambda_type) (c : simple) :
  get_alias_opt t = Some c -> equation_names_with_kinds t = [].
Proof.
  intros H. destruct t as [ty | ty | k ty | ty | ty];
    destruct ty as [ | [h | s] | ]; try discriminate H; reflexivity.
Qed.

Lemma no_tag_names_of_blocks (valuation : env) (t : flambda_type) :
  tag_names t = [] -> type_tags_of_blocks valuation t.
Proof. intros H x w Hx. rewrite H in Hx. destruct Hx. Qed.

Lemma type_fits_names_nothing (tenv : Typing_env.t) (t : flambda_type) :
  names_nothing t -> type_well_formed t = true -> type_fits tenv t.
Proof.
  intros (Hfv & _ & _ & Heq & Hal) Hwf. split; [exact Hwf | ].
  split; [intros x Hx; rewrite Hfv in Hx; destruct Hx | ]. split.
  - intros s k Hin. destruct (Hal s k Hin) as (c & -> & Hk). exact Hk.
  - intros n k Hin. rewrite Heq in Hin. destruct Hin.
Qed.

Lemma kind_alias_type_of (k : flambda_kind) (s : simple) :
  kind (alias_type_of k s) = k.
Proof. destruct k as [ | [ ] | | ]; reflexivity. Qed.

Lemma type_simple_in_term_alias_type (tenv : Typing_env.t)
    (nm : option FlambdaBindingTime.Name_mode.t) (s c : simple)
    (ty : flambda_type) :
  Typing_env.type_simple_in_term_exn tenv nm s = Some (Some (ty, c)) ->
  ty = alias_type_of (kind ty) c.
Proof.
  unfold Typing_env.type_simple_in_term_exn.
  intros H.
  repeat match goal with
         | H : context [match ?x with _ => _ end] |- _ =>
           destruct x eqn:?; try discriminate
         end.
  all: injection H as <- <-; rewrite kind_alias_type_of; reflexivity.
Qed.

Lemma mem_normal_none (tenv : Typing_env.t)
    (m : FlambdaBindingTime.Name_mode.t) (n : name) :
  Typing_env.mem (Some m) tenv n = true -> Typing_env.mem None tenv n = true.
Proof.
  unfold Typing_env.mem. destruct n as [x | sym]; [ | intros H; exact H].
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[? ?] | ]; [reflexivity | discriminate].
Qed.

Lemma mem_simple_normal_none (tenv : Typing_env.t) (s : simple) :
  Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv s
  = true ->
  Typing_env.mem_simple None tenv s = true.
Proof.
  destruct s as [x | sym | c]; try reflexivity; apply mem_normal_none.
Qed.

(* A simple that may occur in terms has the same value under the machine
   and under a valuation that agrees with it in terms, extended. *)
Lemma eval_in_terms (tenv : Typing_env.t) (valuation vars valuation1 : env)
    (c : simple) :
  Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv c
  = true ->
  agrees_in_terms tenv valuation vars ->
  extended_from tenv valuation valuation1 ->
  eval_simple valuation1 c = eval_simple vars c.
Proof.
  intros Hmem Hagree Hext. destruct c as [x | sym | c]; try reflexivity.
  cbn. rewrite (Hext x (mem_normal_none _ _ _ Hmem)). exact (Hagree x Hmem).
Qed.

Lemma typing_env_kept_refl (tenv : Typing_env.t) :
  typing_env_fits tenv -> typing_env_kept tenv tenv.
Proof. intros H. split; [exact H | ]. split; [auto | split; auto]. Qed.

Lemma typing_env_kept_trans (tenv1 tenv2 tenv3 : Typing_env.t) :
  typing_env_kept tenv1 tenv2 -> typing_env_kept tenv2 tenv3 ->
  typing_env_kept tenv1 tenv3.
Proof.
  intros (_ & Ht1 & Hs1 & Hm1) (Hf3 & Ht2 & Hs2 & Hm2).
  split; [exact Hf3 | ]. split; [auto | split; auto].
Qed.

Definition good_type : Type := Typing_env.t -> static_env -> env -> Prop.

(* The values of simples are of the kinds and the subkinds. *)
Definition values_fit (statics : static_env) (vars : env)
    (args : list simple) (kinds : list (flambda_kind * param_subkind))
    : Prop :=
  Forall2
    (fun s ks =>
       exists v : value,
         eval_simple vars s = Some v
         /\ kind_of_value v = fst ks
         /\ value_at statics (snd ks) v = true)
    args kinds.

Lemma values_fit_app (statics : static_env) (vars : env)
    (a1 a2 : list simple) (k1 k2 : list (flambda_kind * param_subkind)) :
  Datatypes.length a1 = Datatypes.length k1 ->
  values_fit statics vars (a1 ++ a2) (k1 ++ k2) ->
  values_fit statics vars a1 k1 /\ values_fit statics vars a2 k2.
Proof.
  revert k1. induction a1 as [ | s a1 IH]; intros [ | ks k1] Hlen H;
    try discriminate.
  - split; [constructor | exact H].
  - inversion H as [ | ? ? ? ? Hs Hrest]; subst.
    injection Hlen as Hlen. destruct (IH k1 Hlen Hrest) as [H1 H2].
    split; [constructor; assumption | exact H2].
Qed.

(* What the environment reached by the meets keeps of the first. *)
Definition chain_kept (tenv tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv tenv'
  /\ forall s : simple,
       Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv' s
       = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
           tenv s.

(* The meets with the subkinds of [kinds], for the arguments [args], from
   [tenv] to [tenv']: a valuation of a start under [tenv] where the
   arguments have values of the kinds and the subkinds is extended to
   one that satisfies [tenv'] and is [good]. *)
Definition met_chain (good : good_type) (tenv tenv' : Typing_env.t)
    (args : list simple) (kinds : list (flambda_kind * param_subkind))
    : Prop :=
  chain_kept tenv tenv'
  /\ forall (statics : static_env) (vars valuation : env),
       bound_in_terms tenv vars ->
       typing_env_satisfied_strictly statics valuation tenv ->
       agrees_in_terms tenv valuation vars ->
       good tenv statics valuation ->
       values_fit statics vars args kinds ->
       exists valuation' : env,
         typing_env_satisfied_strictly statics valuation' tenv'
         /\ extended_from tenv valuation valuation'
         /\ good tenv' statics valuation'.

Lemma met_chain_nil (good : good_type) (tenv : Typing_env.t) :
  typing_env_fits tenv -> met_chain good tenv tenv [] [].
Proof.
  intros Hfits.
  split; [split; [exact (typing_env_kept_refl tenv Hfits) | ];
          intros s; reflexivity | ].
  intros statics vars valuation _ Hsat _ Hgood _.
  exists valuation.
  split; [exact Hsat | split; [intros x _; reflexivity | exact Hgood]].
Qed.

Lemma met_chain_bottom (good : good_type) (tenv tenv' : Typing_env.t)
    (args : list simple) (kinds : list (flambda_kind * param_subkind))
    (s : simple) (ks : flambda_kind * param_subkind) :
  Datatypes.length args = Datatypes.length kinds ->
  met_chain good tenv tenv' args kinds ->
  met_chain good tenv tenv' (args ++ [s]) (kinds ++ [ks]).
Proof.
  intros Hlen [Hkept Hmain].
  split; [exact Hkept | ].
  intros statics vars valuation Hbound Hsat Hagree Hgood Hfit.
  destruct (values_fit_app statics vars args [s] kinds [ks] Hlen Hfit)
    as [Hfit1 _].
  exact (Hmain statics vars valuation Hbound Hsat Hagree Hgood Hfit1).
Qed.

Lemma met_chain_step (good : good_type)
    (tenv tenv_i tenv' : Typing_env.t) (args : list simple)
    (kinds : list (flambda_kind * param_subkind))
    (t1 t2 : flambda_type) (c : simple) (kind_m : flambda_kind)
    (sk_m : param_subkind) :
  good_meet_valued good -> good_kept_by_meets good ->
  Datatypes.length args = Datatypes.length kinds ->
  met_chain good tenv tenv_i args kinds ->
  get_alias_opt t1 = Some c ->
  kind t1 = kind_m ->
  Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv c
  = true ->
  (forall (statics : static_env) (valuation : env) (v : value),
     kind_of_value v = kind_m ->
     value_at statics sk_m v = true ->
     type_satisfied statics valuation v t2) ->
  chain_kept tenv_i tenv' ->
  (forall (statics : static_env) (valuation : env) (v : value),
     statics_valid statics ->
     typing_env_satisfied_strictly statics valuation tenv_i ->
     tags_of_blocks valuation tenv_i ->
     type_satisfied statics valuation v t1 ->
     type_satisfied statics valuation v t2 ->
     exists valuation' : env,
       extended_from tenv_i valuation valuation'
       /\ typing_env_satisfied_strictly statics valuation' tenv'
       /\ tags_of_blocks valuation' tenv') ->
  met_chain good tenv tenv' (args ++ [c]) (kinds ++ [(kind_m, sk_m)]).
Proof.
  intros Hsv Hkept Hlen [[Hk_i Hmem_i] Hmain] Hal Hk1 Hmemc Hsat2
    [Hk' Hmem'] Hmeet.
  split.
  - split; [exact (typing_env_kept_trans _ _ _ Hk_i Hk') | ].
    intros s. rewrite Hmem', Hmem_i. reflexivity.
  - intros statics vars valuation Hbound Hsat Hagree Hgood Hfit.
    destruct (values_fit_app statics vars args [c] kinds [(kind_m, sk_m)]
                Hlen Hfit) as [Hfit1 Hfit2].
    destruct (Hmain statics vars valuation Hbound Hsat Hagree Hgood Hfit1)
      as (valuation1 & Hsat1 & Hext1 & Hgood1).
    inversion Hfit2 as [ | ? ? ? ? (v & Hv & Hkind & Hsk) _]; subst.
    cbn [fst snd] in Hkind, Hsk.
    assert (Hv1 : eval_simple valuation1 c = Some v).
    { rewrite (eval_in_terms tenv valuation vars valuation1 c Hmemc Hagree
                 Hext1).
      exact Hv. }
    assert (Ht1 : type_satisfied statics valuation1 v t1).
    { apply (proj2 (get_alias_satisfied statics valuation1 v t1 c Hal)).
      split; [exact Hv1 | rewrite Hkind; reflexivity]. }
    destruct (Hsv _ _ _ Hgood1) as [Hvalid Htags1].
    destruct (Hmeet statics valuation1 v Hvalid Hsat1 Htags1 Ht1
                (Hsat2 statics valuation1 v Hkind Hsk))
      as (valuation2 & Hext2 & Hsat2' & Htags2).
    exists valuation2. split; [exact Hsat2' | split].
    + intros x Hx. rewrite (Hext2 x (proj2 (proj2 (proj2 Hk_i)) _ Hx)).
      exact (Hext1 x Hx).
    + exact (Hkept tenv_i tenv' statics valuation1 valuation2 Hk' Hmem'
               Hext2 Hsat2' Htags2 Hgood1).
Qed.

Lemma if_returns_conj {A : Type} (m : M A) (P Q : A -> Prop) :
  if_returns m P -> if_returns m Q -> if_returns m (fun a => P a /\ Q a).
Proof.
  intros HP HQ n s. specialize (HP n s). specialize (HQ n s).
  unfold wp, ends in *. destruct (run m n s); auto.
Qed.

(* ONE MEET WITH THE UNKNOWN TYPE OF A SUBKIND, from the contracts of the
   typing environment: where it answers, the type answered is the alias
   type met, and the environment answered continues the chain. That
   the environment answered keeps the one given is the premise
   [meet_keeps] of the call. *)
Lemma meet_step (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name) (good : good_type) :
  environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (tenv tenv_i : Typing_env.t) (am : list simple)
    (km : list (flambda_kind * param_subkind))
    (te : T.Typing_env.t) (ty : T.t) (t1 : flambda_type) (c : simple)
    (ks : SimplifyPort.decl.Flambda_kind.With_subkind.t)
    (kind_m : flambda_kind) (sk_m : param_subkind),
    Datatypes.length am = Datatypes.length km ->
    met_chain good tenv tenv_i am km ->
    env_reads R te tenv_i ->
    type_reads R ty t1 ->
    get_alias_opt t1 = Some c ->
    type_fits tenv t1 ->
    kind t1 = kind_m ->
    Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv c
    = true ->
    subkind_of X ks = Some (kind_m, sk_m) ->
    if_returns
      (T.unknown_with_subkind None
         SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (fun kind_ty =>
         meet_keeps R te ty kind_ty ->
         if_returns (T.meet te ty kind_ty)
           (fun r =>
              match r with
              | SimplifyPort.decl.Or_bottom.Bottom => True
              | SimplifyPort.decl.Or_bottom.Ok (ty', te') =>
                alias_read R ty' c
                /\ exists tenv' : Typing_env.t,
                     env_reads R te' tenv'
                     /\ met_chain good tenv tenv' (am ++ [c])
                          (km ++ [(kind_m, sk_m)])
              end)).
Proof.
  intros E Hsv Hkept tenv tenv_i am km te ty t1 c ks kind_m sk_m Hlen Hchain
    Hte Hty Hal Hfit1 Hk1 Hmemc Hsk.
  eapply if_returns_weaken;
    [exact (if_returns_conj _ _ _
              (subkind_type_reads _ _ _ E None ks kind_m sk_m Hsk)
              (subkind_type_ok _ _ _ E None ks kind_m sk_m Hsk)) | ].
  intros kind_ty [(t2 & Ht2) Hok] Hkeeps.
  destruct (Hok t2 Ht2) as (Hk2 & _ & Hnn2 & Hwf2 & Hsat2).
  pose proof Hnn2 as (_ & _ & Htn2 & _ & _).
  destruct Hchain as [[Hk_i Hmem_i] Hmain].
  assert (Hasked : meet_asked R te ty kind_ty tenv_i t1 t2).
  { split; [exact Hte | ]. split; [exact Hty | ]. split; [exact Ht2 | ].
    split; [exact (proj1 Hk_i) | ].
    split; [exact (proj1 (proj2 Hk_i) t1 Hfit1) | ].
    split; [exact (type_fits_names_nothing tenv_i t2 Hnn2 Hwf2) | ].
    rewrite Hk1, Hk2. reflexivity. }
  assert (Hkeep :
            if_returns (T.meet te ty kind_ty)
              (fun answer =>
                 forall (ty' : T.t) (te' : T.Typing_env.t)
                   (tenv' : Typing_env.t) (t : flambda_type),
                   answer = SimplifyPort.decl.Or_bottom.Ok (ty', te') ->
                   env_reads R te' tenv' ->
                   type_reads R ty' t ->
                   typing_env_kept tenv_i tenv')).
  { eapply if_returns_weaken; [exact Hkeeps | ].
    intros answer H ty' te' tenv' t Ha Hte' Ht.
    exact (proj1 (H ty' te' tenv_i tenv' t1 t Ha Hte Hte' Hty Ht)). }
  eapply if_returns_weaken.
  { apply if_returns_conj;
      [exact (meet_answer_reads _ _ _ E te ty kind_ty tenv_i t1 t2 Hasked)
      | ].
    apply if_returns_conj;
      [exact (meet_ok _ _ _ E te ty kind_ty tenv_i t1 t2 Hasked) | ].
    apply if_returns_conj;
      [exact (meet_terms _ _ _ E te ty kind_ty tenv_i t1 t2 Hasked) | ].
    apply if_returns_conj;
      [exact (meet_alias_left _ _ _ E te ty kind_ty tenv_i t1 t2 Hasked)
      | ].
    exact Hkeep. }
  intros r (Hreads & Hok' & Hterms & Halias & Hkept').
  destruct r as [[ty' te'] | ]; [ | exact I].
  destruct (Hreads ty' te' eq_refl) as [(t & Ht) (tenv' & Hte')].
  split.
  { exists t1. split; [ | exact Hal].
    apply (Halias c ty' te' Hal); [ | reflexivity].
    rewrite Hmem_i. exact Hmemc. }
  exists tenv'. split; [exact Hte' | ].
  apply (met_chain_step good tenv tenv_i tenv' am km t1 t2 c kind_m sk_m Hsv
           Hkept Hlen (conj (conj Hk_i Hmem_i) Hmain) Hal Hk1 Hmemc Hsat2).
  - split; [exact (Hkept' ty' te' tenv' t eq_refl Hte' Ht) | ].
    exact (Hterms ty' te' tenv' t eq_refl Hte' Ht).
  - intros statics valuation v Hv Hs Htags Hs1 Hs2.
    destruct (Hok' ty' te' tenv' t eq_refl Hte' Ht statics valuation v
                (conj Hv (conj Hs (conj Htags
                   (conj (no_tag_names_of_blocks valuation t1
                            (tag_names_alias t1 c Hal))
                         (no_tag_names_of_blocks valuation t2 Htn2)))))
                Hs1 Hs2) as (valuation' & Hext & Hsat' & _ & Htags' & _).
    exists valuation'.
    split; [exact Hext | split; [exact Hsat' | exact Htags']].
Qed.

(* ======================================================================== *)
(* Part 3                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.contracts.Printexc.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec.
Import ListNotations.


(* The text of [add_use] puts the use in front. *)
Lemma text_add_use (L : library) (t : SimplifyPort.env.Continuation_uses.t)
    (u : SimplifyPort.decl.One_continuation_use.t) :
  if_returns (SimplifyPort.env.Continuation_uses.add_use t u)
    (fun t' =>
       SimplifyPort.env.Continuation_uses.uses t'
       = u :: SimplifyPort.env.Continuation_uses.uses t).
Proof.
  unfold SimplifyPort.env.Continuation_uses.add_use.
  apply if_returns_try_with.
  - m_any arity. m_any x. m_ret. reflexivity.
  - intros p. m_any bt. m_any x. apply if_returns_never.
    intros n s a s'.
    exact (SimplifyPort.contracts.Printexc.raise_with_backtrace_never_returns
             (raise_again L) _ _ bt n s a s').
Qed.

Lemma alias_read_functional (R : readings) ty s s' :
  alias_read R ty s -> alias_read R ty s' -> s = s'.
Proof.
  intros (t & Ht & Hs) (t' & Ht' & Hs'). unfold type_reads in *.
  rewrite Ht in Ht'. injection Ht' as <-. rewrite Hs in Hs'.
  injection Hs' as <-. reflexivity.
Qed.

Lemma Forall2_functional {A B : Type} (P : A -> B -> Prop) :
  (forall a b b', P a b -> P a b' -> b = b') ->
  forall (l : list A) (l1 l2 : list B),
    Forall2 P l l1 -> Forall2 P l l2 -> l1 = l2.
Proof.
  intros Hf l. induction l as [ | a l IH]; intros l1 l2 H1 H2.
  - inversion H1; inversion H2; reflexivity.
  - inversion H1 as [ | ? b1 ? l1' Hb1 Hl1]; subst.
    inversion H2 as [ | ? b2 ? l2' Hb2 Hl2]; subst.
    rewrite (Hf a b1 b2 Hb1 Hb2), (IH l1' l2' Hl1 Hl2). reflexivity.
Qed.

Lemma Forall2_cons_l {A B : Type} (P : A -> B -> Prop) (a : A) (l : list A)
    (l2 : list B) :
  Forall2 P (a :: l) l2 ->
  exists (b : B) (l2' : list B), l2 = b :: l2' /\ P a b /\ Forall2 P l l2'.
Proof. intros H. inversion H. eexists _, _. eauto. Qed.

Definition old_uses (X : expr_readings)
    (m : SimplifyPort.decl.Continuation.Map.t
           SimplifyPort.decl.Continuation_uses.t)
    (k : SimplifyPort.decl.Continuation.t)
    : list SimplifyPort.decl.One_continuation_use.t :=
  match cmap_find X _ m k with
  | None => []
  | Some cu => SimplifyPort.env.Continuation_uses.uses (cu_text X cu)
  end.

Definition fold_inv (R : readings) (X : expr_readings) (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (tys_all : list SimplifyPort.decl.Flambda2_types.t)
    (ks_all : list SimplifyPort.decl.Flambda_kind.With_subkind.t)
    (pa : list SimplifyPort.decl.Flambda2_types.t)
    (pb : list SimplifyPort.decl.Flambda_kind.With_subkind.t)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (rs : list SimplifyPort.decl.Flambda2_types.t) : Prop :=
  exists (am : list FlambdaModel.simple)
    (km : list (FlambdaKindModel.flambda_kind
                * FlambdaKindModel.param_subkind))
    (tenv_i : FlambdaTypingEnv.Typing_env.t),
    Forall2 (alias_read R) pa am
    /\ Forall2 (fun ks k_m => subkind_of X ks = Some k_m) pb km
    /\ Datatypes.length am = Datatypes.length km
    /\ env_reads R te tenv_i
    /\ met_chain good tenv tenv_i am km
    /\ Forall2 (alias_read R) rs am
    /\ subkind_meets_keep R te
         (skipn (Datatypes.length pa) tys_all)
         (skipn (Datatypes.length pb) ks_all).

Lemma skipn_length_app {A : Type} (l1 l2 : list A) :
  skipn (Datatypes.length l1) (l1 ++ l2) = l2.
Proof. induction l1 as [ | a l1 IH]; [reflexivity | exact IH]. Qed.

Lemma app_snoc_cons {A : Type} (l1 : list A) (a : A) (l2 : list A) :
  l1 ++ a :: l2 = (l1 ++ [a]) ++ l2.
Proof. rewrite <- app_assoc. reflexivity. Qed.

Lemma app_cons_length_inv {A : Type} (l1 l2 r1 r2 : list A) (x y : A) :
  l1 ++ x :: r1 = l2 ++ y :: r2 ->
  Datatypes.length l1 = Datatypes.length l2 -> x = y.
Proof.
  revert l2. induction l1 as [ | a l1 IH]; intros [ | b l2] H Hlen;
    try discriminate Hlen.
  - injection H as E _. exact E.
  - injection H as _ H. injection Hlen as Hlen. exact (IH l2 H Hlen).
Qed.

Lemma text_add_continuation_use (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name) (good : good_type) :
  texts X -> cmaps X -> library -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (cue : SimplifyPort.env.Continuation_uses_env.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (args_m : list FlambdaModel.simple)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)),
    env_reads R (denv_typing_env X denv) tenv ->
    if_returns (T.Typing_env.machine_width (denv_typing_env X denv))
      (fun w =>
         w = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four) ->
    typing_env_fits tenv ->
    Forall2 (alias_read R) tys args_m ->
    Forall2
      (fun ty k =>
         exists t,
           type_reads R ty t /\ type_fits tenv t
           /\ FlambdaTypeGrammar.kind t = k)
      tys (map fst kinds) ->
    Forall
      (fun c =>
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
           c
         = true)
      args_m ->
    cmap_find X _
      (SimplifyPort.env.Continuation_uses_env.continuation_arities cue) cont
    = Some arity ->
    arity_reads X arity kinds ->
    if_returns (SimplifyPort.decl.Flambda_arity.unarized_components arity)
      (fun kss => subkind_meets_keep R (denv_typing_env X denv) tys kss) ->
    if_returns
      (SimplifyPort.env.Continuation_uses_env.add_continuation_use cue cont
         kind id denv tys)
      (fun cue' =>
         let m := SimplifyPort.env.Continuation_uses_env.continuation_uses
                    cue in
         let m' := SimplifyPort.env.Continuation_uses_env.continuation_uses
                     cue' in
         (forall k, k <> cont -> cmap_find X _ m' k = cmap_find X _ m k)
         /\ exists cu' u tenv_u,
              cmap_find X _ m' cont = Some cu'
              /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                 = u :: old_uses X m cont
              /\ use_reads R X u (tenv_u, args_m)
              /\ met_chain good tenv tenv_u args_m kinds).
Proof.
  intros T C L E Hsv Hkept cue cont kind id denv tys tenv args_m arity
    kinds Hte W Hfits Htys Hfk Hmemc Harity Hkinds Hmk.
  unfold SimplifyPort.env.Continuation_uses_env.add_continuation_use.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (cmap_find_opt X C _ cont _)) | ].
  intros o Ho. rewrite Harity in Ho. subst o. m_pure.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (text_de_typing_env X T denv)) | ].
  intros te Hte_eq. cbv beta in Hte_eq. subst te.
  repeat m_assoc.
  eapply if_returns_bind; [exact W | ]. intros machine_width ->.
  repeat m_assoc.
  eapply if_returns_bind; [exact (if_returns_conj _ _ _ Hkinds Hmk) | ].
  intros ks [Hks Hmks].
  repeat m_assoc.
  eapply if_returns_bind.
  { apply (fold_left_map2_inv L) with
      (inv := fold_inv R X good tenv tys ks).
    - exists [], [], tenv.
      split; [constructor | split; [constructor | ]].
      split; [reflexivity | split; [exact Hte | split]];
        [exact (met_chain_nil good tenv Hfits) | ].
      split; [constructor | exact Hmks].
    - intros pa ra pb rb a b acc' rs Hla Hlb Hlenp Hinvp.
      destruct Hinvp as (am & km & tenv_i & Hpa & Hpb & Hlen & Hacc &
                         Hchain & Hrs & Hrest).
      rewrite Hla, Hlb, !skipn_length_app in Hrest.
      cbn [subkind_meets_keep] in Hrest.
      rewrite Hla in Htys, Hfk.
      destruct (Forall2_app_inv_l _ _ Htys) as (l1 & l2 & H1 & H2 & ->).
      destruct (Forall2_cons_l _ _ _ _ H2) as (s & l2' & -> & Has & Hra).
      rewrite (Forall2_functional _ (alias_read_functional R) pa l1 am H1
                 Hpa) in *.
      assert (Hmems : Typing_env.mem_simple
                        (Some FlambdaBindingTime.Name_mode.normal) tenv s
                      = true).
      { apply Forall_app in Hmemc as [_ Hm]. exact (Forall_inv Hm). }
      rewrite Hlb in Hks.
      destruct (Forall2_app_inv_l _ _ Hks) as (k1 & k2 & K1 & K2 & Hkk).
      destruct (Forall2_cons_l _ _ _ _ K2)
        as ([kind_m sk_m] & k2' & Hk2 & Hb & Hrb).
      assert (Hk1 : k1 = km).
      { apply (Forall2_functional
                 (fun ks k_m => subkind_of X ks = Some k_m)) with (l := pb);
          [ | exact K1 | exact Hpb].
        intros ? ? ? E1 E2. rewrite E1 in E2. injection E2 as E2. exact E2. }
      subst k1 k2.
      destruct (Forall2_app_inv_l _ _ Hfk) as (f1 & f2 & F1 & F2 & Hff).
      destruct (Forall2_cons_l _ _ _ _ F2)
        as (k' & f2' & -> & (t1' & Ht1' & Hfit1 & Hk1') & _).
      assert (Hk' : k' = kind_m).
      { rewrite Hkk, map_app in Hff. cbn in Hff.
        symmetry. apply (app_cons_length_inv _ _ _ _ _ _ Hff).
        rewrite length_map, <- Hlen, <- (Forall2_length F1).
        symmetry. exact (Forall2_length Hpa). }
      subst k'.
      pose proof Has as (t1 & Ht1 & Hal).
      assert (Et : t1' = t1).
      { unfold type_reads in Ht1, Ht1'. rewrite Ht1 in Ht1'.
        injection Ht1' as E'. exact (eq_sym E'). }
      subst t1'.
      eapply if_returns_bind.
      { exact (if_returns_conj _ _ _
                 (meet_step R X name_of good E Hsv Hkept tenv tenv_i am km
                    acc' a t1 s b kind_m sk_m Hlen Hchain Hacc Ht1 Hal Hfit1
                    Hk' Hmems Hb)
                 Hrest). }
      intros kind_ty [Hstep [Hcond Hnext]].
      eapply if_returns_bind;
        [exact (if_returns_conj _ _ _ (Hstep Hcond) Hnext) | ].
      intros r [Hr Hn].
      destruct r as [[ty' te'] | ]; m_ret; cbn [fst snd].
      + destruct Hr as [Hty' (tenv' & Hte' & Hchain')].
        exists (am ++ [s]), (km ++ [(kind_m, sk_m)]), tenv'.
        split; [apply Forall2_app; [exact Hpa | constructor; auto] | ].
        split; [apply Forall2_app; [exact Hpb | constructor; auto] | ].
        split; [rewrite !length_app, Hlen; reflexivity | ].
        split; [exact Hte' | split; [exact Hchain' | ]].
        split; [apply Forall2_app; [exact Hrs | constructor; auto] | ].
        rewrite Hla, Hlb, (app_snoc_cons pa a ra), (app_snoc_cons pb b rb),
          !skipn_length_app.
        exact Hn.
      + exists (am ++ [s]), (km ++ [(kind_m, sk_m)]), tenv_i.
        split; [apply Forall2_app; [exact Hpa | constructor; auto] | ].
        split; [apply Forall2_app; [exact Hpb | constructor; auto] | ].
        split; [rewrite !length_app, Hlen; reflexivity | ].
        split; [exact Hacc | split].
        * exact (met_chain_bottom good tenv tenv_i am km s (kind_m, sk_m)
                   Hlen Hchain).
        * split; [apply Forall2_app; [exact Hrs | constructor; auto] | ].
          rewrite Hla, Hlb, (app_snoc_cons pa a ra),
            (app_snoc_cons pb b rb), !skipn_length_app.
          exact Hn. }
  intros [te_f tys'] [_ Hinv]. cbn [fst snd] in Hinv.
  destruct Hinv as (am & km & tenv_u & Hpa & Hpb & _ & Hte_f & Hchain &
                    Hrs & _).
  rewrite (Forall2_functional _ (alias_read_functional R) tys args_m am Htys
             Hpa) in *.
  assert (Hkm : kinds = km).
  { apply (Forall2_functional (fun ks k_m => subkind_of X ks = Some k_m))
      with (l := ks); [ | exact Hks | exact Hpb].
    intros ? ? ? E1 E2. rewrite E1 in E2. injection E2 as E2. exact E2. }
  subst km.
  repeat m_assoc.
  pose proof (text_de_with_typing_env X T denv te_f) as Hw.
  unfold SimplifyPort.env.Downwards_env.with_typing_env in Hw.
  eapply if_returns_bind; [exact (rat_ret _ _ _ Hw) | ]. intros d' Hd'.
  m_pure.
  pose proof (text_ocu_create X T kind d' id tys') as Hc.
  unfold SimplifyPort.env.One_continuation_use.create in Hc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ Hc) | ]. intros u Hu.
  eapply if_returns_bind.
  { apply if_returns_conj;
      [apply (cmap_update_elsewhere X C) | ].
    apply (cmap_update_here X C) with
      (P := fun o =>
              exists cu' : SimplifyPort.decl.Continuation_uses.t,
                o = Some cu'
                /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                   = u :: old_uses X
                            (SimplifyPort.env.Continuation_uses_env
                               .continuation_uses cue) cont).
    unfold old_uses.
    destruct (cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_uses cue)
                cont) as [cu | ].
    - eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_cu_add_use X T cu u)
                  (text_add_use L _ u)) | ].
      intros cu' Hcu'. m_ret. exists cu'. split; [reflexivity | exact Hcu'].
    - pose proof (text_cu_create X T cont arity) as Hcr.
      unfold SimplifyPort.env.Continuation_uses.create in Hcr.
      eapply if_returns_bind; [exact (rat_ret _ _ _ Hcr) | ]. intros cu0 Hcu0.
      eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_cu_add_use X T cu0 u)
                  (text_add_use L _ u)) | ].
      intros cu' Hcu'. m_ret. exists cu'. split; [reflexivity | ].
      cbv beta in Hcu'. rewrite Hcu', Hcu0. reflexivity. }
  intros m' [Helse (cu' & Hm' & Hcu')]. m_ret. cbn.
  split; [exact Helse | ].
  exists cu', u, tenv_u. split; [exact Hm' | split; [exact Hcu' | split]].
  - unfold use_reads. rewrite Hu. cbn. split.
    + unfold denv_typing_env. rewrite Hd'. cbn. exact Hte_f.
    + exact Hrs.
  - exact Hchain.
Qed.

(* ======================================================================== *)
(* Part 4                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaTypingEnvRefinementSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec SimplifySimpleSpec
  SimplifySimpleProofs.
Import ListNotations.

Lemma type_simple_in_term_alias (tenv : FlambdaTypingEnv.Typing_env.t)
    (nm : option FlambdaBindingTime.Name_mode.t) (s c : FlambdaModel.simple)
    (ty : FlambdaTypeGrammar.flambda_type) :
  FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv nm s
  = Some (Some (ty, c)) ->
  FlambdaTypeGrammar.get_alias_opt ty = Some c.
Proof.
  unfold FlambdaTypingEnv.Typing_env.type_simple_in_term_exn.
  intros H.
  repeat match goal with
         | H : context [match ?x with _ => _ end] |- _ =>
           destruct x eqn:?; try discriminate
         end.
  all: injection H as <- <-; destruct (FlambdaTypeGrammar.kind _) as
    [ | [ ] | | ]; reflexivity.
Qed.

Lemma simple_reads_functional (R : readings) s s1 s2 :
  simple_reads R s s1 -> simple_reads R s s2 -> s1 = s2.
Proof.
  unfold simple_reads. intros H1 H2. rewrite H1 in H2. injection H2 as E.
  exact E.
Qed.

(* The accumulator's environment, as its text has it, reads as [tenv]. *)
Lemma accumulator_text_env (R : readings) (X : expr_readings) :
  texts X ->
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s : ocaml_state),
    accumulator_reads R dacc tenv ->
    env_reads R
      (denv_typing_env X (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)))
      tenv.
Proof.
  intros T dacc tenv s Hacc.
  destruct (rat_ret_returns _ _ _ 0 s (text_da_denv X T dacc))
    as (denv & Hrun & Hd). cbv beta in Hd. subst denv.
  specialize (Hacc 0 s). unfold wp, ends in Hacc. rewrite Hrun in Hacc.
  destruct (rat_ret_returns _ _ _ 0 s
              (text_de_typing_env X T
                 (SimplifyPort.env.Downwards_acc.denv (da_text X dacc))))
    as (te & Hrun' & Hte). cbv beta in Hte. subst te.
  specialize (Hacc 0 s). unfold wp, ends in Hacc. rewrite Hrun' in Hacc.
  exact Hacc.
Qed.

Lemma if_returns_from_state {A : Type} (m : M A) (Q : A -> Prop) :
  (ocaml_state -> if_returns m Q) -> if_returns m Q.
Proof. intros H n s. exact (H s n s). Qed.

(* Of each argument at the kind of its parameter: its type fits, and is
   of the kind; its canonical element may occur in terms. *)
Lemma kinds_of_args (R : readings) (tenv : FlambdaTypingEnv.Typing_env.t) :
  forall (args_m : list FlambdaModel.simple)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (tys_m : list FlambdaTypeGrammar.flambda_type)
    (cs_m : list FlambdaModel.simple)
    (ks_m : list FlambdaKindModel.flambda_kind),
    Forall2 (type_reads R) tys tys_m ->
    Forall2 (FlambdaSimplifyPrimitivesSpec.argument_type tenv) args_m tys_m ->
    Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv) args_m
      cs_m ->
    args_of_kinds tenv args_m ks_m ->
    Forall2
      (fun ty k =>
         exists t, type_reads R ty t /\ type_fits tenv t /\ kind t = k)
      tys ks_m
    /\ Forall
         (fun c =>
            Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
              tenv c
            = true)
         cs_m.
Proof.
  induction args_m as [ | a args_m IH];
    intros tys tys_m cs_m ks_m Htys Harg Hcan Hks.
  - inversion Harg; subst. inversion Htys; subst. inversion Hcan; subst.
    inversion Hks; subst. split; constructor.
  - inversion Harg as [ | ? ty_m ? tys_m' Ha Harg']; subst.
    inversion Hcan as [ | ? c_m ? cs_m' Hc Hcan']; subst.
    inversion Htys as [ | ty ? tys' ? Hty Htys']; subst.
    inversion Hks as [ | ? k ? ks' Hk Hks']; subst.
    destruct (IH tys' tys_m' cs_m' ks' Htys' Harg' Hcan' Hks') as [H1 H2].
    destruct Ha as [_ (c1 & E1)]. destruct Hc as [_ (ty2 & E2)].
    rewrite E1 in E2. injection E2 as <- <-.
    destruct (Hk ty_m c1 E1) as (Hkind & Hmem & Hsok).
    split; constructor; [ | exact H1 | exact Hmem | exact H2].
    exists ty_m. split; [exact Hty | split; [ | exact Hkind]].
    pose proof (type_simple_in_term_alias_type _ _ _ _ _ E1) as Eq.
    rewrite Eq. apply type_fits_alias.
    + exact (mem_simple_normal_none tenv c1 Hmem).
    + rewrite Hkind. exact Hsok.
Qed.

(* What [simplify_simples] returns, from the theorem of
   SimplifySimpleSpec.v: the canonical arguments, and types that are
   their aliases, fit and are of the kinds. *)
Lemma simplify_simples_read (R : readings) (X : expr_readings) :
  texts X -> accumulator R -> simples R ->
  forall (dacc : SimplifyPort.decl.Downwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (args : list SimplifyPort.decl.Simple.t)
    (args_m : list FlambdaModel.simple)
    (ks_m : list FlambdaKindModel.flambda_kind),
    accumulator_reads R dacc tenv ->
    Forall2 (simple_reads R) args args_m ->
    Forall
      (fun arg_m =>
         FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
         = true)
      args_m ->
    args_of_kinds tenv args_m ks_m ->
    if_returns
      (SimplifyPort.decl.Simplify_simple.simplify_simples dacc args)
      (fun r =>
         exists args_m' : list FlambdaModel.simple,
           Forall2 (simple_reads R)
             (SimplifyPort.decl.Simplify_simple.simples r) args_m'
           /\ Forall2 (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                args_m args_m'
           /\ Forall2 (alias_read R)
                (SimplifyPort.decl.Simplify_simple.simple_tys r) args_m'
           /\ Forall2
                (fun ty k =>
                   exists t, type_reads R ty t /\ type_fits tenv t
                             /\ kind t = k)
                (SimplifyPort.decl.Simplify_simple.simple_tys r) ks_m
           /\ Forall
                (fun c =>
                   Typing_env.mem_simple
                     (Some FlambdaBindingTime.Name_mode.normal) tenv c
                   = true)
                args_m').
Proof.
  intros T A S dacc tenv args args_m ks_m Hacc Hargs Hmem Hks.
  refine (rat_if_returns _ _ _
            (fun r =>
               exists args_m' : list FlambdaModel.simple,
                 Forall2 (simple_reads R)
                   (SimplifyPort.Simplify_simple.simples r) args_m'
                 /\ Forall2
                      (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                      args_m args_m'
                 /\ Forall2 (alias_read R)
                      (SimplifyPort.Simplify_simple.simple_tys r) args_m'
                 /\ Forall2
                      (fun ty k =>
                         exists t, type_reads R ty t /\ type_fits tenv t
                                   /\ kind t = k)
                      (SimplifyPort.Simplify_simple.simple_tys r) ks_m
                 /\ Forall
                      (fun c =>
                         Typing_env.mem_simple
                           (Some FlambdaBindingTime.Name_mode.normal) tenv c
                         = true)
                      args_m')
            (text_simplify_simples X T dacc args) _).
  eapply if_returns_weaken;
    [exact (simplify_simples_correct R A S dacc args tenv args_m Hacc Hargs
              Hmem) | ].
  intros r (tys_m & cs_m & Htys & Hcs & Harg & Hcan).
  destruct (kinds_of_args R tenv args_m _ tys_m cs_m ks_m Htys Harg Hcan Hks)
    as [Hk Hm].
  exists cs_m. split; [exact Hcs | split; [exact Hcan | ]].
  split; [ | exact (conj Hk Hm)].
  clear Hargs Hmem Hcs Hk Hm Hks.
  revert tys_m cs_m Htys Harg Hcan.
  generalize (SimplifyPort.Simplify_simple.simple_tys r) as tys.
  induction args_m as [ | a args_m IH]; intros tys tys_m cs_m Htys Harg Hcan.
  - inversion Harg; subst. inversion Htys; subst. inversion Hcan; subst.
    constructor.
  - inversion Harg as [ | ? ty_m ? tys_m' Ha Harg']; subst.
    inversion Hcan as [ | ? c_m ? cs_m' Hc Hcan']; subst.
    inversion Htys as [ | ty ? tys' ? Hty Htys']; subst.
    constructor; [ | exact (IH tys' tys_m' cs_m' Htys' Harg' Hcan')].
    destruct Ha as [_ (c1 & E1)]. destruct Hc as [_ (ty2 & E2)].
    rewrite E1 in E2. injection E2 as <- <-.
    exists ty_m. split; [exact Hty | ].
    exact (type_simple_in_term_alias _ _ _ _ _ E1).
Qed.

(* ======================================================================== *)
(* Part 5                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec.
Import ListNotations.

Definition cuses (X : expr_readings) (dacc : DA.t)
    : SimplifyPort.decl.Continuation.Map.t
        SimplifyPort.decl.Continuation_uses.t :=
  SimplifyPort.env.Continuation_uses_env.continuation_uses (cue_of X dacc).

(* What [DA.record_continuation_use] does to the uses. *)
Lemma da_record_continuation_use (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (good : good_type) :
  texts X -> cmaps X -> library -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (dacc : DA.t) (cont : SimplifyPort.decl.Continuation.t)
    (kind : SimplifyPort.decl.Continuation_use_kind.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (args_m : list FlambdaModel.simple)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)),
    env_reads R (denv_typing_env X denv) tenv ->
    if_returns (T.Typing_env.machine_width (denv_typing_env X denv))
      (fun w =>
         w = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four) ->
    FlambdaMeetSpec.typing_env_fits tenv ->
    Forall2 (alias_read R) tys args_m ->
    Forall2
      (fun ty k =>
         exists t, type_reads R ty t /\ FlambdaMeetSpec.type_fits tenv t
                   /\ FlambdaTypeGrammar.kind t = k)
      tys (map fst kinds) ->
    Forall
      (fun c =>
         FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv c
         = true)
      args_m ->
    arity_recorded X dacc cont kinds ->
    (forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
       cmap_find X _
         (SimplifyPort.env.Continuation_uses_env.continuation_arities
            (cue_of X dacc)) cont
       = Some arity ->
       if_returns (SimplifyPort.decl.Flambda_arity.unarized_components arity)
         (fun kss =>
            subkind_meets_keep R (denv_typing_env X denv) tys kss)) ->
    if_returns
      (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc cont kind
         denv tys)
      (fun p =>
         (forall k, k <> cont ->
            cmap_find X _ (cuses X (fst p)) k = cmap_find X _ (cuses X dacc) k)
         /\ exists cu' u tenv_u,
              cmap_find X _ (cuses X (fst p)) cont = Some cu'
              /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                 = u :: old_uses X (cuses X dacc) cont
              /\ use_reads R X u (tenv_u, args_m)
              /\ met_chain good tenv tenv_u args_m kinds).
Proof.
  intros T C L E Hsv Hkept dacc cont kind denv tys tenv args_m kinds Hte W
    Hfits Htys Hfk Hmemc (arity & Harity & Hkinds) Hmk.
  refine (rat_if_returns _ _ _
            (fun p =>
               let m' := SimplifyPort.env.Continuation_uses_env
                           .continuation_uses
                           (cue_text X (SimplifyPort.env.Downwards_acc
                                          .continuation_uses_env (fst p))) in
               (forall k, k <> cont ->
                  cmap_find X _ m' k = cmap_find X _ (cuses X dacc) k)
               /\ exists cu' u tenv_u,
                    cmap_find X _ m' cont = Some cu'
                    /\ SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
                       = u :: old_uses X (cuses X dacc) cont
                    /\ use_reads R X u (tenv_u, args_m)
                    /\ met_chain good tenv tenv_u args_m kinds)
            (text_da_record_continuation_use X T dacc cont kind denv tys) _).
  unfold SimplifyPort.env.Downwards_acc.record_continuation_use.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun p =>
                 let m' := SimplifyPort.env.Continuation_uses_env
                             .continuation_uses (fst p) in
                 (forall k, k <> cont ->
                    cmap_find X _ m' k = cmap_find X _ (cuses X dacc) k)
                 /\ exists cu' u tenv_u,
                      cmap_find X _ m' cont = Some cu'
                      /\ SimplifyPort.env.Continuation_uses.uses
                           (cu_text X cu')
                         = u :: old_uses X (cuses X dacc) cont
                      /\ use_reads R X u (tenv_u, args_m)
                      /\ met_chain good tenv tenv_u args_m kinds)
              (text_cue_record_continuation_use X T _ cont kind denv tys) _).
    unfold SimplifyPort.env.Continuation_uses_env.record_continuation_use.
    m_any id.
    eapply if_returns_bind;
      [exact (text_add_continuation_use R X name_of good T C L E Hsv Hkept
                _ cont kind id denv tys tenv args_m arity kinds Hte W Hfits
                Htys Hfk Hmemc Harity Hkinds (Hmk arity Harity))
      | ].
    intros cue' Hcue'. m_ret. exact Hcue'. }
  intros [cue_d id] Hcue. cbn [fst snd] in Hcue.
  unfold SimplifyPort.env.Downwards_acc.with_continuation_uses_env.
  m_pure. m_ret. exact Hcue.
Qed.

(* The uses after: the new use for [cont], none for another. *)
Lemma cont_eq_dec (X : expr_readings) (C : cmaps X)
    (k k' : SimplifyPort.decl.Continuation.t) : {k = k'} + {k <> k'}.
Proof.
  destruct (Pos.eq_dec (cont_of X k) (cont_of X k')) as [E | E].
  - left. exact (cont_of_injective X C k k' E).
  - right. intros ->. exact (E eq_refl).
Qed.

Lemma uses_after (R : readings) (X : expr_readings) (C : cmaps X)
    (dacc dacc' : DA.t)
    (cont : SimplifyPort.decl.Continuation.t)
    (cu' : SimplifyPort.decl.Continuation_uses.t)
    (u : SimplifyPort.decl.One_continuation_use.t)
    (use_m : FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)
    (old : SimplifyPort.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)) :
  (forall k, k <> cont ->
     cmap_find X _ (cuses X dacc') k = cmap_find X _ (cuses X dacc) k) ->
  cmap_find X _ (cuses X dacc') cont = Some cu' ->
  SimplifyPort.env.Continuation_uses.uses (cu_text X cu')
  = u :: old_uses X (cuses X dacc) cont ->
  use_reads R X u use_m ->
  (forall k, uses_read R X dacc k (old k)) ->
  forall k,
    exists new,
      uses_read R X dacc' k (new ++ old k)
      /\ (k <> cont -> new = [])
      /\ (k = cont -> new = [use_m]).
Proof.
  intros Helse Hhere Huses Hu Hold k.
  destruct (cont_eq_dec X C k cont) as [-> | Hne].
  - exists [use_m]. split; [ | split; [intros H; contradiction | reflexivity]].
    unfold uses_read. fold (cuses X dacc'). rewrite Hhere, Huses. cbn.
    constructor; [exact Hu | ].
    specialize (Hold cont). unfold uses_read in Hold.
    fold (cuses X dacc) in Hold.
    unfold old_uses. destruct (cmap_find X _ (cuses X dacc) cont).
    + exact Hold.
    + rewrite Hold. constructor.
  - exists []. split; [ | split; [reflexivity | intros H; contradiction]].
    cbn. unfold uses_read. fold (cuses X dacc'). rewrite (Helse k Hne).
    exact (Hold k).
Qed.

(* ======================================================================== *)
(* Part 6                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec SimplifySimpleSpec.
Import ListNotations.

Lemma da_map_flow_acc (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
    if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
      (fun dacc' => cuses X dacc' = cuses X dacc).
Proof.
  intros T dacc f.
  eapply if_returns_weaken.
  { refine (rat_if_returns _ _ _
              (fun t =>
                 SimplifyPort.env.Continuation_uses_env.continuation_uses
                   (cue_text X
                      (SimplifyPort.env.Downwards_acc.continuation_uses_env t))
                 = cuses X dacc)
              (text_da_map_flow_acc X T dacc f) _ ).
    unfold SimplifyPort.env.Downwards_acc.map_flow_acc.
    m_any acc. m_ret. reflexivity. }
  intros dacc' H. exact H.
Qed.

Lemma simplify_apply_cont_core (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name)
    (good : good_type)
    (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop) :
  texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
  simples R -> library -> environments R name_of (subkind_of X) ->
  good_meet_valued good -> good_kept_by_meets good ->
  forall (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (ac_m : FlambdaModel.apply_cont) (tenv : FlambdaTypingEnv.Typing_env.t)
    (old : SimplifyPort.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind))
    (down_to_up :
       SimplifyPort.decl.Simplify_common.down_to_up
         SimplifyPort.decl.Simplified_expr.t),
    accumulator_reads R dacc tenv ->
    use_width_is_64 X dacc ->
    FlambdaMeetSpec.typing_env_fits tenv ->
    apply_cont_reads R X ac ac_m ->
    Forall
      (fun arg_m =>
         FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
         = true)
      (FlambdaModel.ac_args ac_m) ->
    (forall k, uses_read R X dacc k (old k)) ->
    arity_recorded X dacc (fst (fst (ac_parts X ac))) kinds ->
    args_of_kinds tenv (FlambdaModel.ac_args ac_m) (map fst kinds) ->
    fold_meets_keep R X dacc ac ->
    (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
       (forall k,
          exists new,
            uses_read R X dacc' k (new ++ old k)
            /\ (k <> fst (fst (ac_parts X ac)) -> new = [])
            /\ (k = fst (fst (ac_parts X ac)) ->
                exists tenv_u args_m',
                  new = [(tenv_u, args_m')]
                  /\ Forall2
                       (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                       (FlambdaModel.ac_args ac_m) args_m'
                  /\ met_chain good tenv tenv_u args_m' kinds)) ->
       (exists ac' args id,
          is_simplified_apply_cont X se ac' args id
          /\ apply_cont_described R X tenv ac_m ac' args) ->
       if_returns (down_to_up dacc' se) Q) ->
    if_returns
      (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
         down_to_up) Q.
Proof.
  intros T C A S AC SI L Ev Hsv Hkept dacc ac ac_m tenv old kinds down_to_up
    Hacc W Hfits Hac Hmem Hold Harity Hak Hfmk Hdown.
  destruct Harity as (arity & Hcmap & Hkinds).
  specialize (Hfmk arity Hcmap).
  apply if_returns_from_state. intros st.
  pose proof (accumulator_text_env R X T dacc tenv st Hacc) as Henv.
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hparts.
  destruct Hac as (Hk & Hargs0 & Htrap).
  cbn [fst snd] in Hcmap, Hfmk, Hdown.
  unfold SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (ac_get_args X A ac)) | ].
  intros a Ha. cbv beta in Ha. rewrite Hparts in Ha. cbn in Ha. subst a.
  eapply if_returns_bind;
    [exact (if_returns_conj _ _ _
              (simplify_simples_read R X T AC SI dacc tenv args0 _
                 (map fst kinds) Hacc Hargs0 Hmem Hak)
              Hfmk) | ].
  intros [args tys] [(args_m' & Hargs & Hcan & Htys & Hfk & Hmemc) Hmk].
  cbn in Hargs, Htys, Hfk, Hmk.
  cbv beta iota.
  repeat m_assoc. m_any use_kind.
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_da_denv X T dacc)) | ].
  intros denv Hd. cbv beta in Hd. subst denv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros k0 Hk0. cbv beta in Hk0. rewrite Hparts in Hk0. cbn in Hk0.
  subst k0.
  assert (Hmk' :
            forall arity' : SimplifyPort.decl.Flambda_arity.t_Unarized,
              cmap_find X _
                (SimplifyPort.env.Continuation_uses_env.continuation_arities
                   (cue_of X dacc)) cont
              = Some arity' ->
              if_returns
                (SimplifyPort.decl.Flambda_arity.unarized_components arity')
                (fun kss =>
                   subkind_meets_keep R
                     (denv_typing_env X
                        (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)))
                     tys kss)).
  { intros arity' Hc'. rewrite Hcmap in Hc'. injection Hc' as <-.
    exact Hmk. }
  eapply if_returns_bind;
    [exact (da_record_continuation_use R X name_of good T C L Ev Hsv Hkept
              dacc cont use_kind _ tys tenv args_m' kinds Henv W Hfits Htys
              Hfk Hmemc (ex_intro _ arity (conj Hcmap Hkinds)) Hmk')
    | ].
  intros [dacc1 id] (Helse & cu' & u & tenv_u & Hhere & Huses & Hu & Hchain).
  cbn [fst snd] in *. cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind; [exact (da_map_flow_acc X T dacc1 _) | ].
  intros dacc2 Hcu2.
  repeat m_assoc. m_any dbg. repeat m_assoc. m_any denv2. m_any dbg2.
  eapply if_returns_bind; [exact (ac_with_debuginfo X A ac dbg2) | ].
  intros ac' Hac'.
  eapply if_returns_bind;
    [exact (se_simplified_apply_cont X S ac' args id) | ].
  intros se Hse.
  apply Hdown.
  - intros k.
    assert (Helse2 : forall k', k' <> cont ->
              cmap_find X _ (cuses X dacc2) k'
              = cmap_find X _ (cuses X dacc) k').
    { intros k' Hk'. rewrite Hcu2. exact (Helse k' Hk'). }
    rewrite <- Hcu2 in Hhere.
    destruct (uses_after R X C dacc dacc2 cont cu' u (tenv_u, args_m') old
                Helse2 Hhere Huses Hu Hold k) as (new & Hnew & Hne & Heq).
    exists new. split; [exact Hnew | split; [exact Hne | ]].
    intros E. exists tenv_u, args_m'. split; [exact (Heq E) | ].
    split; [exact Hcan | exact Hchain].
  - exists ac', args, id. split; [exact Hse | ].
    split.
    + unfold apply_cont_reads. rewrite Hac', Hparts. auto.
    + exists args_m'. auto.
Qed.

(* ======================================================================== *)
(* Part 7                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyApplyContSpec.
Import ListNotations.

Lemma eq_iff_eq_true_of (b b' : bool) : b = b' -> (b = true <-> b' = true).
Proof. intros ->. reflexivity. Qed.

Lemma values_fit_of (statics : static_env) (vars : env)
    (args : list simple) (vs : list value)
    (kinds : list (flambda_kind * param_subkind)) :
  eval_simples vars args = Some vs ->
  map kind_of_value vs = map fst kinds ->
  values_of_subkinds statics vs (map snd kinds) = true ->
  values_fit statics vars args kinds.
Proof.
  revert vs kinds. induction args as [ | a args IH];
    intros vs kinds Hev Hk Hs.
  - injection Hev as <-. destruct kinds; [constructor | discriminate].
  - cbn in Hev. destruct (eval_simple vars a) as [v | ] eqn:Ea;
      [ | discriminate].
    destruct (eval_simples vars args) as [vs' | ] eqn:Eas; [ | discriminate].
    injection Hev as <-. destruct kinds as [ | [kind sk] kinds];
      [discriminate | ].
    cbn in Hk, Hs. injection Hk as Hk Hk'.
    apply andb_true_iff in Hs as [Hv Hs].
    constructor; [ | exact (IH vs' kinds eq_refl Hk' Hs)].
    exists v. auto.
Qed.

(* The exits of an [Apply_cont] by its continuation are shown by the use
   that Simplify records: the canonical arguments, under the
   environment that the meets with the subkinds reach. *)
Lemma apply_cont_recorded_use_shown (good : good_type)
    (tenv tenv_u : Typing_env.t)
    (ac : apply_cont) (args' : list simple)
    (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) :
  Forall2 (canonical_in_terms tenv) (ac_args ac) args' ->
  met_chain good tenv tenv_u args' kinds ->
  hm_params_kinds metadata = map fst kinds ->
  hm_params_subkinds metadata = map snd kinds ->
  exits_shown good tenv (Apply_cont ac) (ac_continuation ac) metadata
    [(tenv_u, args')].
Proof.
  intros Hcan [[Hkept Hmem] Hmain] Hmk Hms
    vars statics hp rd w valuation Hstart Hcl Hrange Hw Hk Hkinds Hsub.
  assert (Hscope : forall x : variable,
             in_scope_in_terms tenv_u x <-> in_scope_in_terms tenv x).
  { intros x. unfold in_scope_in_terms.
    exact (eq_iff_eq_true_of _ _ (Hmem (Var x))). }
  apply (proj1 (apply_cont_alone ac vars statics hp rd (Leaves w))) in Hw.
  destruct (eval_simples vars (ac_args ac)) as [vs | ] eqn:Hargs;
    [ | discriminate Hw ].
  injection Hw as ->. cbn [exit_values exit_statics] in *.
  pose proof (starts_satisfies good tenv statics vars valuation Hstart)
    as Hsat.
  pose proof (canonical_in_terms_simples tenv statics vars _ _ Hsat Hcan)
    as Hev'. rewrite Hargs in Hev'.
  rewrite Hmk in Hkinds. rewrite Hms in Hsub.
  destruct Hstart as (Hbound & Hsatv & Hagree & Hgood).
  destruct (Hmain statics vars valuation Hbound Hsatv Hagree Hgood
              (values_fit_of statics vars args' vs kinds Hev' Hkinds Hsub))
    as (valuation' & Hsat' & Hext' & Hgood').
  exists (tenv_u, args'), vars, valuation'.
  split; [left; reflexivity | ].
  split; [ | split;
             [exact Hev'
             | exact (proj1 (proj2 (proj1 (start_in_range_parts _ _ _ _)
                                       Hrange)))]].
  split; [intros x Hx; apply Hbound, Hscope, Hx | ].
  split; [exact Hsat' | ]. split; [ | exact Hgood'].
  intros x Hx. apply Hscope in Hx.
  rewrite (Hext' x (mem_normal_none _ _ _ Hx)).
  exact (Hagree x Hx).
Qed.

(* ======================================================================== *)
(* Part 8                                                                 *)
(* ======================================================================== *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyApplyContSpec FlambdaModelExitsSpec
  FlambdaModelExitsProofs.
Import ListNotations.

Theorem simplify_apply_cont_down : simplify_apply_cont_down_statement.
Proof.
  intros R X name_of T C A S AC SI L Ev good Hsv Hkept Q dacc ac ac_m tenv
    old metadata_of down_to_up Hacc W Hfits Hac Hmem Hold Harity Hak Hfmk
    Hdown.
  destruct Harity as (kinds & Harity & Hmk & Hms).
  rewrite Hmk in Hak.
  apply (simplify_apply_cont_core R X name_of good Q T C A S AC SI L Ev Hsv
           Hkept dacc ac ac_m tenv old kinds down_to_up Hacc W Hfits Hac Hmem
           Hold Harity Hak Hfmk).
  intros dacc' se Huses Hdata. apply Hdown; [ | exact Hdata].
  intros k. destruct (Huses k) as (new & Hnew & Hne & Heq).
  exists new. split; [exact Hnew | ].
  assert (Hk : cont_of X (fst (fst (ac_parts X ac)))
               = FlambdaModel.ac_continuation ac_m).
  { unfold apply_cont_reads in Hac.
    destruct (ac_parts X ac) as [[c a] t]. exact (proj1 Hac). }
  destruct (cont_eq_dec X C k (fst (fst (ac_parts X ac)))) as [E | E].
  - destruct (Heq E) as (tenv_u & args' & -> & Hcan & Hchain).
    subst k. rewrite Hk.
    exact (apply_cont_recorded_use_shown good tenv tenv_u ac_m args' kinds
             _ Hcan Hchain Hmk Hms).
  - rewrite (Hne E). apply apply_cont_exits_shown_other.
    rewrite <- Hk. intros E'. apply E.
    exact (cont_of_injective X C _ _ E').
Qed.

