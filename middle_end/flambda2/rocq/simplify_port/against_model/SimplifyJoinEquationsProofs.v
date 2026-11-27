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

(* The proof of the statement of SimplifyJoinEquationsSpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem.

   THE ORDER. 1. Two rules of the monad and of lists. 2. A step that is
   shown by what it means ([shown]), and its rules. 3. The parameters
   with their types, as items. 4. An equation and a meet, from the
   shared claims about the typing environment. 5. The statement: the
   loop, by induction on the parameters. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeWellFormedSpec
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Or_bottom Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyJoinEquationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two rules                                                             *)
(* ======================================================================== *)

(* A computation that never returns. *)
Lemma if_returns_never {A : Type} (m : M A) (Q : A -> Prop) :
  (forall (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state),
     run m n s <> Returned a s') ->
  if_returns m Q.
Proof.
  intros H n s. apply wp_never_returns; [exact (H n s) | intros e s'; exact I].
Qed.

Lemma Forall_weaken {A : Type} (P Q : A -> Prop) (l : list A) :
  (forall a : A, P a -> Q a) -> Forall P l -> Forall Q l.
Proof.
  intros H Hl. induction Hl as [ | a l Ha _ IH]; constructor;
    [exact (H a Ha) | exact IH].
Qed.

(* ======================================================================== *)
(* 2. A step that is shown by what it means                                 *)
(* ======================================================================== *)

Definition terms_same (tenv tenv' : Typing_env.t) : Prop :=
  forall s : simple,
    Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv' s
    = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv s.

(* From [tenv] to [tenv']: the second keeps the first, the same simples
   may occur in terms, and a valuation of which the claims speak, that
   satisfies [tenv] and has [P], gives one that keeps what [tenv] knew,
   satisfies [tenv'] and has [Q]. *)
Definition shown (tenv : Typing_env.t) (P : static_env -> env -> Prop)
    (tenv' : Typing_env.t) (Q : static_env -> env -> Prop) : Prop :=
  typing_env_kept tenv tenv'
  /\ terms_same tenv tenv'
  /\ forall (statics : static_env) (valuation : env),
       statics_valid statics ->
       typing_env_satisfied_strictly statics valuation tenv ->
       tags_of_blocks valuation tenv ->
       P statics valuation ->
       exists valuation' : env,
         extended_from tenv valuation valuation'
         /\ typing_env_satisfied_strictly statics valuation' tenv'
         /\ tags_of_blocks valuation' tenv'
         /\ Q statics valuation'.

Lemma kept_refl (tenv : Typing_env.t) :
  typing_env_fits tenv -> typing_env_kept tenv tenv.
Proof.
  intro H. split; [exact H | ]. split; [intros ty Hty; exact Hty | ].
  split; [intros s k Hs; exact Hs | intros n Hn; exact Hn].
Qed.

Lemma kept_trans (tenv tenv1 tenv2 : Typing_env.t) :
  typing_env_kept tenv tenv1 -> typing_env_kept tenv1 tenv2 ->
  typing_env_kept tenv tenv2.
Proof.
  intros (_ & Hty & Hs & Hn) (Hfits & Hty' & Hs' & Hn').
  split; [exact Hfits | ].
  split; [intros ty H; exact (Hty' ty (Hty ty H)) | ].
  split; [intros s k H; exact (Hs' s k (Hs s k H)) | ].
  intros n H. exact (Hn' n (Hn n H)).
Qed.

Lemma shown_same (tenv : Typing_env.t) (P : static_env -> env -> Prop) :
  typing_env_fits tenv -> shown tenv P tenv P.
Proof.
  intro Hfits. split; [exact (kept_refl tenv Hfits) | ].
  split; [intro s; reflexivity | ].
  intros statics valuation _ Hsat Htags HP. exists valuation.
  split; [intros x _; reflexivity | ].
  split; [exact Hsat | split; [exact Htags | exact HP]].
Qed.

Lemma shown_trans (tenv tenv1 tenv2 : Typing_env.t)
    (P Q S : static_env -> env -> Prop) :
  shown tenv P tenv1 Q -> shown tenv1 Q tenv2 S -> shown tenv P tenv2 S.
Proof.
  intros (Hkept & Hterms & Hsem) (Hkept' & Hterms' & Hsem').
  split; [exact (kept_trans tenv tenv1 tenv2 Hkept Hkept') | ].
  split; [intro s; rewrite (Hterms' s); exact (Hterms s) | ].
  intros statics valuation Hvalid Hsat Htags HP.
  destruct (Hsem statics valuation Hvalid Hsat Htags HP)
    as (valuation1 & Hext & Hsat1 & Htags1 & HQ).
  destruct (Hsem' statics valuation1 Hvalid Hsat1 Htags1 HQ)
    as (valuation2 & Hext' & Hsat2 & Htags2 & HS).
  exists valuation2.
  split; [ | split; [exact Hsat2 | split; [exact Htags2 | exact HS]]].
  intros x Hx. destruct Hkept as (_ & _ & _ & Hnames).
  rewrite (Hext' x (Hnames (Name_var x) Hx)). exact (Hext x Hx).
Qed.

Lemma shown_weaken (tenv tenv' : Typing_env.t)
    (P P' Q Q' : static_env -> env -> Prop) :
  (forall (statics : static_env) (valuation : env),
     statics_valid statics ->
     typing_env_satisfied_strictly statics valuation tenv ->
     tags_of_blocks valuation tenv ->
     P' statics valuation -> P statics valuation) ->
  (forall (statics : static_env) (valuation : env),
     Q statics valuation -> Q' statics valuation) ->
  shown tenv P tenv' Q -> shown tenv P' tenv' Q'.
Proof.
  intros HP HQ (Hkept & Hterms & Hsem).
  split; [exact Hkept | split; [exact Hterms | ]].
  intros statics valuation Hvalid Hsat Htags HP'.
  destruct
    (Hsem statics valuation Hvalid Hsat Htags
       (HP statics valuation Hvalid Hsat Htags HP'))
    as (valuation' & Hext & Hsat' & Htags' & HQ0).
  exists valuation'.
  split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | ]]].
  exact (HQ statics valuation' HQ0).
Qed.

(* What a valuation keeps when it keeps what [tenv] knew goes through
   a step. *)
Lemma shown_frame (tenv tenv' : Typing_env.t)
    (P Q F : static_env -> env -> Prop) :
  (forall (statics : static_env) (valuation valuation' : env),
     extended_from tenv valuation valuation' ->
     F statics valuation -> F statics valuation') ->
  shown tenv P tenv' Q ->
  shown tenv
    (fun statics valuation => P statics valuation /\ F statics valuation)
    tenv'
    (fun statics valuation => Q statics valuation /\ F statics valuation).
Proof.
  intros HF (Hkept & Hterms & Hsem).
  split; [exact Hkept | split; [exact Hterms | ]].
  intros statics valuation Hvalid Hsat Htags [HP HF0].
  destruct (Hsem statics valuation Hvalid Hsat Htags HP)
    as (valuation' & Hext & Hsat' & Htags' & HQ).
  exists valuation'.
  split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | ]]].
  split; [exact HQ | exact (HF statics valuation valuation' Hext HF0)].
Qed.

(* ======================================================================== *)
(* 3. The parameters with their types                                       *)
(* ======================================================================== *)

(* A parameter, its kind and subkind, and the type of its argument. *)
Definition item : Type :=
  (variable * (flambda_kind * param_subkind) * flambda_type)%type.

Definition item_holds (statics : static_env) (valuation : env) (i : item)
    : Prop :=
  exists v : value,
    lookup (fst (fst i)) valuation = Some v
    /\ kind_of_value v = fst (snd (fst i))
    /\ value_at statics (snd (snd (fst i))) v = true
    /\ type_satisfied statics valuation v (snd i).

Definition item_fits (tenv : Typing_env.t) (i : item) : Prop :=
  Typing_env.mem None tenv (Name_var (fst (fst i))) = true
  /\ type_fits tenv (snd i)
  /\ kind (snd i) = fst (snd (fst i))
  /\ tag_names (snd i) = [].

Fixpoint items_of (xs : list variable)
    (kinds : list (flambda_kind * param_subkind)) (ts : list flambda_type)
    : list item :=
  match xs, kinds, ts with
  | x :: xs, k :: kinds, t :: ts => (x, k, t) :: items_of xs kinds ts
  | _, _, _ => []
  end.

Definition items_hold (items : list item) : static_env -> env -> Prop :=
  fun statics valuation => Forall (item_holds statics valuation) items.

Lemma no_tags (valuation : env) (t : flambda_type) :
  tag_names t = [] -> type_tags_of_blocks valuation t.
Proof. intros H x w Hin. rewrite H in Hin. destruct Hin. Qed.

Lemma alias_no_tags (t : flambda_type) (s : simple) :
  get_alias_opt t = Some s -> tag_names t = [].
Proof.
  destruct t as [ty | ty | nk ty | ty | ty];
    destruct ty as [ | [h | s'] | ]; intro H;
    try (cbv in H; discriminate H); reflexivity.
Qed.

Lemma item_holds_extended (tenv : Typing_env.t) (statics : static_env)
    (valuation valuation' : env) (i : item) :
  item_fits tenv i -> extended_from tenv valuation valuation' ->
  item_holds statics valuation i -> item_holds statics valuation' i.
Proof.
  intros (Hknown & Hfits & _ & _) Hext (v & Hv & Hkind & Hat & Hty).
  exists v. split; [rewrite (Hext _ Hknown); exact Hv | ].
  split; [exact Hkind | split; [exact Hat | ]].
  destruct Hfits as (_ & Hfree & _).
  apply
    (proj1
       (type_satisfied_coincide statics valuation valuation' v (snd i)
          (fun x Hx => eq_sym (Hext x (Hfree x Hx))))).
  exact Hty.
Qed.

Lemma items_hold_extended (tenv : Typing_env.t) (items : list item)
    (statics : static_env) (valuation valuation' : env) :
  Forall (item_fits tenv) items -> extended_from tenv valuation valuation' ->
  items_hold items statics valuation -> items_hold items statics valuation'.
Proof.
  unfold items_hold. intros Hfits Hext.
  induction Hfits as [ | i items Hi _ IH]; intro Hhold; [constructor | ].
  inversion Hhold as [ | i0 items0 Hi0 Hrest]; subst.
  constructor; [ | exact (IH Hrest)].
  exact (item_holds_extended tenv statics valuation valuation' i Hi Hext Hi0).
Qed.

Lemma item_fits_kept (tenv tenv' : Typing_env.t) (i : item) :
  typing_env_kept tenv tenv' -> item_fits tenv i -> item_fits tenv' i.
Proof.
  intros (_ & Hty & _ & Hn) (Hknown & Hfits & Hkind & Htags).
  split; [exact (Hn _ Hknown) | ]. split; [exact (Hty _ Hfits) | ].
  split; [exact Hkind | exact Htags].
Qed.

(* What the loop makes of the items. *)
Definition added (tenv : Typing_env.t) (items : list item)
    (tenv' : Typing_env.t) : Prop :=
  shown tenv (items_hold items) tenv' (fun _ _ => True).

Lemma added_nil (tenv : Typing_env.t) :
  typing_env_fits tenv -> added tenv [] tenv.
Proof.
  intro Hfits.
  apply
    (shown_weaken tenv tenv (items_hold []) (items_hold []) (items_hold [])
       (fun _ _ => True)).
  - intros statics valuation _ _ _ H. exact H.
  - intros statics valuation _. exact I.
  - exact (shown_same tenv (items_hold []) Hfits).
Qed.

Lemma added_cons (tenv tenv1 tenv' : Typing_env.t) (i : item)
    (items : list item) :
  Forall (item_fits tenv) items ->
  shown tenv (fun statics valuation => item_holds statics valuation i) tenv1
    (fun _ _ => True) ->
  added tenv1 items tenv' ->
  added tenv (i :: items) tenv'.
Proof.
  intros Hfits Hstep Hrest. unfold added.
  apply
    (shown_trans tenv tenv1 tenv' (items_hold (i :: items)) (items_hold items)
       (fun _ _ => True)); [ | exact Hrest].
  apply
    (shown_weaken tenv tenv1
       (fun statics valuation =>
          item_holds statics valuation i /\ items_hold items statics valuation)
       (items_hold (i :: items))
       (fun statics valuation => True /\ items_hold items statics valuation)
       (items_hold items)).
  - intros statics valuation _ _ _ H.
    inversion H as [ | i0 items0 Hi Hitems]; subst.
    split; [exact Hi | exact Hitems].
  - intros statics valuation [_ H]. exact H.
  - apply
      (shown_frame tenv tenv1
         (fun statics valuation => item_holds statics valuation i)
         (fun _ _ => True) (items_hold items)); [ | exact Hstep].
    intros statics valuation valuation' Hext H.
    exact
      (items_hold_extended tenv items statics valuation valuation' Hfits Hext
         H).
Qed.

(* The parameters that hold the values of their arguments hold values
   of the types of the arguments, which are aliases of them. *)
Lemma params_hold_items (statics : static_env) (valuation : env) :
  forall (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (ts : list flambda_type)
    (args : list simple),
    Forall2 (fun t s => get_alias_opt t = Some s) ts args ->
    Forall (fun i : item => kind (snd i) = fst (snd (fst i)))
      (items_of params kinds ts) ->
    params_hold statics valuation params kinds args ->
    items_hold (items_of params kinds ts) statics valuation.
Proof.
  induction params as [ | x params IH]; intros kinds ts args Hal Hkinds Hhold;
    [constructor | ].
  destruct kinds as [ | k kinds]; [constructor | ].
  destruct ts as [ | t ts]; [constructor | ].
  inversion Hal as [ | t0 s ts0 args' Hs Hal']; subst.
  cbn [items_of] in Hkinds |- *.
  inversion Hkinds as [ | i items Hk Hkinds']; subst.
  destruct Hhold as (vs & Heval & Hlook & Hkv & Hsub).
  cbn [eval_simples] in Heval.
  destruct (eval_simple valuation s) as [v | ] eqn:Hv; [ | discriminate Heval].
  destruct (eval_simples valuation args') as [vs' | ] eqn:Hvs;
    [ | discriminate Heval].
  injection Heval as <-.
  inversion Hlook as [ | x0 v0 params0 vs0 Hx Hlook']; subst.
  cbn [map] in Hkv. injection Hkv as Hkv1 Hkv'.
  cbn [map values_of_subkinds] in Hsub.
  apply andb_prop in Hsub. destruct Hsub as [Hat Hsub'].
  constructor.
  - exists v. split; [exact Hx | ]. split; [exact Hkv1 | ].
    split; [exact Hat | ].
    apply (proj2 (get_alias_satisfied statics valuation v t s Hs)).
    split; [exact Hv | ]. cbn in Hk. rewrite Hk. exact Hkv1.
  - apply (IH kinds ts args' Hal' Hkinds').
    exists vs'. split; [exact Hvs | ]. split; [exact Hlook' | ].
    split; [exact Hkv' | exact Hsub'].
Qed.

Lemma added_equations_added (tenv tenv' : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (ts : list flambda_type) (args : list simple) :
  Forall2 (fun t s => get_alias_opt t = Some s) ts args ->
  Forall (item_fits tenv) (items_of params kinds ts) ->
  added tenv (items_of params kinds ts) tenv' ->
  equations_added tenv params kinds args tenv'.
Proof.
  intros Hal Hfits (Hkept & Hterms & Hsem).
  split; [exact Hkept | split; [exact Hterms | ]].
  intros statics valuation Hvalid Hsat Htags Hhold.
  destruct
    (Hsem statics valuation Hvalid Hsat Htags
       (params_hold_items statics valuation params kinds ts args Hal
          (Forall_weaken _ _ _ (fun i Hi => proj1 (proj2 (proj2 Hi))) Hfits)
          Hhold))
    as (valuation' & Hext & Hsat' & Htags' & _).
  exists valuation'. split; [exact Hext | split; [exact Hsat' | exact Htags']].
Qed.

(* A type that names nothing fits every environment. *)
Lemma names_nothing_fits (tenv : Typing_env.t) (t : flambda_type) :
  names_nothing t -> type_well_formed t = true -> type_fits tenv t.
Proof.
  intros (Hfree & _ & _ & Heq & Hal) Hwf. split; [exact Hwf | ].
  split; [intros x Hx; rewrite Hfree in Hx; destruct Hx | ]. split.
  - intros s k Hin. destruct (Hal s k Hin) as (c & -> & Hk). exact Hk.
  - intros n k Hin. rewrite Heq in Hin. destruct Hin.
Qed.

Lemma bottom_fits (tenv : Typing_env.t) (k : flambda_kind) :
  type_fits tenv (bottom k).
Proof.
  apply names_nothing_fits.
  - destruct k as [ | [] | | ]; repeat split; intros s k' H; destruct H.
  - destruct k as [ | [] | | ]; reflexivity.
Qed.

(* The types that read as aliases of the arguments, as a list. *)
Lemma arg_types_split (R : readings) (tys : list T.t) (args : list simple) :
  arg_types_read R tys args ->
  exists ts : list flambda_type,
    Forall2 (type_reads R) tys ts
    /\ Forall2 (fun t s => get_alias_opt t = Some s) ts args.
Proof.
  unfold arg_types_read. intro H.
  induction H as [ | ty s tys args (t & Ht & Hs) _ (ts & Hts & Hal)].
  - exists []. split; constructor.
  - exists (t :: ts). split; constructor; assumption.
Qed.

(* ======================================================================== *)
(* 4. An equation and a meet                                                *)
(* ======================================================================== *)

Section Steps.

Variable R : readings.
Variable X : expr_readings.
Variable J : join_readings.
Hypothesis HE : environments R (name_of J) (subkind_of X).

(* An equation on a variable that holds a value of the type. *)
Lemma equation_shown (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
    (ty : T.t) (tenv : Typing_env.t) (x : variable) (t : flambda_type) :
  env_reads R te tenv ->
  name_of J nm = Some (Name_var x) ->
  type_reads R ty t ->
  typing_env_fits tenv ->
  type_fits tenv t ->
  equation_keeps R te nm ty ->
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       exists tenv' : Typing_env.t,
         env_reads R te' tenv'
         /\ shown tenv
              (fun statics valuation =>
                 exists v : value,
                   lookup x valuation = Some v
                   /\ type_satisfied statics valuation v t
                   /\ type_tags_of_blocks valuation t)
              tenv' (fun _ _ => True)).
Proof.
  intros Hte Hnm Hty Hfits Htfits Hkeeps.
  assert (Hasked : equation_asked R (name_of J) te nm ty tenv (Name_var x) t).
  { split; [exact Hte | split; [exact Hnm | split; [exact Hty | ]]].
    split; [exact Hfits | exact Htfits]. }
  pose proof
    (equation_answer_reads R (name_of J) (subkind_of X) HE te nm ty tenv
       (Name_var x) t Hasked) as Hreads.
  pose proof
    (equation_ok R (name_of J) (subkind_of X) HE te nm ty tenv (Name_var x) t
       Hasked) as Hok.
  pose proof
    (equation_terms R (name_of J) (subkind_of X) HE te nm ty tenv (Name_var x)
       t Hasked) as Hterms.
  m_weaken
    (if_returns_both _ _ _ Hreads
       (if_returns_both _ _ _ Hok (if_returns_both _ _ _ Hterms Hkeeps)))
    as te' ([tenv' Hte'] & Hok' & Hterms' & Hkeeps').
  exists tenv'. split; [exact Hte' | ].
  split; [exact (Hkeeps' tenv tenv' Hte Hte') | ].
  split; [exact (Hterms' tenv' Hte') | ].
  intros statics valuation Hvalid Hsat Htags (v & Hv & Hsatv & Htagsv).
  destruct
    (Hok' tenv' Hte' statics valuation v Hvalid Hsat Htags Htagsv Hv Hsatv)
    as (valuation' & Hext & Hsat' & Htags').
  exists valuation'.
  split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | exact I]]].
Qed.

(* A meet, of two types that a variable's value has. *)
Lemma meet_shown (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
    (t1 t2 : flambda_type) (x : variable) :
  meet_asked R te ty1 ty2 tenv t1 t2 ->
  Typing_env.mem None tenv (Name_var x) = true ->
  meet_keeps R te ty1 ty2 ->
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       match answer with
       | SimplifyPort.decl.Or_bottom.Bottom =>
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2)
       | SimplifyPort.decl.Or_bottom.Ok (ty, te1) =>
         exists (t : flambda_type) (tenv1 : Typing_env.t),
           type_reads R ty t
           /\ env_reads R te1 tenv1
           /\ type_fits tenv1 t
           /\ shown tenv
                (fun statics valuation =>
                   exists v : value,
                     lookup x valuation = Some v
                     /\ type_satisfied statics valuation v t1
                     /\ type_satisfied statics valuation v t2
                     /\ type_tags_of_blocks valuation t1
                     /\ type_tags_of_blocks valuation t2)
                tenv1
                (fun statics valuation =>
                   exists v : value,
                     lookup x valuation = Some v
                     /\ type_satisfied statics valuation v t
                     /\ type_tags_of_blocks valuation t)
       end).
Proof.
  intros Hasked Hknown Hkeeps.
  pose proof
    (meet_answer_reads R (name_of J) (subkind_of X) HE te ty1 ty2 tenv t1 t2
       Hasked) as Hreads.
  pose proof
    (meet_ok R (name_of J) (subkind_of X) HE te ty1 ty2 tenv t1 t2 Hasked)
    as Hok.
  pose proof
    (meet_bottom R (name_of J) (subkind_of X) HE te ty1 ty2 tenv t1 t2 Hasked)
    as Hbottom.
  pose proof
    (meet_terms R (name_of J) (subkind_of X) HE te ty1 ty2 tenv t1 t2 Hasked)
    as Hterms.
  m_weaken
    (if_returns_both _ _ _ Hreads
       (if_returns_both _ _ _ Hok
          (if_returns_both _ _ _ Hbottom
             (if_returns_both _ _ _ Hterms Hkeeps))))
    as answer (Hreads' & Hok' & Hbottom' & Hterms' & Hkeeps').
  destruct answer as [[ty te1] | ]; cbv beta iota.
  - destruct (Hreads' ty te1 eq_refl) as [[t Ht] [tenv1 Hte1]].
    destruct Hasked as (Hte & Hty1 & Hty2 & Hwf).
    destruct (Hkeeps' ty te1 tenv tenv1 t1 t eq_refl Hte Hte1 Hty1 Ht)
      as (Hkept & Hfits & _).
    exists t, tenv1.
    split; [exact Ht | split; [exact Hte1 | split; [exact Hfits | ]]].
    split; [exact Hkept | ].
    split; [exact (Hterms' ty te1 tenv1 t eq_refl Hte1 Ht) | ].
    intros statics valuation Hvalid Hsat Htags
      (v & Hv & Hv1 & Hv2 & Htags1 & Htags2).
    destruct
      (Hok' ty te1 tenv1 t eq_refl Hte1 Ht statics valuation v
         (conj Hvalid (conj Hsat (conj Htags (conj Htags1 Htags2)))) Hv1 Hv2)
      as (valuation' & Hext & Hsat' & Hvt & Htags' & Htagst).
    exists valuation'.
    split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | ]]].
    exists v. split; [rewrite (Hext x Hknown); exact Hv | ].
    split; [exact Hvt | exact Htagst].
  - exact (Hbottom' eq_refl).
Qed.

(* The equation of a step of the loop, after what was shown before it:
   the environment that it answers is shown from the environment of
   the start of the step, and the loop goes on from it. *)
Lemma equation_step (bps : list SimplifyPort.decl.Bound_parameter.t)
    (tys : list T.t) (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
    (ty1 : T.t) (tenv tenv1 : Typing_env.t) (i : item) (t1 : flambda_type) :
  env_reads R te1 tenv1 ->
  name_of J nm = Some (Name_var (fst (fst i))) ->
  type_reads R ty1 t1 ->
  typing_env_fits tenv1 ->
  type_fits tenv1 t1 ->
  shown tenv (fun statics valuation => item_holds statics valuation i) tenv1
    (fun statics valuation =>
       exists v : value,
         lookup (fst (fst i)) valuation = Some v
         /\ type_satisfied statics valuation v t1
         /\ type_tags_of_blocks valuation t1) ->
  equation_keeps R te1 nm ty1
  /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
       (fun te' => loop_asks R te' bps tys) ->
  if_returns (T.Typing_env.add_equation te1 nm ty1)
    (fun te' =>
       exists tenv' : Typing_env.t,
         env_reads R te' tenv'
         /\ shown tenv (fun statics valuation => item_holds statics valuation i)
              tenv' (fun _ _ => True)
         /\ loop_asks R te' bps tys).
Proof.
  intros Hte1 Hnm Hty1 Hfits Htfits Hbefore [Hkeeps Hrest].
  m_weaken
    (if_returns_both _ _ _
       (equation_shown te1 nm ty1 tenv1 (fst (fst i)) t1 Hte1 Hnm Hty1 Hfits
          Htfits Hkeeps)
       Hrest)
    as te' [(tenv' & Hte' & Hshown) Hasks].
  exists tenv'. split; [exact Hte' | split; [ | exact Hasks]].
  exact (shown_trans tenv tenv1 tenv' _ _ _ Hbefore Hshown).
Qed.

End Steps.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

Theorem add_equations_on_params : add_equations_on_params_statement.
Proof.
  intros R X J HE HP te is_recursive params' tys tenv params kinds args
    Hte [Hparams Hkinds] Hargs (Hfits & Hknown & Htys) Hasks.
  destruct (arg_types_split R tys args Hargs) as (ts & Hts & Halias).
  unfold SimplifyPort.Join_points.add_equations_on_params.
  m_with (params_to_list R X J HP params') as bps Hbps.
  cbv zeta.
  rewrite <- Hbps in Hparams, Hkinds, Hasks. clear Hbps. subst params.
  (* The parameters with the types of their arguments fit. *)
  assert
    (Hitems :
       Forall (item_fits tenv) (items_of (map (param_var J) bps) kinds ts)).
  { clear Hasks Hargs Hte Hkinds.
    revert kinds tys ts Hknown Htys Hts Halias.
    generalize args.
    induction bps as [ | p bps IH];
      intros args0 kinds tys0 ts Hknown Htys Hts Halias; [constructor | ].
    destruct kinds as [ | k kinds]; [constructor | ].
    destruct ts as [ | t ts]; [constructor | ].
    inversion Hts as [ | ty t0 tys1 ts0 Ht Hts']; subst.
    inversion Htys as [ | ty0 k0 tys2 kinds0 Hty Htys']; subst.
    inversion Halias as [ | t1 s ts1 args1 Hs Halias']; subst.
    cbn [map] in Hknown. inversion Hknown as [ | x xs Hx Hknown']; subst.
    cbn [map items_of]. constructor.
    - destruct (Hty t Ht) as [Htfits Hkind].
      split; [exact Hx | split; [exact Htfits | split; [exact Hkind | ]]].
      exact (alias_no_tags t s Hs).
    - exact (IH args1 kinds tys1 ts Hknown' Htys' Hts' Halias'). }
  apply
    (if_returns_weaken _
       (fun te' =>
          exists tenv' : Typing_env.t,
            env_reads R te' tenv'
            /\ added tenv (items_of (map (param_var J) bps) kinds ts) tenv')
       _);
    [ | intros te' (tenv' & Hte' & Hadded); exists tenv';
        split; [exact Hte' | ];
        exact
          (added_equations_added tenv tenv' _ kinds ts args Halias Hitems
             Hadded)].
  clear Hknown Htys Halias Hargs.
  match goal with
  | |- if_returns (?F _ _ _) _ => set (loop := F)
  end.
  revert te tenv kinds ts Hte Hfits Hkinds Hts Hitems Hasks.
  generalize tys.
  induction bps as [ | p bps IH];
    intros tys1 te tenv kinds ts Hte Hfits Hkinds Hts Hitems Hasks.
  - (* No parameter is left. *)
    unfold loop. cbv beta iota. unfold seq.
    m_any u. m_ret. exists tenv. split; [exact Hte | ].
    exact (added_nil tenv Hfits).
  - unfold loop. cbv beta iota. fold loop.
    destruct tys1 as [ | ty tys1].
    + (* More parameters than types: the function stops. *)
      m_any tmp1. apply if_returns_never. intros n s a s'.
      apply fatal_errorf_args_never_returns.
    + inversion Hkinds as [ | p0 k bps0 kinds' Hk Hkinds']; subst.
      inversion Hts as [ | ty0 t tys0 ts' Ht Hts']; subst.
      cbn [map items_of] in Hitems |- *.
      inversion Hitems as [ | i items Hi Hitems']; subst.
      cbn [loop_asks] in Hasks. cbv beta zeta in Hasks.
      destruct k as [k sk].
      m_with (if_returns_both _ _ _ (param_name R X J HP p) Hasks)
        as nm [Hnm Hasks1].
      m_with (if_returns_both _ _ _ (param_kind R X J HP p) Hasks1)
        as ks [Hks Hasks2].
      subst ks.
      apply
        (if_returns_bind _ _
           (fun te1 =>
              exists tenv1 : Typing_env.t,
                env_reads R te1 tenv1
                /\ shown tenv
                     (fun statics valuation =>
                        item_holds statics valuation
                          (param_var J p, (k, sk), t))
                     tenv1 (fun _ _ => True)
                /\ loop_asks R te1 bps tys1)).
      * (* The step on the parameter. *)
        m_with Hasks2 as useful Hasks3.
        destruct Hi as (Hknown & Htfits & Hkind & Htags).
        cbn [fst snd] in Hknown, Htfits, Hkind, Htags.
        destruct useful.
        -- (* Its subkind says something: a meet, then an equation. *)
           m_with
             (if_returns_both _ _ _
                (subkind_kind R X J HP (snd (param_parts J p)) k sk Hk)
                Hasks3)
             as raw_kind [Hraw Hasks4].
           m_assoc.
           m_with Hasks4 as width [Hwidth Hasks5]. subst width.
           m_with
             (if_returns_both _ _ _
                (subkind_type_reads R (name_of J) (subkind_of X) HE None
                   (snd (param_parts J p)) k sk Hk)
                (if_returns_both _ _ _
                   (subkind_type_ok R (name_of J) (subkind_of X) HE None
                      (snd (param_parts J p)) k sk Hk)
                   Hasks5))
             as ty_kind ([t1 Ht1] & Hok & Hmk & Hasks6).
           destruct (Hok t1 Ht1) as (Hkind1 & _ & Hnames & Hwf1 & Hvalues).
           assert (Hasked : meet_asked R te ty_kind ty tenv t1 t).
           { split; [exact Hte | split; [exact Ht1 | split; [exact Ht | ]]].
             split; [exact Hfits | ].
             split; [exact (names_nothing_fits tenv t1 Hnames Hwf1) | ].
             split; [exact Htfits | ]. rewrite Hkind1, Hkind. reflexivity. }
           m_with
             (if_returns_both _ _ _
                (meet_shown R X J HE te ty_kind ty tenv t1 t (param_var J p)
                   Hasked Hknown Hmk)
                Hasks6)
             as answer [Hans Hasks7].
           destruct answer as [[meet_ty te1] | ]; cbv beta iota in Hans, Hasks7.
           ++ destruct Hans as (t' & tenv1 & Ht' & Hte1 & Hfits' & Hshown).
              apply
                (equation_step R X J HE bps tys1 te1 nm meet_ty tenv tenv1
                   (param_var J p, (k, sk), t) t' Hte1 Hnm Ht'
                   (proj1 (proj1 Hshown)) Hfits');
                [ | exact Hasks7].
              refine (shown_weaken tenv tenv1 _ _ _ _ _ _ Hshown).
              ** intros statics valuation _ _ _ (v & Hv & Hvk & Hat & Hvt).
                 exists v. split; [exact Hv | ].
                 split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                 split; [exact Hvt | ].
                 destruct Hnames as (_ & _ & Hnotags & _).
                 split; [exact (no_tags valuation t1 Hnotags) | ].
                 exact (no_tags valuation t Htags).
              ** intros statics valuation H. exact H.
           ++ (* The meet is bottom: no valuation is as asked. *)
              m_with
                (if_returns_both _ _ _ (bottom_reads R X J HP raw_kind)
                   Hasks7)
                as ty_bottom [Hbot Hasks8].
              apply
                (equation_step R X J HE bps tys1 te nm ty_bottom tenv tenv
                   (param_var J p, (k, sk), t) (bottom (kind_of raw_kind))
                   Hte Hnm Hbot Hfits (bottom_fits tenv _));
                [ | exact Hasks8].
              apply
                (shown_weaken tenv tenv (fun _ _ => False) _
                   (fun _ _ => False) _);
                [ | intros statics valuation H; destruct H
                  | exact (shown_same tenv (fun _ _ => False) Hfits)].
              intros statics valuation Hvalid Hsat Htagsv
                (v & Hv & Hvk & Hat & Hvt).
              apply (Hans statics valuation v).
              ** destruct Hnames as (_ & _ & Hnotags & _).
                 split; [exact Hvalid | split; [exact Hsat | ]].
                 split; [exact Htagsv | ].
                 split; [exact (no_tags valuation t1 Hnotags) | ].
                 exact (no_tags valuation t Htags).
              ** split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                 exact Hvt.
        -- (* Its subkind says nothing: the equation. *)
           apply
             (equation_step R X J HE bps tys1 te nm ty tenv tenv
                (param_var J p, (k, sk), t) t Hte Hnm Ht Hfits Htfits);
             [ | exact Hasks3].
           refine
             (shown_weaken tenv tenv _ _ _ _ _ _
                (shown_same tenv
                   (fun statics valuation =>
                      item_holds statics valuation
                        (param_var J p, (k, sk), t))
                   Hfits)).
           ++ intros statics valuation _ _ _ H. exact H.
           ++ intros statics valuation (v & Hv & _ & _ & Hvt).
              exists v. split; [exact Hv | split; [exact Hvt | ]].
              exact (no_tags valuation t Htags).
      * (* The rest of the loop, from the environment of the step. *)
        intros te1 (tenv1 & Hte1 & Hstep & Hasks').
        m_weaken
          (IH tys1 te1 tenv1 kinds' ts' Hte1 (proj1 (proj1 Hstep)) Hkinds'
             Hts'
             (Forall_weaken _ _ _
                (fun i Hi => item_fits_kept tenv tenv1 i (proj1 Hstep) Hi)
                Hitems')
             Hasks')
          as te' (tenv' & Hte' & Hadded).
        exists tenv'. split; [exact Hte' | ].
        exact (added_cons tenv tenv1 tenv' _ _ Hitems' Hstep Hadded).
Qed.
