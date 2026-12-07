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

(* Proofs of the statements of FlambdaContextModuloSpec.v. Nothing here
   needs review.

   The three statements of a handler and of the body of code replaced
   follow the proofs of FlambdaContextWhereSpec.v, which are in the
   section [From] of FlambdaContextProofs.v. They use its lemma
   [transfer] with two properties to carry. Forwards: an exit is
   answered by an exit whose values and heap the comparison relates to
   those of the first. Backwards: the state goes wrong or exits. The
   first needs the comparison to be reflexive at an exit, and transitive
   where a handler or a body is replaced.

   The statements of a context are by induction on the context, as
   FlambdaContextProofs.plug_refines. Where the hole is in the body of a
   binder, the two states take the same step, or both are undefined, and
   the induction is used at the state after the step, whose heap still
   binds every location that the state holds. Where the hole is in a
   handler or in the body of code, the three statements above give the
   result, with that condition on the heap as the predicate that a step
   keeps. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaWellFormedSpec FlambdaContextSpec FlambdaContextProofs
  FlambdaContextWhereSpec FlambdaLocationsMachineSpec
  FlambdaLocationsMachineProofs FlambdaExitWorldSpec FlambdaExitWorldProofs
  FlambdaUpToLocationsSpec FlambdaRefinesModuloRenamingSpec
  FlambdaRefinesModuloSpec FlambdaRefinesModuloProofs
  FlambdaContextModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* Refinement modulo a comparison, read on behaviours                       *)
(* ======================================================================== *)

(* The state exits by [k] with values and a heap that [E] relates to [vs]
   and [hp]. *)
Definition exits_modulo (E : exit_comparison) (s : state)
    (k : continuation) (vs : list value) (hp : heap) : Prop :=
  ∃ (vs' : list value) (hp' : heap),
    behaves s (Exits k vs' hp') ∧ E vs hp vs' hp'.

(* The state exits, by some continuation with some values and heap. *)
Definition exits_some (s : state) : Prop :=
  ∃ (k : continuation) (vs : list value) (hp : heap),
    behaves s (Exits k vs hp).

(* [refines_modulo] said of behaviours, with no world. *)
Definition refines_modulo_behaviours (E : exit_comparison)
    (source target : state) : Prop :=
  (∀ (k : continuation) (vs : list value) (hp : heap),
     behaves source (Exits k vs hp) -> exits_modulo E target k vs hp)
  ∧ (∀ b : behaviour,
       b <> Diverges ->
       behaves target b ->
       behaves source Goes_wrong ∨ exits_some source).

Lemma exits_some_world (s : state) :
  exits_some s <-> ∃ w : exit_world, exits_world s w.
Proof.
  split.
  - intros (k & vs & hp & Hexit). apply exits_world_behaves in Hexit.
    destruct Hexit as (statics & rd & Hw). eexists. exact Hw.
  - intros [w Hw]. exists (exit_cont w), (exit_values w), (exit_heap w).
    exact (exits_world_exits s w Hw).
Qed.

(* The relation [worlds_modulo] reads only the continuation, the values
   and the heap of a world, which the behaviour of an exit has. *)
Lemma refines_modulo_behaviours_iff (E : exit_comparison)
    (source target : state) :
  refines_modulo E source target
  <-> refines_modulo_behaviours E source target.
Proof.
  unfold refines_modulo, refines_world, refines_modulo_behaviours. split.
  - intros [Hexits Hends]. split.
    + intros k vs hp Hsource.
      apply exits_world_behaves in Hsource.
      destruct Hsource as (statics & rd & Hw).
      destruct (Hexits _ Hw) as (w' & Hw' & Hk & Hcompared).
      simpl in Hk, Hcompared.
      exists (exit_values w'), (exit_heap w').
      split; [ | exact Hcompared ].
      rewrite Hk. exact (exits_world_exits target w' Hw').
    + intros b Hnot Htarget.
      destruct (Hends b Hnot Htarget) as [Hwrong | Hw];
        [ left; exact Hwrong | right ].
      apply exits_some_world, Hw.
  - intros [Hexits Hends]. split.
    + intros w Hw.
      destruct (Hexits _ _ _ (exits_world_exits source w Hw))
        as (vs' & hp' & Htarget & Hcompared).
      apply exits_world_behaves in Htarget.
      destruct Htarget as (statics & rd & Hw').
      eexists. split; [ exact Hw' | ].
      split; [ reflexivity | exact Hcompared ].
    + intros b Hnot Htarget.
      destruct (Hends b Hnot Htarget) as [Hwrong | Hsome];
        [ left; exact Hwrong | right ].
      apply exits_some_world, Hsome.
Qed.

(* Where the source and the target both step, the refinement of the two
   states is that of the states that they step to. *)
Lemma refines_modulo_step (E : exit_comparison) (s s' t t' : state) :
  step s = Step s' ->
  step t = Step t' ->
  refines_modulo E s' t' ->
  refines_modulo E s t.
Proof.
  intros Hs Ht Hrefines.
  apply refines_modulo_behaviours_iff in Hrefines.
  apply refines_modulo_behaviours_iff.
  destruct Hrefines as [Hexits Hends]. split.
  - intros k vs hp Hsource.
    apply (step_equivalent s s' Hs) in Hsource.
    destruct (Hexits k vs hp Hsource) as (vs' & hp' & Htarget & Hcompared).
    exists vs', hp'.
    split; [ apply (step_equivalent t t' Ht), Htarget | exact Hcompared ].
  - intros b Hnot Htarget. apply (step_equivalent t t' Ht) in Htarget.
    destruct (Hends b Hnot Htarget) as [Hwrong | (k & vs & hp & Hexit)];
      [ left; apply (step_equivalent s s' Hs), Hwrong | right ].
    exists k, vs, hp. apply (step_equivalent s s' Hs), Hexit.
Qed.

(* A source whose step is undefined refines every target. *)
Lemma refines_modulo_undefined (E : exit_comparison) (s t : state) :
  step s = Undefined -> refines_modulo E s t.
Proof.
  intros Hs. apply refines_modulo_behaviours_iff. split.
  - intros k vs hp Hsource. apply step_behaves in Hsource.
    rewrite Hs in Hsource. simpl in Hsource. discriminate Hsource.
  - intros b _ _. left. apply step_undefined_wrong, Hs.
Qed.

(* ======================================================================== *)
(* The two properties to carry                                              *)
(* ======================================================================== *)

(* Forwards: an exit is answered by one that [E] relates to it. *)
Definition exits_carried_modulo (E : exit_comparison) (s : state)
    (b : behaviour) : Prop :=
  match b with
  | Exits k vs hp => exits_modulo E s k vs hp
  | Goes_wrong | Diverges => True
  end.

(* Backwards: where the behaviour is not divergence, the state goes
   wrong or exits. *)
Definition wrong_or_exits (s : state) (b : behaviour) : Prop :=
  b <> Diverges -> behaves s Goes_wrong ∨ exits_some s.

(* A refinement modulo a transitive comparison carries the first from
   the source to the target. *)
Lemma exits_carried_modulo_refines (E : exit_comparison)
    (source target : state) (b : behaviour) :
  comparison_transitive E ->
  refines_modulo E source target ->
  exits_carried_modulo E source b ->
  exits_carried_modulo E target b.
Proof.
  intros Htrans Hrefines.
  destruct b as [k vs hp | | ]; simpl; [ | auto | auto ].
  intros (vs' & hp' & Hsource & Hcompared).
  apply refines_modulo_behaviours_iff in Hrefines.
  destruct (proj1 Hrefines k vs' hp' Hsource)
    as (vs'' & hp'' & Htarget & Hcompared').
  exists vs'', hp''.
  split; [ exact Htarget | exact (Htrans _ _ _ _ _ _ Hcompared Hcompared') ].
Qed.

(* And a refinement carries the second from the target to the source. *)
Lemma wrong_or_exits_refines (E : exit_comparison) (source target : state)
    (b : behaviour) :
  refines_modulo E source target ->
  wrong_or_exits target b ->
  wrong_or_exits source b.
Proof.
  intros Hrefines Hcarried Hterm.
  apply refines_modulo_behaviours_iff in Hrefines.
  destruct Hrefines as [_ Hends].
  destruct (Hcarried Hterm) as [Hwrong | (k & vs & hp & Hexit)];
    [ apply (Hends Goes_wrong); [ discriminate | exact Hwrong ]
    | apply (Hends (Exits k vs hp)); [ discriminate | exact Hexit ] ].
Qed.

(* ======================================================================== *)
(* Refinement modulo a comparison from the states that have a predicate     *)
(* ======================================================================== *)

(* The two states have [inv] together, and the first, if it has it,
   refines the second modulo [E]. *)
Definition refines_modulo_from (E : exit_comparison) (inv : state -> Prop)
    (source target : state) : Prop :=
  (inv source <-> inv target) ∧ (inv source -> refines_modulo E source target).

Section From_modulo.

Variable E : exit_comparison.

Hypothesis E_refl : comparison_reflexive E.

Hypothesis E_trans : comparison_transitive E.

(* A predicate on states that a step keeps. *)
Variable inv : state -> Prop.

Hypothesis inv_step :
  ∀ s s' : state, inv s -> step s = Step s' -> inv s'.

(* Relations between handlers, and between the bodies of code, from the
   source to the target and back, as in the section [From] of
   FlambdaContextProofs.v, with the refinement modulo [E]. *)
Variable forwards backwards
  : list variable -> handler_metadata -> env -> expr -> expr -> Prop.

Variable code_forwards code_backwards :
  code_id -> list variable -> variable -> continuation -> continuation ->
  code_metadata -> expr -> expr -> Prop.

Hypothesis forwards_refines :
  ∀ (params : list variable) (metadata : handler_metadata) (def_vars : env)
    (source target : expr) (vs : list value) (handler_vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    forwards params metadata def_vars source target ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    bind_params params vs def_vars = Some handler_vars ->
    refines_modulo_from E inv (State source handler_vars conts statics hp rd)
      (State target handler_vars conts statics hp rd).

Hypothesis backwards_refines :
  ∀ (params : list variable) (metadata : handler_metadata) (def_vars : env)
    (target source : expr) (vs : list value) (handler_vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap) (rd : read_record),
    backwards params metadata def_vars target source ->
    map kind_of_value vs = hm_params_kinds metadata ->
    values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
    bind_params params vs def_vars = Some handler_vars ->
    refines_modulo_from E inv (State source handler_vars conts statics hp rd)
      (State target handler_vars conts statics hp rd).

Hypothesis code_forwards_refines :
  ∀ (id : code_id) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (source target : expr) (vs : list value) (callee : value)
    (callee_vars : env) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record)
    (slots : list (value_slot * value)),
    code_forwards id params my_closure ret exn metadata source target ->
    bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
    map kind_of_value vs = unarize (cm_params_arity metadata) ->
    kind_of_value callee = Value ->
    (cm_is_my_closure_used metadata = true ->
     closure_of statics callee = Some (id, slots)) ->
    values_of_subkinds statics vs (cm_params_subkinds metadata) = true ->
    refines_modulo_from E inv
      (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
         rd)
      (State target callee_vars [(ret, return_to); (exn, exn_to)] statics hp
         rd).

Hypothesis code_backwards_refines :
  ∀ (id : code_id) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (target source : expr) (vs : list value) (callee : value)
    (callee_vars : env) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record)
    (slots : list (value_slot * value)),
    code_backwards id params my_closure ret exn metadata target source ->
    bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
    map kind_of_value vs = unarize (cm_params_arity metadata) ->
    kind_of_value callee = Value ->
    (cm_is_my_closure_used metadata = true ->
     closure_of statics callee = Some (id, slots)) ->
    values_of_subkinds statics vs (cm_params_subkinds metadata) = true ->
    refines_modulo_from E inv
      (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
         rd)
      (State target callee_vars [(ret, return_to); (exn, exn_to)] statics hp
         rd).

(* An expression under environments refines it modulo [E] under ones
   whose closures have refining handlers and whose code has refining
   bodies, when both states have [inv]. Both runs are compared from the
   same state at each exit and at each replaced handler or body. *)
Lemma related_states_refines_modulo_from (e : expr) (vars : env)
    (conts conts' : cont_env) (statics statics' : static_env) (hp : heap)
    (rd : read_record) :
  inv (State e vars conts statics hp rd) ->
  inv (State e vars conts' statics' hp rd) ->
  cont_env_related forwards conts conts' ->
  cont_env_related backwards conts' conts ->
  statics_related_where code_forwards statics statics' ->
  statics_related_where code_backwards statics' statics ->
  refines_modulo E (State e vars conts statics hp rd)
    (State e vars conts' statics' hp rd).
Proof.
  intros Hinv Hinv' Hrel Hrel' Hstatics Hstatics'.
  apply refines_modulo_behaviours_iff. split.
  - intros k vs hp' [n [rd' Hrun]].
    refine (transfer forwards code_forwards inv inv_step
      (exits_carried_modulo E) _ _ _ _ _ _ _ n e vars conts conts' statics
      statics' hp rd (Exits k vs hp') Hrel Hstatics Hinv' _).
    + intros s s' b Hstep.
      destruct b as [k' vs' hp'' | | ]; simpl; [ | auto | auto ].
      intros (vs'' & hp''' & Hb & Hcompared).
      exists vs'', hp'''.
      split; [ apply (step_equivalent s s' Hstep), Hb | exact Hcompared ].
    + intros s k' vs' hp'' rd'' Hstep. exists vs', hp''.
      split; [ | apply E_refl ].
      apply (step_behaves s (Exits k' vs' hp'')). rewrite Hstep.
      reflexivity.
    + intros s _. exact I.
    + intros params metadata def_vars source target vs' handler_vars conts''
        statics'' hp'' rd'' Hrelated Hkinds Hsubkinds Hbind.
      exact
        (proj2
           (proj1
              (forwards_refines _ _ _ _ _ _ _ _ _ _ rd'' Hrelated Hkinds
                 Hsubkinds Hbind))).
    + intros params metadata def_vars source target vs' handler_vars conts''
        statics'' hp'' rd'' b Hrelated Hsource Hkinds Hsubkinds Hbind.
      apply (exits_carried_modulo_refines E _ _ b E_trans).
      exact
        (proj2
           (forwards_refines _ _ _ _ _ _ _ _ _ _ rd'' Hrelated Hkinds
              Hsubkinds Hbind)
           Hsource).
    + intros id params my_closure ret exn metadata source target vs' callee
        callee_vars return_to exn_to statics'' hp'' rd'' slots Hrelated Hbind
        Hkinds Hvalue Hclosure Hstated.
      exact
        (proj2
           (proj1
              (code_forwards_refines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd''
                 _ Hrelated Hbind Hkinds Hvalue Hclosure Hstated))).
    + intros id params my_closure ret exn metadata source target vs' callee
        callee_vars return_to exn_to statics'' hp'' rd'' slots b Hrelated
        Hsource Hbind Hkinds Hvalue Hclosure Hstated.
      apply (exits_carried_modulo_refines E _ _ b E_trans).
      exact
        (proj2
           (code_forwards_refines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd''
              _ Hrelated Hbind Hkinds Hvalue Hclosure Hstated)
           Hsource).
    + rewrite Hrun. simpl. auto.
  - intros b Hterm Hb. destruct (behaves_ended _ _ Hterm Hb) as [n Hended].
    refine (transfer backwards code_backwards inv inv_step wrong_or_exits
      _ _ _ _ _ _ _ n e vars conts' conts statics' statics hp rd b Hrel'
      Hstatics' Hinv Hended Hterm).
    + intros s s' b' Hstep Hcarried Hterm'.
      destruct (Hcarried Hterm') as [Hwrong | (k & vs & hp' & Hexit)];
        [ left; apply (step_equivalent s s' Hstep), Hwrong | right ].
      exists k, vs, hp'. apply (step_equivalent s s' Hstep), Hexit.
    + intros s k vs hp' rd' Hstep _. right. exists k, vs, hp'.
      apply (step_behaves s (Exits k vs hp')). rewrite Hstep. reflexivity.
    + intros s Hstep _. left. apply step_undefined_wrong, Hstep.
    + intros params metadata def_vars target source vs handler_vars conts''
        statics'' hp'' rd'' Hrelated Hkinds Hsubkinds Hbind.
      exact
        (proj1
           (proj1
              (backwards_refines _ _ _ _ _ _ _ _ _ _ rd'' Hrelated Hkinds
                 Hsubkinds Hbind))).
    + intros params metadata def_vars target source vs handler_vars conts''
        statics'' hp'' rd'' b' Hrelated Htarget Hkinds Hsubkinds Hbind.
      destruct
        (backwards_refines _ _ _ _ _ _ _ conts'' statics'' hp'' rd'' Hrelated
           Hkinds Hsubkinds Hbind)
        as [Htogether Hrefines].
      apply (wrong_or_exits_refines E _ _ b').
      exact (Hrefines (proj2 Htogether Htarget)).
    + intros id params my_closure ret exn metadata target source vs callee
        callee_vars return_to exn_to statics'' hp'' rd'' slots Hrelated Hbind
        Hkinds Hvalue Hclosure Hstated.
      exact
        (proj1
           (proj1
              (code_backwards_refines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd''
                 _ Hrelated Hbind Hkinds Hvalue Hclosure Hstated))).
    + intros id params my_closure ret exn metadata target source vs callee
        callee_vars return_to exn_to statics'' hp'' rd'' slots b' Hrelated
        Htarget Hbind Hkinds Hvalue Hclosure Hstated.
      destruct
        (code_backwards_refines _ _ _ _ _ _ _ _ _ _ _ return_to exn_to
           statics'' hp'' rd'' _ Hrelated Hbind Hkinds Hvalue Hclosure
           Hstated)
        as [Htogether Hrefines].
      apply (wrong_or_exits_refines E _ _ b').
      exact (Hrefines (proj2 Htogether Htarget)).
Qed.

(* The case of one static environment. *)
Lemma related_envs_refines_modulo_from (e : expr) (vars : env)
    (conts conts' : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  inv (State e vars conts statics hp rd) ->
  inv (State e vars conts' statics hp rd) ->
  cont_env_related forwards conts conts' ->
  cont_env_related backwards conts' conts ->
  refines_modulo E (State e vars conts statics hp rd)
    (State e vars conts' statics hp rd).
Proof.
  intros Hinv Hinv' Hrel Hrel'.
  apply related_states_refines_modulo_from; try assumption;
    apply statics_related_where_refl.
Qed.

(* A [Let_cont] refines modulo [E] the same with a handler replaced by a
   related one, when both states have [inv]. *)
Lemma let_cont_handler_refines_modulo_related (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  inv
    (State
       (Let_cont_non_recursive k (Handler params metadata handler) body)
       vars conts statics hp rd) ->
  inv
    (State
       (Let_cont_non_recursive k (Handler params metadata handler') body)
       vars conts statics hp rd) ->
  forwards params metadata vars handler handler' ->
  backwards params metadata vars handler' handler ->
  refines_modulo E
    (State
       (Let_cont_non_recursive k (Handler params metadata handler) body)
       vars conts statics hp rd)
    (State
       (Let_cont_non_recursive k (Handler params metadata handler') body)
       vars conts statics hp rd).
Proof.
  intros Hinv Hinv' Hforwards Hbackwards.
  eapply refines_modulo_step;
    [ apply step_let_cont_non_recursive | apply step_let_cont_non_recursive
    | ].
  apply related_envs_refines_modulo_from;
    [ exact
        (inv_step _ _ Hinv
           (step_let_cont_non_recursive k (Handler params metadata handler)
              body vars conts statics hp rd))
    | exact
        (inv_step _ _ Hinv'
           (step_let_cont_non_recursive k (Handler params metadata handler')
              body vars conts statics hp rd))
    | | ];
    (apply Forall2_cons; [ | apply cont_env_related_refl ]);
    (split; [ reflexivity | ]);
    (apply Closure_related;
      [ apply Handler_related; assumption | apply cont_env_related_refl
      | apply Forall2_nil ]).
Qed.

(* The same for recursive handlers, any number of them replaced. *)
Lemma let_cont_recursive_handlers_refine_modulo_related
    (handlers handlers' : list (continuation * continuation_handler))
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record) :
  inv (State (Let_cont_recursive handlers body) vars conts statics hp rd) ->
  inv (State (Let_cont_recursive handlers' body) vars conts statics hp rd) ->
  handlers_bind_statics handlers = handlers_bind_statics handlers' ->
  handlers_related forwards vars handlers handlers' ->
  handlers_related backwards vars handlers' handlers ->
  refines_modulo E
    (State (Let_cont_recursive handlers body) vars conts statics hp rd)
    (State (Let_cont_recursive handlers' body) vars conts statics hp rd).
Proof.
  intros Hinv Hinv' Hbinds Hhandlers Hhandlers'.
  destruct (handlers_bind_statics handlers) eqn:Hsource;
    [ apply refines_modulo_undefined; rewrite step_let_cont_recursive, Hsource;
      reflexivity
    | ].
  assert (Hstep :
    ∀ group : list (continuation * continuation_handler),
      handlers_bind_statics group = false ->
      step (State (Let_cont_recursive group body) vars conts statics hp rd)
      = Step
          (State body vars (rec_closures group vars conts ++ conts) statics
             hp rd)).
  { intros group Hgroup. rewrite step_let_cont_recursive, Hgroup.
    reflexivity. }
  apply (refines_modulo_step E _ _ _ _ (Hstep handlers Hsource)
    (Hstep handlers' (eq_sym Hbinds))).
  apply related_envs_refines_modulo_from;
    [ exact (inv_step _ _ Hinv (Hstep handlers Hsource))
    | exact (inv_step _ _ Hinv' (Hstep handlers' (eq_sym Hbinds)))
    | | ];
    (apply Forall2_app; [ | apply cont_env_related_refl ]);
    (apply rec_closures_related; [ assumption | apply cont_env_related_refl ]).
Qed.

(* A [Let_static] refines modulo [E] the same with the body of a piece of
   code replaced by one related at the code id that the code is bound
   to, when both states have [inv]. *)
Lemma let_static_code_refines_modulo_related (before : list static_binding)
    (id : code_id) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (code_body code_body' : expr) (after : list static_binding) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  inv
    (State
       (Let_static
          (before
           ++ Bind_code id
                (Code params my_closure ret exn metadata code_body)
           :: after)
          body)
       vars conts statics hp rd) ->
  inv
    (State
       (Let_static
          (before
           ++ Bind_code id
                (Code params my_closure ret exn metadata code_body')
           :: after)
          body)
       vars conts statics hp rd) ->
  binds_statics code_body = binds_statics code_body' ->
  code_forwards id params my_closure ret exn metadata code_body code_body' ->
  code_backwards id params my_closure ret exn metadata code_body'
    code_body ->
  refines_modulo E
    (State
       (Let_static
          (before
           ++ Bind_code id
                (Code params my_closure ret exn metadata code_body)
           :: after)
          body)
       vars conts statics hp rd)
    (State
       (Let_static
          (before
           ++ Bind_code id
                (Code params my_closure ret exn metadata code_body')
           :: after)
          body)
       vars conts statics hp rd).
Proof.
  intros Hinv Hinv' Hbinds Hforwards Hbackwards.
  set (c := Code params my_closure ret exn metadata code_body) in *.
  set (c' := Code params my_closure ret exn metadata code_body') in *.
  assert (Hbindings :
    ∀ (R :
         code_id -> list variable -> variable -> continuation ->
         continuation -> code_metadata -> expr -> expr -> Prop)
      (c1 c2 : code),
      codes_related_where R id c1 c2 ->
      Forall2 (binding_related_where R) (before ++ Bind_code id c1 :: after)
        (before ++ Bind_code id c2 :: after)).
  { intros R c1 c2 Hc.
    apply Forall2_app; [ apply bindings_related_where_refl | ].
    apply Forall2_cons; [ | apply bindings_related_where_refl ].
    apply Binding_code_where, Hc. }
  pose proof (eval_static_bindings_related_where code_forwards vars _ _
    (Hbindings code_forwards c c'
       (Codes_related_where _ _ _ _ _ _ _ _ _ Hbinds Hforwards))
    statics statics (statics_related_where_refl _ statics)) as Hthere.
  pose proof (eval_static_bindings_related_where code_backwards vars _ _
    (Hbindings code_backwards c' c
       (Codes_related_where code_backwards id params my_closure ret exn
          metadata code_body' code_body (eq_sym Hbinds) Hbackwards))
    statics statics (statics_related_where_refl _ statics)) as Hback.
  assert (Hstep :
    ∀ (bindings : list static_binding) (extended'' : static_env),
      eval_static_bindings vars bindings statics = Some extended'' ->
      step (State (Let_static bindings body) vars conts statics hp rd)
      = Step (State body vars conts extended'' hp rd)).
  { intros bindings extended'' Hbound.
    rewrite step_let_static, Hbound. reflexivity. }
  destruct
    (eval_static_bindings vars (before ++ Bind_code id c :: after) statics)
    as [extended | ] eqn:Hextended;
    [ | apply refines_modulo_undefined; rewrite step_let_static, Hextended;
        reflexivity ].
  destruct
    (eval_static_bindings vars (before ++ Bind_code id c' :: after) statics)
    as [extended' | ] eqn:Hextended';
    [ | contradiction ].
  apply (refines_modulo_step E _ _ _ _ (Hstep _ _ Hextended)
    (Hstep _ _ Hextended')).
  apply related_states_refines_modulo_from;
    [ exact (inv_step _ _ Hinv (Hstep _ _ Hextended))
    | exact (inv_step _ _ Hinv' (Hstep _ _ Hextended'))
    | apply cont_env_related_refl | apply cont_env_related_refl
    | exact Hthere | exact Hback ].
Qed.

End From_modulo.

(* ======================================================================== *)
(* The relations of the Spec are ones that the lemmas ask for               *)
(* ======================================================================== *)

Section Relations_modulo.

Variable E : exit_comparison.

Variable inv : state -> Prop.

(* From the target to the source. *)
Definition handler_refined_modulo_from (params : list variable)
    (kinds : list flambda_kind) (def_vars : env) (target source : expr)
    : Prop :=
  handler_refines_modulo_from E inv params kinds def_vars source target.

Definition code_refined_modulo_from (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (target source : expr) : Prop :=
  code_refines_modulo_from E inv params my_closure ret exn metadata source
    target.

Lemma handler_forwards_modulo (params : list variable)
    (metadata : handler_metadata) (def_vars : env) (source target : expr)
    (vs : list value) (handler_vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  at_kinds (handler_refines_modulo_from E inv) params metadata def_vars
    source target ->
  map kind_of_value vs = hm_params_kinds metadata ->
  values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
  bind_params params vs def_vars = Some handler_vars ->
  refines_modulo_from E inv (State source handler_vars conts statics hp rd)
    (State target handler_vars conts statics hp rd).
Proof.
  intros Hrefines Hkinds _ Hbind.
  exact (Hrefines vs handler_vars conts statics hp rd Hkinds Hbind).
Qed.

Lemma handler_backwards_modulo (params : list variable)
    (metadata : handler_metadata) (def_vars : env) (target source : expr)
    (vs : list value) (handler_vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  at_kinds handler_refined_modulo_from params metadata def_vars target
    source ->
  map kind_of_value vs = hm_params_kinds metadata ->
  values_of_subkinds statics vs (hm_params_subkinds metadata) = true ->
  bind_params params vs def_vars = Some handler_vars ->
  refines_modulo_from E inv (State source handler_vars conts statics hp rd)
    (State target handler_vars conts statics hp rd).
Proof.
  intros Hrefines Hkinds _ Hbind.
  exact (Hrefines vs handler_vars conts statics hp rd Hkinds Hbind).
Qed.

(* The lemmas of the section above give, of the callee, that it is a
   closure of the code id that the bodies are related at. These two
   relations do not depend on the code id, and the lemmas do not use
   that. *)
Lemma code_forwards_modulo (id : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (source target : expr) (vs : list value)
    (callee : value) (callee_vars : env) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record)
    (slots : list (value_slot * value)) :
  code_refines_modulo_from E inv params my_closure ret exn metadata source
    target ->
  bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
  map kind_of_value vs = unarize (cm_params_arity metadata) ->
  kind_of_value callee = Value ->
  (cm_is_my_closure_used metadata = true ->
   closure_of statics callee = Some (id, slots)) ->
  values_of_subkinds statics vs (cm_params_subkinds metadata) = true ->
  refines_modulo_from E inv
    (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp rd)
    (State target callee_vars [(ret, return_to); (exn, exn_to)] statics hp rd).
Proof.
  intros Hrefines Hbind Hkinds Hvalue _ _.
  exact
    (Hrefines vs callee callee_vars return_to exn_to statics hp rd Hbind
       Hkinds Hvalue).
Qed.

Lemma code_backwards_modulo (id : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (target source : expr) (vs : list value)
    (callee : value) (callee_vars : env) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record)
    (slots : list (value_slot * value)) :
  code_refined_modulo_from params my_closure ret exn metadata target
    source ->
  bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
  map kind_of_value vs = unarize (cm_params_arity metadata) ->
  kind_of_value callee = Value ->
  (cm_is_my_closure_used metadata = true ->
   closure_of statics callee = Some (id, slots)) ->
  values_of_subkinds statics vs (cm_params_subkinds metadata) = true ->
  refines_modulo_from E inv
    (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp rd)
    (State target callee_vars [(ret, return_to); (exn, exn_to)] statics hp rd).
Proof.
  intros Hrefines Hbind Hkinds Hvalue _ _.
  exact
    (Hrefines vs callee callee_vars return_to exn_to statics hp rd Hbind
       Hkinds Hvalue).
Qed.

End Relations_modulo.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem let_cont_handler_refines_modulo_from
  : let_cont_handler_refines_modulo_from_statement.
Proof.
  intros E inv k params metadata handler handler' body vars conts statics hp
    rd Hrefl Htrans Hstep Hinv Hinv' Hhandler.
  exact
    (let_cont_handler_refines_modulo_related E Hrefl Htrans inv Hstep
       (at_kinds (handler_refines_modulo_from E inv))
       (at_kinds (handler_refined_modulo_from E inv))
       (fun _ : code_id => code_refines_modulo_from E inv)
       (fun _ : code_id => code_refined_modulo_from E inv)
       (handler_forwards_modulo E inv) (handler_backwards_modulo E inv)
       (code_forwards_modulo E inv) (code_backwards_modulo E inv) k params
       metadata handler handler' body vars conts statics hp rd Hinv Hinv'
       Hhandler Hhandler).
Qed.

Theorem let_cont_recursive_handler_refines_modulo_from
  : let_cont_recursive_handler_refines_modulo_from_statement.
Proof.
  intros E inv before k params metadata handler handler' after body vars
    conts statics hp rd Hrefl Htrans Hstep Hinv Hinv' Hbinds Hhandler.
  apply
    (let_cont_recursive_handlers_refine_modulo_related E Hrefl Htrans inv
       Hstep (at_kinds (handler_refines_modulo_from E inv))
       (at_kinds (handler_refined_modulo_from E inv))
       (fun _ : code_id => code_refines_modulo_from E inv)
       (fun _ : code_id => code_refined_modulo_from E inv)
       (handler_forwards_modulo E inv) (handler_backwards_modulo E inv)
       (code_forwards_modulo E inv) (code_backwards_modulo E inv));
    [ exact Hinv | exact Hinv'
    | unfold handlers_bind_statics; rewrite !existsb_app; simpl;
      rewrite Hbinds; reflexivity
    | | ];
    (apply Forall2_app; [ apply handlers_related_refl | ]);
    (apply Forall2_cons; [ | apply handlers_related_refl ]);
    (split; [ reflexivity | ]); apply Handler_related; exact Hhandler.
Qed.

Theorem let_static_code_refines_modulo_from
  : let_static_code_refines_modulo_from_statement.
Proof.
  intros E inv before id params my_closure ret exn metadata code_body
    code_body' after body vars conts statics hp rd Hrefl Htrans Hstep Hinv
    Hinv' Hbinds Hcode.
  exact
    (let_static_code_refines_modulo_related E Hrefl Htrans inv Hstep
       (at_kinds (handler_refines_modulo_from E inv))
       (at_kinds (handler_refined_modulo_from E inv))
       (fun _ : code_id => code_refines_modulo_from E inv)
       (fun _ : code_id => code_refined_modulo_from E inv)
       (handler_forwards_modulo E inv) (handler_backwards_modulo E inv)
       (code_forwards_modulo E inv) (code_backwards_modulo E inv) before id
       params my_closure ret exn metadata code_body code_body' after body
       vars conts statics hp rd Hinv Hinv' Hbinds Hcode Hcode).
Qed.

(* ======================================================================== *)
(* A context keeps the relations                                            *)
(* ======================================================================== *)
(* Whether the heap of a state binds every location of the state does
   not depend on the expression of the state. *)
Lemma locations_bound_other_expr (e e' : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  state_locations_bound (State e vars conts statics hp rd) ->
  state_locations_bound (State e' vars conts statics hp rd).
Proof. intros Hbound. exact Hbound. Qed.

Lemma locations_bound_kept : kept_by_step state_locations_bound.
Proof.
  intros s s' Hbound Hstep.
  pose proof (step_keeps_locations_bound s Hbound) as Hkeeps.
  rewrite Hstep in Hkeeps. exact (proj1 Hkeeps).
Qed.

(* A state whose heap binds its locations, and which does not exit in
   one step, refines another at [R] where each step of the first to a
   state is matched by a step of the second to a state that the first
   refines, from the state after the step. *)
Lemma refines_world_by_step (R : exit_world -> exit_world -> Prop)
    (source target : state) :
  state_locations_bound source ->
  (∀ source' : state,
    step source = Step source' ->
    state_locations_bound source' ->
    ∃ target' : state,
      step target = Step target' ∧ refines_world R source' target') ->
  (∀ (k : continuation) (vs : list value) (hp : heap) (rd : read_record),
    step source <> Exit k vs hp rd) ->
  refines_world R source target.
Proof.
  intros Hbound Hsteps Hnot_exit.
  destruct (step source) as [source' | k vs hp rd | ] eqn:Hstep.
  - destruct (Hsteps source' eq_refl
                (locations_bound_kept source source' Hbound Hstep))
      as (target' & Htarget & Hrefines).
    apply (proj2 (refines_world_source_steps R source source' target Hstep)).
    apply (proj2 (refines_world_target_steps R source' target target'
                    Htarget)).
    exact Hrefines.
  - exfalso. exact (Hnot_exit k vs hp rd eq_refl).
  - apply goes_wrong_refines_world, step_undefined_wrong, Hstep.
Qed.

(* By induction on the context. A hole in a body: one step, then the
   induction. A hole in a handler or in code: the statement of the
   handler, or of the code, replaced, where the induction gives the
   refinement in the states in which it runs. *)
Theorem plug_refines_modulo : plug_refines_modulo_statement.
Proof.
  intros E c source target Hrefl Htrans Hbinds Hrefines.
  induction c
    as [ | x kind d c IH | xs decls slots c IH | bindings c IH
       | before id params my_closure ret exn metadata c IH
           after body
       | k h c IH | k params metadata c IH body | handlers c IH
       | before k params metadata c IH after body ];
    simpl in Hbinds |- *; [ exact Hrefines | | | | | | | | ];
    intros vars conts statics hp rd Hbound.
  - (* The body of a [Let]. *)
    apply refines_world_by_step; [ exact Hbound | | ].
    + intros source' Hstep Hbound'. rewrite step_let_exec in Hstep |- *.
      destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ];
        [ | discriminate ].
      destruct (kind_eqb (kind_of_value v) kind); [ | discriminate ].
      injection Hstep as <-. eexists. split; [ reflexivity | ].
      apply IH; [ exact Hbinds | exact Hbound' ].
    + intros k vs hp' rd'. rewrite step_let_exec.
      destruct (exec_named statics hp rd vars d) as [[[v hp''] rd''] | ];
        [ destruct (kind_eqb (kind_of_value v) kind) | ]; discriminate.
  - (* The body of a [Let_set_of_closures]. *)
    pose proof
      (step_let_set_of_closures_same xs decls slots (plug c source)
         (plug c target) vars conts conts statics statics hp rd)
      as Hsame.
    apply refines_world_by_step; [ exact Hbound | | ].
    + intros source' Hstep Hbound'. rewrite Hstep in Hsame.
      destruct Hsame as (vars' & -> & Hstep').
      exists (State (plug c target) vars' conts statics hp rd).
      split; [ exact Hstep' | apply IH; [ exact Hbinds | exact Hbound' ] ].
    + intros k vs hp' rd' Hstep. rewrite Hstep in Hsame. exact Hsame.
  - (* The body of a [Let_static]. *)
    apply refines_world_by_step; [ exact Hbound | | ].
    + intros source' Hstep Hbound'. rewrite step_let_static in Hstep |- *.
      destruct (eval_static_bindings vars bindings statics);
        [ | discriminate ].
      injection Hstep as <-. eexists. split; [ reflexivity | ].
      apply IH; [ exact Hbinds | exact Hbound' ].
    + intros k vs hp' rd'. rewrite step_let_static.
      destruct (eval_static_bindings vars bindings statics); discriminate.
  - (* The body of code bound by a [Let_static]. *)
    apply (let_static_code_refines_modulo_from E state_locations_bound);
      [ exact Hrefl | exact Htrans | exact locations_bound_kept
      | exact Hbound | exact (locations_bound_other_expr _ _ _ _ _ _ _ Hbound)
      | apply plug_binds_statics, Hbinds, eq_refl | ].
    intros vs callee callee_vars return_to exn_to statics' hp' rd' _ _ _.
    split; [ split; apply locations_bound_other_expr | ].
    apply IH. intros _. apply Hbinds, eq_refl.
  - (* The body of a non-recursive [Let_cont]. *)
    apply refines_world_by_step; [ exact Hbound | | ].
    + intros source' Hstep Hbound'.
      rewrite step_let_cont_non_recursive in Hstep |- *.
      injection Hstep as <-. eexists. split; [ reflexivity | ].
      apply IH; [ exact Hbinds | exact Hbound' ].
    + intros k' vs hp' rd'. rewrite step_let_cont_non_recursive.
      discriminate.
  - (* The handler of a non-recursive [Let_cont]. *)
    apply (let_cont_handler_refines_modulo_from E state_locations_bound);
      [ exact Hrefl | exact Htrans | exact locations_bound_kept
      | exact Hbound
      | exact (locations_bound_other_expr _ _ _ _ _ _ _ Hbound) | ].
    intros vs handler_vars conts' statics' hp' rd' _ _.
    split; [ split; apply locations_bound_other_expr | ].
    apply IH, Hbinds.
  - (* The body of a recursive [Let_cont]. *)
    apply refines_world_by_step; [ exact Hbound | | ].
    + intros source' Hstep Hbound'.
      rewrite step_let_cont_recursive in Hstep |- *.
      destruct (handlers_bind_statics handlers); [ discriminate | ].
      injection Hstep as <-. eexists. split; [ reflexivity | ].
      apply IH; [ exact Hbinds | exact Hbound' ].
    + intros k vs hp' rd'. rewrite step_let_cont_recursive.
      destruct (handlers_bind_statics handlers); discriminate.
  - (* A handler of a recursive [Let_cont]. *)
    apply
      (let_cont_recursive_handler_refines_modulo_from E
         state_locations_bound);
      [ exact Hrefl | exact Htrans | exact locations_bound_kept
      | exact Hbound | exact (locations_bound_other_expr _ _ _ _ _ _ _ Hbound)
      | apply plug_binds_statics, Hbinds, eq_refl | ].
    intros vs handler_vars conts' statics' hp' rd' _ _.
    split; [ split; apply locations_bound_other_expr | ].
    apply IH. intros _. apply Hbinds, eq_refl.
Qed.

(* Each way by [plug_refines_modulo]: the second expression refines
   the first because [E] is symmetric. *)
Theorem plug_equivalent_modulo : plug_equivalent_modulo_statement.
Proof.
  intros E c e e' Hrefl Hsym Htrans Hbinds Hequiv vars conts statics hp rd
    Hbound.
  pose proof
    (proj1 (proj2 (worlds_modulo_properties E)) Hsym) as Hworlds_sym.
  apply refines_world_antisymmetric.
  - apply plug_refines_modulo; [ exact Hrefl | exact Htrans
    | exact Hbinds | | exact Hbound ].
    intros vars' conts' statics' hp' rd' Hbound'.
    exact (proj1 (equivalent_world_refines _ _ _ (Hequiv _ _ _ _ _ Hbound'))).
  - apply plug_refines_modulo;
      [ exact Hrefl | exact Htrans
      | intros Hmany; symmetry; apply Hbinds, Hmany |
      | exact (locations_bound_other_expr _ _ _ _ _ _ _ Hbound) ].
    intros vars' conts' statics' hp' rd' Hbound'.
    exact
      (proj2
         (equivalent_world_refines _ _ _
            (Hequiv _ _ _ _ _ (locations_bound_other_expr _ _ _ _ _ _ _
                                 Hbound')))
         Hworlds_sym).
Qed.

Theorem plug_refines_modulo_renaming
  : plug_refines_modulo_renaming_statement.
Proof.
  intros c source target Hbinds Hrefines.
  destruct comparisons_are_equivalences as (_ & (Hrefl & _ & Htrans) & _).
  apply expr_refines_modulo_renaming_modulo.
  apply plug_refines_modulo;
    [ exact Hrefl | exact Htrans | exact Hbinds | ].
  apply expr_refines_modulo_renaming_modulo, Hrefines.
Qed.

Theorem plug_equivalent_modulo_renaming
  : plug_equivalent_modulo_renaming_statement.
Proof.
  intros c e e' Hbinds Hequiv.
  destruct comparisons_are_equivalences
    as (_ & (Hrefl & Hsym & Htrans) & _).
  apply expr_equivalent_modulo_renaming_modulo.
  apply plug_equivalent_modulo;
    [ exact Hrefl | exact Hsym | exact Htrans | exact Hbinds | ].
  apply expr_equivalent_modulo_renaming_modulo, Hequiv.
Qed.

Theorem plug_refines_up_to_locations
  : plug_refines_up_to_locations_statement.
Proof.
  intros c source target Hbinds Hrefines.
  destruct comparisons_are_equivalences as (_ & _ & (Hrefl & _ & Htrans)).
  apply expr_refines_up_to_locations_modulo.
  apply plug_refines_modulo;
    [ exact Hrefl | exact Htrans | exact Hbinds | ].
  apply expr_refines_up_to_locations_modulo, Hrefines.
Qed.
