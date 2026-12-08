(* The model's meet brings in no variable: the typing environment and
   the functions of Meet_env.

   Nothing here is in the tree. The definitions and the statements are
   in MeetSteadyInterface1.v. The first part proves that the steps of a
   typing environment are steady. The second part walks the functions
   of Meet_env (FlambdaMeetEnv.v) for any relation [R] on typing
   environments that the steps keep, and any meet of expanded types
   whose answers are in [R]. *)

(* This copy is B6's file with the places changed that the model with a
   number of turns in the meet's environment forces (item B2S; the tree
   overnight-8dec/stream-b/b2/strict-trial/tree). There the functions
   that add a type to a canonical element are one function on a number
   of turns. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesProofs FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec MeetSteadyInterface1.
Import ListNotations.

(* ======================================================================== *)
(* Steady                                                                   *)
(* ======================================================================== *)

Theorem steady_refl : steady_refl_statement.
Proof.
  intros tenv Hdefined. split; [ exact Hdefined | ]. intros x Hx. exact Hx.
Qed.

Theorem steady_trans : steady_trans_statement.
Proof.
  intros tenv1 tenv2 tenv3 H12 H23 Hdefined.
  destruct (H12 Hdefined) as (Hdefined2 & Hnew2).
  destruct (H23 Hdefined2) as (Hdefined3 & Hnew3).
  split; [ exact Hdefined3 | ].
  intros x Hx. exact (Hnew2 x (Hnew3 x Hx)).
Qed.

(* The second environment knows the variables that the first knows, and
   a variable that a level of the second defines, a level of the first
   defines. *)
Definition same_variables (tenv tenv' : Typing_env.t) : Prop :=
  (forall x : variable,
     Typing_env.mem None tenv' (Name_var x)
     = Typing_env.mem None tenv (Name_var x))
  /\ forall (level' : Typing_env_level.t) (x : variable),
       In level' (all_levels tenv') ->
       is_bound x (Typing_env_level.defined_vars level') = true ->
       exists level : Typing_env_level.t,
         In level (all_levels tenv)
         /\ is_bound x (Typing_env_level.defined_vars level) = true.

Lemma same_variables_steady (tenv tenv' : Typing_env.t) :
  same_variables tenv tenv' -> steady tenv tenv'.
Proof.
  intros (Hmem & Hlevels) Hdefined. split.
  - intros level' x Hin Hx.
    destruct (Hlevels level' x Hin Hx) as (level & Hlevel & Hbound).
    rewrite Hmem. exact (Hdefined level x Hlevel Hbound).
  - intros x Hx. rewrite <- Hmem. exact Hx.
Qed.

(* [mem] of a variable reads the keys of the map of names to types. *)
Lemma mem_variable (tenv : Typing_env.t) (x : variable) :
  Typing_env.mem None tenv (Name_var x)
  = Keyed.is_bound name_eqb (Name_var x) (Typing_env.names_to_types tenv).
Proof.
  unfold Typing_env.mem, Keyed.is_bound.
  destruct (Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv))
    as [[ty binding_time_and_mode] | ]; reflexivity.
Qed.

Lemma replace_equation_same_variables (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  same_variables tenv (Typing_env.replace_equation tenv n ty).
Proof.
  split.
  - intros x. rewrite !mem_variable.
    unfold Typing_env.replace_equation, Typing_env.names_to_types.
    cbn [Typing_env.with_current_level Typing_env.just_after_level].
    destruct n as [var | sym].
    + unfold Cached_level.replace_variable_binding.
      destruct (Keyed.lookup name_eqb (Name_var var)
                  (Cached_level.names_to_types
                     (Typing_env.just_after_level tenv)))
        as [[ty0 binding_time_and_mode] | ] eqn:Hvar; [ | reflexivity ].
      cbn [Cached_level.names_to_types]. unfold Keyed.is_bound.
      cbn [Keyed.lookup].
      destruct (name_eqb (Name_var x) (Name_var var)) eqn:Heq;
        [ | reflexivity ].
      apply (proj1 (name_eqb_eq _ _)) in Heq. injection Heq as ->.
      rewrite Hvar. reflexivity.
    + unfold Cached_level.add_or_replace_binding.
      cbn [Cached_level.names_to_types]. unfold Keyed.is_bound.
      cbn [Keyed.lookup]. reflexivity.
  - intros level' x Hin Hx.
    unfold all_levels in Hin |- *.
    unfold Typing_env.replace_equation in Hin.
    cbn [Typing_env.with_current_level Typing_env.current_level
         Typing_env.prev_levels map] in Hin.
    destruct Hin as [<- | Hin].
    + exists (Typing_env.One_level.level (Typing_env.current_level tenv)).
      split; [ left; reflexivity | ].
      cbn [Typing_env.One_level.level] in Hx.
      unfold Typing_env_level.add_or_replace_equation in Hx.
      destruct (is_obviously_unknown ty); exact Hx.
    + exists level'. split; [ right; exact Hin | exact Hx ].
Qed.

Lemma make_bottom_same_variables (tenv : Typing_env.t) :
  same_variables tenv (Typing_env.make_bottom tenv).
Proof.
  split; [ reflexivity | ]. intros level' x Hin Hx. exists level'.
  split; [ exact Hin | exact Hx ].
Qed.

Lemma increment_scope_same_variables (tenv : Typing_env.t) :
  same_variables tenv (Typing_env.increment_scope tenv).
Proof.
  split; [ reflexivity | ]. intros level' x Hin Hx.
  unfold all_levels, Typing_env.increment_scope in Hin.
  cbn [Typing_env.current_level Typing_env.prev_levels map
       Typing_env.One_level.level] in Hin.
  destruct Hin as [<- | Hin]; [ discriminate Hx | ].
  exists level'. split; [ exact Hin | exact Hx ].
Qed.

Lemma add_alias_same_variables (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  same_variables tenv (Typing_env.add_alias_result_t result).
Proof.
  unfold Typing_env.add_alias. intros Hadd.
  destruct (Typing_env.aliases_add tenv c1 c2) as [[added | ] | ];
    [ | discriminate Hadd | discriminate Hadd ].
  injection Hadd as <-. cbn [Typing_env.add_alias_result_t].
  split; [ reflexivity | ]. intros level' x Hin Hx. exists level'.
  split; [ exact Hin | exact Hx ].
Qed.

Theorem increment_scope_steady : increment_scope_steady_statement.
Proof.
  intros tenv. split.
  - exact (same_variables_steady _ _ (increment_scope_same_variables tenv)).
  - exact (same_variables_steady _ _ (make_bottom_same_variables tenv)).
Qed.

(* ======================================================================== *)
(* A level cut out of an environment                                        *)
(* ======================================================================== *)

Lemma is_bound_app {X : Type} (x : variable) (l1 l2 : finite_map X) :
  is_bound x (l1 ++ l2) = true ->
  is_bound x l1 = true \/ is_bound x l2 = true.
Proof.
  unfold is_bound. rewrite lookup_app.
  destruct (lookup x l1); [ left; reflexivity | right; assumption ].
Qed.

Lemma cut_loop_defined (cut_after : Scope.t) (x : variable) :
  forall (levels : list Typing_env.One_level.t)
    (result level : Typing_env_level.t),
    Typing_env.cut_loop cut_after result levels = Some level ->
    is_bound x (Typing_env_level.defined_vars level) = true ->
    is_bound x (Typing_env_level.defined_vars result) = true
    \/ exists one_level : Typing_env.One_level.t,
         In one_level levels
         /\ is_bound x
              (Typing_env_level.defined_vars
                 (Typing_env.One_level.level one_level))
            = true.
Proof.
  induction levels as [ | one_level levels IH]; intros result level Hcut Hx.
  - injection Hcut as <-. left. exact Hx.
  - cbn [Typing_env.cut_loop] in Hcut.
    destruct (cut_after <? Typing_env.One_level.scope one_level)%Z.
    + destruct (Typing_env_level.concat
                  (Typing_env.One_level.level one_level) result)
        as [result' | ] eqn:Hconcat; [ | discriminate Hcut ].
      cbn in Hcut.
      destruct (IH result' level Hcut Hx) as [Hresult | (ol & Hin & Hol)].
      * unfold Typing_env_level.concat in Hconcat.
        destruct (_ && _); [ | discriminate Hconcat ].
        injection Hconcat as <-.
        cbn [Typing_env_level.defined_vars] in Hresult.
        destruct (is_bound_app x _ _ Hresult) as [Hthere | Hhere].
        -- left. exact Hthere.
        -- right. exists one_level. split; [ left; reflexivity | exact Hhere ].
      * right. exists ol. split; [ right; exact Hin | exact Hol ].
    + injection Hcut as <-. left. exact Hx.
Qed.

Theorem cut_variables_known : cut_variables_known_statement.
Proof.
  intros tenv cut_after level x Hdefined Hcut Hx.
  unfold Typing_env.cut in Hcut.
  destruct (Typing_env.current_scope tenv <=? cut_after)%Z.
  - injection Hcut as <-. discriminate Hx.
  - destruct (cut_loop_defined cut_after x _ _ _ Hcut Hx)
      as [Hcurrent | (one_level & Hin & Hbound)].
    + apply (Hdefined _ x (or_introl eq_refl) Hcurrent).
    + apply (Hdefined (Typing_env.One_level.level one_level) x);
        [ | exact Hbound ].
      right. exact (in_map Typing_env.One_level.level _ _ Hin).
Qed.

(* ======================================================================== *)
(* A definition                                                             *)
(* ======================================================================== *)

Lemma add_variable_definition_mem (tenv : Typing_env.t) (var x : variable)
    (kind : flambda_kind) (name_mode : Name_mode.t) :
  Typing_env.mem None
    (Typing_env.add_variable_definition tenv var kind name_mode) (Name_var x)
  = Pos.eqb x var || Typing_env.mem None tenv (Name_var x).
Proof.
  rewrite !mem_variable.
  unfold Typing_env.add_variable_definition, Typing_env.names_to_types.
  cbn [Typing_env.with_current_level_and_next_binding_time
       Typing_env.just_after_level].
  unfold Cached_level.add_or_replace_binding.
  cbn [Cached_level.names_to_types]. unfold Keyed.is_bound.
  cbn [Keyed.lookup]. unfold Typing_env.cached.
  change (name_eqb (Name_var x) (Name_var var)) with (Pos.eqb x var).
  destruct (Pos.eqb x var); reflexivity.
Qed.

Lemma add_variable_definition_defined_known (tenv : Typing_env.t)
    (var : variable) (kind : flambda_kind) (name_mode : Name_mode.t) :
  defined_known tenv ->
  defined_known (Typing_env.add_variable_definition tenv var kind name_mode).
Proof.
  intros Hdefined level' x Hin Hx. rewrite add_variable_definition_mem.
  unfold all_levels, Typing_env.add_variable_definition in Hin.
  cbn [Typing_env.with_current_level_and_next_binding_time
       Typing_env.current_level Typing_env.prev_levels map
       Typing_env.One_level.level] in Hin.
  destruct Hin as [<- | Hin].
  - unfold Typing_env_level.add_definition in Hx.
    cbn [Typing_env_level.defined_vars] in Hx.
    unfold is_bound in Hx. cbn [lookup] in Hx.
    destruct (Pos.eqb x var) eqn:Heq; [ reflexivity | ].
    cbn [orb].
    apply (Hdefined
             (Typing_env.One_level.level (Typing_env.current_level tenv)) x
             (or_introl eq_refl)).
    exact Hx.
  - apply orb_true_iff. right.
    apply (Hdefined level' x); [ right; exact Hin | exact Hx ].
Qed.

Theorem add_definition_steady : add_definition_steady_statement.
Proof.
  intros env env' n name_mode kind Hadd.
  unfold Meet_env.add_definition in Hadd.
  destruct (Typing_env.add_definition (Meet_env.typing_env env) n name_mode
              kind) as [tenv' | ] eqn:Hdefinition; [ | discriminate Hadd ].
  injection Hadd as <-. cbn [Meet_env.with_typing_env Meet_env.typing_env].
  unfold Typing_env.add_definition in Hdefinition.
  destruct n as [var | sym].
  - injection Hdefinition as <-. split.
    + apply add_variable_definition_defined_known.
    + intros x Hx. rewrite add_variable_definition_mem in Hx.
      apply orb_true_iff in Hx. destruct Hx as [Heq | Hx].
      * left. apply Pos.eqb_eq in Heq. rewrite Heq. reflexivity.
      * right. exact Hx.
  - destruct (Name_mode.equal name_mode Name_mode.normal);
      [ | discriminate Hdefinition ].
    injection Hdefinition as <-. split.
    + intros Hdefined level' x Hin Hx. exact (Hdefined level' x Hin Hx).
    + intros x Hx. right. exact Hx.
Qed.

(* ======================================================================== *)
(* The functions of Meet_env, for a relation that the steps keep            *)
(* ======================================================================== *)

(* Every answer [Ok] of the meet of expanded types is in the relation,
   from the typing environment given. *)
Definition meet_in (R : Typing_env.t -> Typing_env.t -> Prop)
    (m : meet_expanded_head) : Prop :=
  forall (menv menv' : Meet_env.t) (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    m menv e1 e2 = Some (Meet_result.Ok r menv') ->
    R (Meet_env.typing_env menv) (Meet_env.typing_env menv').

(* A hypothesis says that a computation answers; it is made to say what
   its first step answers. *)
Tactic Notation "step" hyp(H) ident(x) ident(Hx) :=
  match type of H with
  | match ?e with _ => _ end = _ =>
    destruct e as [x | ] eqn:Hx; [ | discriminate H ]
  end.

Section Walk.

Variable R : Typing_env.t -> Typing_env.t -> Prop.

(* What may be given to [Typing_env.add_alias] in an environment. *)
Variable P : Typing_env.t -> simple -> Prop.

Hypothesis R_refl : forall tenv : Typing_env.t, R tenv tenv.
Hypothesis R_trans :
  forall tenv1 tenv2 tenv3 : Typing_env.t,
    R tenv1 tenv2 -> R tenv2 tenv3 -> R tenv1 tenv3.
Hypothesis R_replace_equation :
  forall (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    R tenv (Typing_env.replace_equation tenv n ty).
Hypothesis R_make_bottom :
  forall tenv : Typing_env.t, R tenv (Typing_env.make_bottom tenv).
Hypothesis R_add_alias :
  forall (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
    P tenv c1 ->
    P tenv c2 ->
    R tenv (Typing_env.add_alias_result_t result).
Hypothesis P_canonical :
  forall (tenv : Typing_env.t) (s : simple),
    P tenv (Typing_env.get_canonical_simple_ignoring_name_mode tenv s).
Hypothesis P_const : forall (tenv : Typing_env.t) (c : const), P tenv (Const c).
Hypothesis P_is_canonical :
  forall (tenv : Typing_env.t) (n : name),
    Aliases.canonical (Typing_env.aliases tenv) (simple_of_name n)
    = Aliases.Is_canonical ->
    P tenv (simple_of_name n).
Hypothesis P_in_types :
  forall (tenv : Typing_env.t) (ty : flambda_type) (s : simple),
    Typing_env.get_alias_then_canonical_simple_exn tenv
      (Some Name_mode.in_types) None ty
    = Some (Some s) ->
    P tenv s.

Variable mh : meet_expanded_head.
Hypothesis mh_in : meet_in R mh.

(* In the model where the meet's environment has a number of turns for
   its recursion (FlambdaMeetEnv.v, "A name that is no longer
   canonical"), [replace_concrete_equation] has no test that the name
   is canonical: the caller, [record_result], has made it. *)
Lemma replace_concrete_equation_in (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  P tenv (simple_of_name n) ->
  Meet_env.replace_concrete_equation tenv n ty = Some tenv' -> R tenv tenv'.
Proof.
  unfold Meet_env.replace_concrete_equation. intros Hn H.
  step H singleton Hsingleton. destruct singleton as [const | ].
  - step H result Hadd.
    destruct result as [ | result | ]; [ discriminate H | | discriminate H ].
    destruct (_ && _); [ | discriminate H ].
    injection H as <-.
    apply (R_trans _ (Typing_env.add_alias_result_t result)).
    + apply (R_add_alias tenv (simple_of_name n) (Const const) result Hadd).
      * exact Hn.
      * apply P_const.
    + apply R_replace_equation.
  - destruct (get_alias_opt ty); [ discriminate H | ].
    injection H as <-. apply R_replace_equation.
Qed.

(* What the recursive call answers is in the relation. *)
Definition again_in (again : Meet_env.add_to_canonical) : Prop :=
  forall (e e' : Meet_env.t) (s : simple) (ty : Expanded_type.t),
    again e s ty = Some (Or_bottom.Ok e') ->
    R (Meet_env.typing_env e) (Meet_env.typing_env e').

Lemma record_result_in (again : Meet_env.add_to_canonical)
    (env env' : Meet_env.t) (n : name) (ty : Expanded_type.t) :
  again_in again ->
  Meet_env.record_result again env n ty = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.record_result. intros Hagain H. cbv zeta in H.
  destruct (simple_equal
              (Typing_env.get_canonical_simple_ignoring_name_mode
                 (Meet_env.typing_env env) (simple_of_name n))
              (simple_of_name n)) eqn:Hsame.
  - step H tenv1 Hreplace. injection H as <-.
    cbn [Meet_env.with_typing_env Meet_env.typing_env].
    apply (replace_concrete_equation_in _ _ _ _) in Hreplace;
      [ exact Hreplace | ].
    apply (proj1 (simple_equal_decides_equality _ _)) in Hsame.
    rewrite <- Hsame. apply P_canonical.
  - exact (Hagain _ _ _ _ H).
Qed.

Lemma add_concrete_equation_on_canonical_name_with_in
    (again : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env env' : Meet_env.t) (n : name) (ty : Expanded_type.t) :
  again_in again ->
  Meet_env.add_concrete_equation_on_canonical_name_with again raise_on_bottom
    env n ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_concrete_equation_on_canonical_name_with.
  intros Hagain H.
  step H existing_ty_of_name Hfind. step H existing_ty Hexisting.
  step H result Hmeet.
  destruct result as [r | r env1].
  - destruct raise_on_bottom; [ discriminate H | ].
    injection H as <-.
    cbn [Meet_env.map_typing_env Meet_env.with_typing_env Meet_env.typing_env].
    apply R_replace_equation.
  - pose proof (mh_in env env1 ty existing_ty r Hmeet) as Hfirst.
    destruct r as [ | | | ty'].
    + exact (R_trans _ _ _ Hfirst (record_result_in _ _ _ _ _ Hagain H)).
    + injection H as <-. exact Hfirst.
    + injection H as <-. exact Hfirst.
    + exact (R_trans _ _ _ Hfirst (record_result_in _ _ _ _ _ Hagain H)).
Qed.

Lemma adding_equation_for_name_in (env env' : Meet_env.t) (n : name)
    (f : Meet_env.t -> option (Or_bottom.t Meet_env.t)) :
  (forall e e' : Meet_env.t,
     f e = Some (Or_bottom.Ok e') ->
     R (Meet_env.typing_env e) (Meet_env.typing_env e')) ->
  Meet_env.adding_equation_for_name env n f = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.adding_equation_for_name. intros Hf H.
  step H result Hresult. destruct result as [env1 | ]; [ | discriminate H ].
  injection H as <-. cbn [Meet_env.typing_env].
  exact (Hf _ _ Hresult).
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_name_with_in
    (again : Meet_env.add_to_canonical) (raise_on_bottom : bool)
    (env env' : Meet_env.t) (n : name) (ty : Expanded_type.t) :
  again_in again ->
  Meet_env.add_or_delay_concrete_equation_on_canonical_name_with again
    raise_on_bottom env n ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with.
  intros Hagain H.
  destruct (Keyed.among name_eqb n (Meet_env.adding_equations_for_names env)).
  - injection H as <-. apply R_refl.
  - apply (adding_equation_for_name_in env env' n _) in H; [ exact H | ].
    intros e e' He.
    exact (add_concrete_equation_on_canonical_name_with_in _ _ _ _ _ _ Hagain
             He).
Qed.

Lemma add_concrete_equation_on_const_in (raise_on_bottom : bool)
    (env env' : Meet_env.t) (c : const) (ty : Expanded_type.t) :
  Meet_env.add_concrete_equation_on_const raise_on_bottom env c ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_concrete_equation_on_const. intros H.
  step H result Hmeet. destruct result as [r | r env1].
  - destruct raise_on_bottom; [ discriminate H | ].
    injection H as <-. apply R_refl.
  - injection H as <-. exact (mh_in _ _ _ _ _ Hmeet).
Qed.

(* The recursion, at every number of turns. *)
Lemma add_or_delay_concrete_equation_on_canonical_fuel_in (fuel : nat)
    (raise_on_bottom : bool) :
  again_in
    (fun (e : Meet_env.t) (s : simple) (ty : Expanded_type.t) =>
       Meet_env.add_or_delay_concrete_equation_on_canonical_fuel fuel
         raise_on_bottom e s ty mh).
Proof.
  induction fuel as [ | fuel IH]; intros e e' s ty H; [ discriminate H | ].
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel] in H.
  cbv zeta in H.
  destruct s as [x | sym | c].
  - exact (add_or_delay_concrete_equation_on_canonical_name_with_in _ _ _ _ _
             _ IH H).
  - exact (add_or_delay_concrete_equation_on_canonical_name_with_in _ _ _ _ _
             _ IH H).
  - exact (add_concrete_equation_on_const_in _ _ _ _ _ H).
Qed.

Lemma add_concrete_equation_on_canonical_name_in (raise_on_bottom : bool)
    (env env' : Meet_env.t) (n : name) (ty : Expanded_type.t) :
  Meet_env.add_concrete_equation_on_canonical_name raise_on_bottom env n ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_concrete_equation_on_canonical_name,
    Meet_env.add_to_canonical_of.
  intros H.
  exact (add_concrete_equation_on_canonical_name_with_in _ _ _ _ _ _
           (add_or_delay_concrete_equation_on_canonical_fuel_in _ _) H).
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_name_in
    (raise_on_bottom : bool) (env env' : Meet_env.t) (n : name)
    (ty : Expanded_type.t) :
  Meet_env.add_or_delay_concrete_equation_on_canonical_name raise_on_bottom
    env n ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name,
    Meet_env.add_to_canonical_of.
  intros H.
  exact (add_or_delay_concrete_equation_on_canonical_name_with_in _ _ _ _ _ _
           (add_or_delay_concrete_equation_on_canonical_fuel_in _ _) H).
Qed.

Lemma add_or_delay_concrete_equation_on_canonical_in (raise_on_bottom : bool)
    (env env' : Meet_env.t) (s : simple) (ty : Expanded_type.t) :
  Meet_env.add_or_delay_concrete_equation_on_canonical raise_on_bottom env s
    ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical. intros H.
  exact (add_or_delay_concrete_equation_on_canonical_fuel_in _ _ _ _ _ _ H).
Qed.

Lemma add_concrete_equation_on_simple_in (raise_on_bottom : bool)
    (env env' : Meet_env.t) (s : simple) (ty : Expanded_type.t) :
  Meet_env.add_concrete_equation_on_simple raise_on_bottom env s ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_concrete_equation_on_simple. intros H.
  exact (add_or_delay_concrete_equation_on_canonical_in _ _ _ _ _ H).
Qed.

Lemma record_demotion_in (raise_on_bottom : bool) (env env' : Meet_env.t)
    (kind : flambda_kind) (demoted : name) (canonical : simple) :
  Meet_env.record_demotion raise_on_bottom env kind demoted canonical mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.record_demotion. intros H.
  step H ty_of_demoted Hfind. step H expanded Hexpand.
  apply add_or_delay_concrete_equation_on_canonical_in in H.
  cbn [Meet_env.map_typing_env Meet_env.with_typing_env Meet_env.typing_env]
    in H.
  exact (R_trans _ _ _ (R_replace_equation _ _ _) H).
Qed.

Lemma add_alias_between_canonicals_in (raise_on_bottom : bool)
    (env env' : Meet_env.t) (kind : flambda_kind) (c1 c2 : simple) :
  P (Meet_env.typing_env env) c1 ->
  P (Meet_env.typing_env env) c2 ->
  Meet_env.add_alias_between_canonicals raise_on_bottom env kind c1 c2 mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_alias_between_canonicals. intros Hc1 Hc2 H.
  destruct (simple_equal c1 c2).
  - injection H as <-. apply R_refl.
  - step H result Hadd. destruct result as [ | result | ].
    + injection H as <-. apply R_refl.
    + apply record_demotion_in in H.
      cbn [Meet_env.with_typing_env Meet_env.typing_env] in H.
      exact (R_trans _ _ _ (R_add_alias _ _ _ _ Hadd Hc1 Hc2) H).
    + destruct raise_on_bottom; [ discriminate H | ].
      injection H as <-. apply R_refl.
Qed.

Lemma add_equation_on_simple0_in (raise_on_bottom : bool)
    (env env' : Meet_env.t) (s : simple) (ty : flambda_type) :
  Meet_env.add_equation_on_simple0 raise_on_bottom env s ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_equation_on_simple0. intros H.
  destruct (get_alias_opt ty) as [alias | ].
  - apply add_alias_between_canonicals_in in H;
      [ exact H | apply P_canonical | apply P_canonical ].
  - step H expanded Hexpanded.
    exact (add_concrete_equation_on_simple_in _ _ _ _ _ H).
Qed.

Lemma add_equation0_in (raise_on_bottom : bool) (env env' : Meet_env.t)
    (n : name) (ty : flambda_type) :
  Meet_env.add_equation0 raise_on_bottom env n ty mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof. exact (add_equation_on_simple0_in _ _ _ _ _). Qed.

Lemma add_equations0_in (raise_on_bottom : bool)
    (equations : list (name * flambda_type)) :
  forall env env' : Meet_env.t,
    Meet_env.add_equations0 raise_on_bottom env equations mh
    = Some (Or_bottom.Ok env') ->
    R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  induction equations as [ | [n ty] equations IH]; intros env env' H.
  - injection H as <-. apply R_refl.
  - cbn [Meet_env.add_equations0] in H. step H result Hfirst.
    destruct result as [env1 | ]; [ | discriminate H ].
    exact (R_trans _ _ _ (add_equation0_in _ _ _ _ _ Hfirst) (IH _ _ H)).
Qed.

Lemma add_env_extension0_in (raise_on_bottom : bool) (env env' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension0 raise_on_bottom env extension mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  destruct extension as [equations]. exact (add_equations0_in _ _ _ _).
Qed.

Lemma add_equation_strict_in (env env' : Meet_env.t) (n : name)
    (ty : flambda_type) :
  Meet_env.add_equation_strict env n ty mh = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_equation_strict.
  destruct (Typing_env.is_bottom (Meet_env.typing_env env)); [ discriminate | ].
  exact (add_equation0_in _ _ _ _ _).
Qed.

Lemma add_env_extension_strict_in (env env' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension_strict env extension mh
  = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_env_extension_strict.
  destruct (Typing_env.is_bottom (Meet_env.typing_env env)); [ discriminate | ].
  exact (add_env_extension0_in _ _ _ _).
Qed.

Lemma bottom_on_exception_in (env env' : Meet_env.t)
    (result : option (Or_bottom.t Meet_env.t)) :
  (forall e : Meet_env.t,
     result = Some (Or_bottom.Ok e) ->
     R (Meet_env.typing_env env) (Meet_env.typing_env e)) ->
  Meet_env.bottom_on_exception env result = Some env' ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.bottom_on_exception. intros Hresult H.
  destruct result as [[e | ] | ]; [ | | discriminate H ].
  - injection H as <-. exact (Hresult e eq_refl).
  - injection H as <-.
    cbn [Meet_env.make_bottom Meet_env.map_typing_env
         Meet_env.with_typing_env Meet_env.typing_env].
    apply R_make_bottom.
Qed.

Lemma add_equation_in (env env' : Meet_env.t) (n : name) (ty : flambda_type) :
  Meet_env.add_equation env n ty mh = Some env' ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  apply bottom_on_exception_in. intros e. exact (add_equation0_in _ _ _ _ _).
Qed.

Lemma add_equation_on_simple_in (env env' : Meet_env.t) (s : simple)
    (ty : flambda_type) :
  Meet_env.add_equation_on_simple env s ty mh = Some env' ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  apply bottom_on_exception_in. intros e.
  exact (add_equation_on_simple0_in _ _ _ _ _).
Qed.

Lemma add_env_extension_in (env env' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension env extension mh = Some env' ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  apply bottom_on_exception_in. intros e.
  exact (add_env_extension0_in _ _ _ _).
Qed.

Lemma add_equations_on_params_in
    (params : list (variable * flambda_kind)) :
  forall (param_types : list flambda_type) (env env' : Meet_env.t),
    Meet_env.add_equations_on_params env params param_types mh = Some env' ->
    R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  induction params as [ | param params IH];
    intros [ | param_type param_types] env env' H;
    cbn [Meet_env.add_equations_on_params] in H; try discriminate H.
  - injection H as <-. apply R_refl.
  - step H env1 Hfirst.
    exact (R_trans _ _ _ (add_equation_in _ _ _ _ Hfirst) (IH _ _ _ H)).
Qed.

Lemma add_alias_in (env env' : Meet_env.t) (s1 s2 : simple) :
  Meet_env.add_alias env s1 s2 mh = Some (Or_bottom.Ok env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_alias, Meet_env.add_alias0. intros H.
  step H kind Hkind.
  apply add_alias_between_canonicals_in in H;
    [ exact H | apply P_canonical | apply P_canonical ].
Qed.

Lemma meet_in_meet_env (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r : meet_return_value Expanded_type.t) :
  Meet_env.meet env t1 t2 mh = Some (Meet_result.Ok r env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.meet. intros H.
  destruct (negb (kind_eqb (kind t1) (kind t2))); [ discriminate H | ].
  step H simple1 Hsimple1. step H simple2 Hsimple2.
  destruct simple1 as [simple1 | ]; destruct simple2 as [simple2 | ].
  - step H result Halias. destruct result as [env1 | ]; [ | discriminate H ].
    injection H as _ <-.
    apply add_alias_between_canonicals_in in Halias;
      [ exact Halias
      | exact (P_in_types _ _ _ Hsimple1)
      | exact (P_in_types _ _ _ Hsimple2) ].
  - step H expanded2 Hexpanded2. step H result Hadd.
    destruct result as [env1 | ]; [ | discriminate H ].
    injection H as _ <-.
    exact (add_or_delay_concrete_equation_on_canonical_in _ _ _ _ _ Hadd).
  - step H expanded1 Hexpanded1. step H result Hadd.
    destruct result as [env1 | ]; [ | discriminate H ].
    injection H as _ <-.
    exact (add_or_delay_concrete_equation_on_canonical_in _ _ _ _ _ Hadd).
  - step H expanded1 Hexpanded1. step H expanded2 Hexpanded2.
    exact (mh_in _ _ _ _ _ H).
Qed.

Lemma meet_type_in (env env' : Meet_env.t) (t1 t2 : flambda_type)
    (r : meet_return_value flambda_type) :
  Meet_env.meet_type env t1 t2 mh = Some (Meet_result.Ok r env') ->
  R (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.meet_type. intros H.
  destruct (Meet_env.meet env t1 t2 mh) as [result | ] eqn:Hmeet;
    [ | discriminate H ].
  cbn [option_map] in H. injection H as H.
  destruct result as [r0 | r0 env1]; [ destruct r0; discriminate H | ].
  assert (Henv : env1 = env').
  { destruct r0; cbn [map_result] in H; injection H as _ Henv;
      exact Henv. }
  subst env1. exact (meet_in_meet_env _ _ _ _ _ Hmeet).
Qed.

End Walk.

(* ======================================================================== *)
(* At [steady]                                                              *)
(* ======================================================================== *)

(* A premise of a lemma of the walk, at [steady] and with nothing asked
   of what is given to [Typing_env.add_alias]. *)
Ltac at_steady Hin :=
  first
    [ exact Hin
    | exact steady_refl
    | exact steady_trans
    | (intros; apply same_variables_steady;
       apply replace_equation_same_variables)
    | (intros; apply same_variables_steady; apply make_bottom_same_variables)
    | (intros; apply same_variables_steady;
       eapply add_alias_same_variables; eassumption)
    | (intros; exact I) ].

Theorem meet_env_functions_steady : meet_env_functions_steady_statement.
Proof.
  intros mh Hmh.
  assert (Hin : meet_in steady mh) by exact Hmh.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - intros env env' n ty H.
    apply (add_equation_in steady (fun _ _ => True)) with (mh := mh) in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' n ty H.
    apply (add_equation_strict_in steady (fun _ _ => True)) with (mh := mh)
      in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' s ty H.
    apply (add_equation_on_simple_in steady (fun _ _ => True))
      with (mh := mh) in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_in steady (fun _ _ => True)) with (mh := mh)
      in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_strict_in steady (fun _ _ => True))
      with (mh := mh) in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' s1 s2 H.
    apply (add_alias_in steady (fun _ _ => True)) with (mh := mh) in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' t1 t2 r H.
    apply (meet_type_in steady (fun _ _ => True)) with (mh := mh) in H;
      [ exact H | at_steady Hin .. ].
  - intros env env' params param_types H.
    apply (add_equations_on_params_in steady (fun _ _ => True))
      with (mh := mh) in H;
      [ exact H | at_steady Hin .. ].
Qed.

(* ======================================================================== *)
(* The fuel, and the functions that Simplify calls                          *)
(* ======================================================================== *)

(* The meet of expanded types at every fuel, given that one step keeps
   [meet_steady] (the second part of the interface). *)
Theorem meet_expanded_head_steady_of_step :
  meet_expanded_head_step_steady_statement ->
  meet_expanded_head_steady_statement.
Proof.
  intros Hstep join choices fuel Hjoin.
  induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - exact (Hstep join choices _ Hjoin IH).
Qed.

(* An environment that has the invariant of the model has
   [defined_known]. *)
Lemma invariant_defined_known (tenv : Typing_env.t) :
  typing_env_invariant tenv -> defined_known tenv.
Proof.
  intros (Hwf & _) level x Hin Hx.
  destruct (proj1 (typing_env_well_formed_iff tenv) Hwf)
    as (_ & (_ & Hbound & _) & _).
  unfold is_bound in Hx.
  destruct (lookup x (Typing_env_level.defined_vars level)) as [k | ] eqn:Hk;
    [ | discriminate Hx ].
  destruct (Hbound level x k Hin Hk) as (ty & binding_time_and_mode & Hty & _).
  rewrite mem_variable. unfold Keyed.is_bound. rewrite Hty. reflexivity.
Qed.

Section Calls.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis meet_is_steady :
  meet_steady (Meet.meet_expanded_head join choices fuel).

Let functions_steady :=
  meet_env_functions_steady (Meet.meet_expanded_head join choices fuel)
    meet_is_steady.

Lemma use_meet_env_steady (tenv tenv' : Typing_env.t)
    (f : Meet_env.t -> option Meet_env.t) :
  (forall env env' : Meet_env.t,
     f env = Some env' ->
     steady (Meet_env.typing_env env) (Meet_env.typing_env env')) ->
  Meet_env.use_meet_env tenv f = Some tenv' ->
  steady tenv tenv'.
Proof.
  unfold Meet_env.use_meet_env. intros Hf H.
  destruct (f (Meet_env.create tenv)) as [env' | ] eqn:Hcall;
    [ | discriminate H ].
  injection H as <-. exact (Hf _ _ Hcall).
Qed.

Theorem add_equation_steady (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  steady tenv tenv'.
Proof.
  apply use_meet_env_steady. intros env env'.
  exact (proj1 functions_steady env env' n ty).
Qed.

Theorem add_env_extension_steady (tenv tenv' : Typing_env.t)
    (extension : env_extension) :
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  steady tenv tenv'.
Proof.
  apply use_meet_env_steady. intros env env'.
  destruct functions_steady as (_ & _ & _ & Hextension & _).
  exact (Hextension env env' extension).
Qed.

Lemma add_relation_steady (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) :
  Flambda2_types.add_relation join choices fuel tenv n scrutinee name_ty
    scrutinee_head
  = Some tenv' ->
  steady tenv tenv'.
Proof.
  apply use_meet_env_steady. intros env env' H.
  destruct functions_steady as (Hequation & _ & Hsimple & _).
  destruct (Meet_env.add_equation env n name_ty
              (Meet.meet_expanded_head join choices fuel))
    as [env1 | ] eqn:Hfirst; [ | discriminate H ].
  pose proof (Hequation env env1 n name_ty Hfirst) as Hsteady.
  destruct n as [var | sym].
  - exact (steady_trans _ _ _ Hsteady (Hsimple env1 env' _ _ H)).
  - injection H as <-. exact Hsteady.
Qed.

Theorem add_is_int_relation_steady (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) :
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady tenv tenv'.
Proof. apply add_relation_steady. Qed.

Theorem add_get_tag_relation_steady (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) :
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  steady tenv tenv'.
Proof. apply add_relation_steady. Qed.

Theorem meet_steady_of_types (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) :
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  steady tenv tenv'.
Proof.
  unfold Meet.meet. intros H.
  destruct (Typing_env.is_bottom tenv); [ discriminate H | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [result | ] eqn:Hmeet; [ | discriminate H ].
  destruct result as [r | r env']; [ discriminate H | ].
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate H | ].
  cbn [Meet_env.final_typing_env_strict] in H. injection H as _ <-.
  destruct functions_steady as (_ & _ & _ & _ & _ & _ & Hmeet_type & _).
  exact (Hmeet_type (Meet_env.create tenv) env' t1 t2 r Hmeet).
Qed.

End Calls.
