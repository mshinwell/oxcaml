(* The interface of the proof that the model's meet, with a join that
   answers the environment that it is given, brings in no variable.

   Nothing here is in the tree. The file has the definitions and the
   statements; it has no proof. It is sealed: a change of it is a new
   file with the next number. The statements of the first part are
   proved in MeetEnvSteady.v (B1); the statement of the second part is
   proved by B6. The meet is that of FlambdaMeet.v and FlambdaMeetEnv.v.

   THE INVARIANT is [defined_known]: every variable that a level of the
   typing environment defines is known to the environment. A call is
   STEADY from one typing environment to another if, where the first
   has the invariant, the second has it and knows no variable that the
   first does not know. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* The definitions                                                          *)
(* ======================================================================== *)

(* The second environment knows no variable that the first does not
   know. *)
Definition no_new_variable (tenv tenv' : Typing_env.t) : Prop :=
  forall x : variable,
    Typing_env.mem None tenv' (Name_var x) = true ->
    Typing_env.mem None tenv (Name_var x) = true.

(* Every variable that a level of the environment defines is known to
   the environment. *)
Definition defined_known (tenv : Typing_env.t) : Prop :=
  forall (level : Typing_env_level.t) (x : variable),
    In level (all_levels tenv) ->
    is_bound x (Typing_env_level.defined_vars level) = true ->
    Typing_env.mem None tenv (Name_var x) = true.

Definition steady (tenv tenv' : Typing_env.t) : Prop :=
  defined_known tenv -> defined_known tenv' /\ no_new_variable tenv tenv'.

(* Every answer [Ok] of the meet of expanded types is steady from the
   environment given. *)
Definition meet_steady (mh : meet_expanded_head) : Prop :=
  forall (menv menv' : Meet_env.t) (e1 e2 : Expanded_type.t)
    (r : meet_return_value Expanded_type.t),
    mh menv e1 e2 = Some (Meet_result.Ok r menv') ->
    steady (Meet_env.typing_env menv) (Meet_env.typing_env menv').

(* The join answers an environment of the meet that has the typing
   environment of the one given. The join that forgets has this. *)
Definition join_answers_its_env (join : join_scoped_envs) : Prop :=
  forall (mh : meet_expanded_head) (cut_after : Scope.t)
    (initial_env result : Meet_env.t) (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t),
    join mh cut_after initial_env initial_tenv scoped_envs = Some result ->
    Meet_env.typing_env result = Meet_env.typing_env initial_env.

(* ======================================================================== *)
(* The first part: the typing environment and the functions of Meet_env     *)
(* ======================================================================== *)

Definition steady_refl_statement : Prop :=
  forall tenv : Typing_env.t, steady tenv tenv.

Definition steady_trans_statement : Prop :=
  forall tenv1 tenv2 tenv3 : Typing_env.t,
    steady tenv1 tenv2 -> steady tenv2 tenv3 -> steady tenv1 tenv3.

(* A new scope, and an environment made bottom. *)
Definition increment_scope_steady_statement : Prop :=
  forall tenv : Typing_env.t,
    steady tenv (Typing_env.increment_scope tenv)
    /\ steady tenv (Typing_env.make_bottom tenv).

(* A variable that the level cut out of an environment defines is known
   to the environment, if it has the invariant. *)
Definition cut_variables_known_statement : Prop :=
  forall (tenv : Typing_env.t) (cut_after : Scope.t)
    (level : Typing_env_level.t) (x : variable),
    defined_known tenv ->
    Typing_env.cut tenv cut_after = Some level ->
    is_bound x (Typing_env_level.defined_vars level) = true ->
    Typing_env.mem None tenv (Name_var x) = true.

(* A definition keeps the invariant, and only the name given becomes
   known. So the definition of a variable that the environment knows
   is steady. *)
Definition add_definition_steady_statement : Prop :=
  forall (env env' : Meet_env.t) (n : name) (name_mode : Name_mode.t)
    (kind : flambda_kind),
    Meet_env.add_definition env n name_mode kind = Some env' ->
    (defined_known (Meet_env.typing_env env) ->
     defined_known (Meet_env.typing_env env'))
    /\ forall x : variable,
         Typing_env.mem None (Meet_env.typing_env env') (Name_var x) = true ->
         n = Name_var x
         \/ Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = true.

(* The functions of Meet_env that take a meet of expanded types: under
   [meet_steady] of it, an answer that has an environment is steady
   from the environment given. *)
Definition meet_env_functions_steady_statement : Prop :=
  forall mh : meet_expanded_head,
    meet_steady mh ->
    (forall (env env' : Meet_env.t) (n : name) (ty : flambda_type),
       Meet_env.add_equation env n ty mh = Some env' ->
       steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t) (n : name) (ty : flambda_type),
          Meet_env.add_equation_strict env n ty mh
          = Some (Or_bottom.Ok env') ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t) (s : simple) (ty : flambda_type),
          Meet_env.add_equation_on_simple env s ty mh = Some env' ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t) (extension : env_extension),
          Meet_env.add_env_extension env extension mh = Some env' ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t) (extension : env_extension),
          Meet_env.add_env_extension_strict env extension mh
          = Some (Or_bottom.Ok env') ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t) (s1 s2 : simple),
          Meet_env.add_alias env s1 s2 mh = Some (Or_bottom.Ok env') ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t) (t1 t2 : flambda_type)
          (r : meet_return_value flambda_type),
          Meet_env.meet_type env t1 t2 mh = Some (Meet_result.Ok r env') ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env'))
    /\ (forall (env env' : Meet_env.t)
          (params : list (variable * flambda_kind))
          (param_types : list flambda_type),
          Meet_env.add_equations_on_params env params param_types mh
          = Some env' ->
          steady (Meet_env.typing_env env) (Meet_env.typing_env env')).

(* ======================================================================== *)
(* The second part: one step of the meet of expanded types                  *)
(* ======================================================================== *)

Definition meet_expanded_head_step_steady_statement : Prop :=
  forall (join : join_scoped_envs) (choices : meet_choices)
    (mh_rec : meet_expanded_head),
    join_answers_its_env join ->
    meet_steady mh_rec ->
    meet_steady (meet_expanded_head_step join choices mh_rec).

(* ======================================================================== *)
(* What follows from the two parts (proved in MeetEnvSteady.v)              *)
(* ======================================================================== *)

Definition meet_expanded_head_steady_statement : Prop :=
  forall (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    join_answers_its_env join ->
    meet_steady (Meet.meet_expanded_head join choices fuel).
