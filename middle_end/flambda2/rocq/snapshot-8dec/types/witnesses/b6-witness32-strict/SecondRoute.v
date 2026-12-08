(* The second route to the fault of the n-way meet, by computation.

   The types are those of carried3.ml, a test of the compiler. [middle]
   has three cases. In the cases of tag 0 and 1, [y] and [z] are blocks
   of tag 0 whose field is [a], or [b], which has the type [by_t]; in
   the case of tag 2, [y] and [z] are the immediate 3 or 4. [by_t]: a
   block of tag 0, and then [t] is 1, or of tag 1, and then [t] is 3.
   The value of [p] is a block of tag 0 whose field is a block of tag
   2. In the run [y] and [z] hold 3, [a] and [b] hold 0, [t] holds 2.

   The calls. The fork: [p] is given [left] and [right], and [t] is
   given "is 2". A use: one scope further, [p] is given [left] once
   more. The join of one use, and of that use twice. [again]: at the
   fork, [p] is given the type that it has there. A report of an
   environment: whether it is bottom, the tags of the cases of [p],
   and whether each name with a value has its type at the run.

   - [the_value_has_the_types]: the value has [left] and [right].
   - [n_way_drops_the_case]: with the model's meet and its n-way join
     inside, for three pairs of choices, the join and [again] have for
     [p] the case of tag 1 only, and no environment has its types.
   - [made_variable]: at the fork the extension of the case of tag 0
     of [p] has an equation on a variable that the fork defines, of
     type [by_t]; [y] and [z] are 3 or 4, or blocks whose field is that
     variable. [by_t_has_no_sample_value]: at the run a block of tag 0
     and one of tag 1 do not have [by_t]; and with either as the value
     of that variable the fork does not have its types.
   - [forgetful_keeps_the_case]: with the join that forgets inside the
     meet and the repaired choices, every environment has for [p] the
     cases of tag 0 and 1, and has its types. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningBoolSpec
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetChoicesSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinTypesExamplesSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetExamplesSpec
  FlambdaJoinMeetCarriedSpec.
Import ListNotations.
Local Open Scope Z_scope.

Module Second_route.

Definition p : variable := 20%positive.

Definition by_t : flambda_type :=
  Carried.blocks
    [(0,
      Carried.case (unknown Value)
        (Env_extension [(Name_var Carried.t, this_naked_immediate 1)]));
     (1,
      Carried.case (unknown Value)
        (Env_extension [(Name_var Carried.t, this_naked_immediate 3)]))].

Definition small : flambda_type := these_tagged_immediates [3; 4].

Definition middle (ty : flambda_type) : flambda_type :=
  Carried.blocks
    [(0,
      Carried.case (unknown Value)
        (Env_extension
           [(Name_var Carried.y, Carried.block_of Carried.a);
            (Name_var Carried.z, Carried.block_of Carried.a);
            (Name_var Carried.a, ty)]));
     (1,
      Carried.case (unknown Value)
        (Env_extension
           [(Name_var Carried.y, Carried.block_of Carried.b);
            (Name_var Carried.z, Carried.block_of Carried.b);
            (Name_var Carried.b, ty)]));
     (2,
      Carried.case (unknown Value)
        (Env_extension
           [(Name_var Carried.y, small); (Name_var Carried.z, small)]))].

Definition left : flambda_type :=
  Carried.blocks
    [(0,
      Carried.plain
        (Carried.blocks
           [(0, Carried.plain (unknown Value));
            (1, Carried.plain (unknown Value));
            (2, Carried.plain (unknown Value))]));
     (1, Carried.plain (unknown Value))].

Definition right : flambda_type :=
  Carried.blocks
    [(0, Carried.plain (middle by_t)); (1, Carried.plain (unknown Value))].

(* A block of tag 0 whose field is a block of tag 2. *)
Definition the_value : value :=
  Value_block 0 [Value_block 2 [Value_const (Tagged_immediate 0)]].

Definition run : env := (p, the_value) :: Carried.valuation 2.

Definition start : Typing_env.t :=
  Typing_env.add_variable_definition Carried.tenv p Value Name_mode.normal.

(* The tags of the cases that the environment has for [p]. *)
Definition tags_of (tenv : option Typing_env.t) : option (option (list Z)) :=
  option_map
    (fun tenv =>
       match Typing_env.find tenv (Name_var p) None with
       | Some
           (Type_value
              (Ok
                 (No_alias
                    (Head_of_kind_value
                       (Ok
                          (Variant _ _ _
                             (Or_unknown.Known
                                (Row_like_for_blocks cases _ _))
                             _ _))
                       _)))) => Some (map fst cases)
       | _ => None
       end)
    tenv.

(* The environment is not bottom, and each name that has a value has
   its type. *)
Definition has_types (valuation : env) (tenv : Typing_env.t) : bool :=
  negb (Typing_env.is_bottom tenv)
  && forallb
       (fun binding : name * (flambda_type * Binding_time.With_name_mode.t) =>
          match value_of_name valuation (fst binding) with
          | Some v =>
            type_satisfied_b empty_static_env valuation v (fst (snd binding))
          | None => true
          end)
       (Typing_env.names_to_types tenv).

Definition report (tenv : option Typing_env.t)
    : option bool * option (option (list Z)) * option bool :=
  (option_map Typing_env.is_bottom tenv, tags_of tenv,
   option_map (has_types run) tenv).

Section Calls.

  Variable add : add_equation_function.
  Variable join : join_of_environments unit.

  Definition then_add (tenv : option Typing_env.t) (x : variable)
      (ty : flambda_type) : option Typing_env.t :=
    let* tenv := tenv in
    add tenv (Name_var x) ty.

  Definition fork : option Typing_env.t :=
    then_add (then_add (then_add (Some start) p left) p right) Carried.t
      (this_naked_immediate 2).

  Definition use : option Typing_env.t :=
    then_add (option_map Typing_env.increment_scope fork) p left.

  Definition joined (count : nat) : option Typing_env.t :=
    let* fork := fork in
    let* use := use in
    let* '(target, analysis) :=
      join (map Pos.of_nat (seq 1 60))
        {| source := fork;
           cut_after := Typing_env.current_scope fork;
           uses := repeat (tt, use) count |}
    in
    Some target.

  Definition again : option Typing_env.t :=
    let* tenv := fork in
    let* ty := Typing_env.find tenv (Name_var p) None in
    add tenv (Name_var p) ty.

  Definition reports :=
    (report fork, report use, report (joined 1), report (joined 2),
     report again).

End Calls.

(* The model's meet with its n-way join inside, and the model's join. *)
Definition n_way (join_choices : Join_env.choices) (choices : meet_choices) :=
  reports (model_add_equation join_choices choices 5 example_fuel)
    (model_join join_choices choices 5 example_fuel).

(* The meet with the join that forgets inside, and the model's join
   with that meet. *)
Definition forgetful :=
  reports (Flambda2_types.add_equation forgetful_join repaired_choices 20)
    (model_join_with Join_env.repaired_choices 5 example_fuel
       (Meet.meet_expanded_head forgetful_join repaired_choices 20)).

(* The variables that the second equation on [p] makes. *)
Definition made_is_int : variable := 21%positive.
Definition made_block : variable := 22%positive.

(* The equations of the extension of the first case of [p]. *)
Definition extension_of_first_case (tenv : option Typing_env.t)
    : option (list (name * flambda_type)) :=
  let* tenv := tenv in
  match Typing_env.find tenv (Name_var p) None with
  | Some
      (Type_value
         (Ok
            (No_alias
               (Head_of_kind_value
                  (Ok
                     (Variant _ _ _
                        (Or_unknown.Known
                           (Row_like_for_blocks
                              ((_, Or_unknown.Known
                                     (Row_like_case _ _
                                        (Env_extension equations))) :: _)
                              _ _))
                        _ _))
                  _)))) => Some equations
  | _ => None
  end.

(* The variables that the levels of an environment define. *)
Definition defined (tenv : option Typing_env.t) : option (list variable) :=
  option_map
    (fun tenv =>
       flat_map
         (fun one_level =>
            Typing_env_level.defined_variables
              (Typing_env.One_level.level one_level))
         (Typing_env.current_level tenv :: Typing_env.prev_levels tenv))
    tenv.

(* [y], or [z]: the immediate 3 or 4, with [made_is_int] for [Is_int],
   or a block of tag 0 whose field is [made_block]. *)
Definition small_or_block : flambda_type :=
  non_null_value
    (Variant (Some made_is_int)
       (Or_unknown.Known (these_naked_immediates [3; 4])) None
       (Or_unknown.Known
          (Row_like_for_blocks
             [(0, Carried.plain (alias_type_of Value (Var made_block)))]
             Or_bottom.Bottom Alloc_mode.Heap))
       No_extensions false).

Definition n_way_fork : option Typing_env.t :=
  fork
    (model_add_equation Join_env.compiler_choices only_get_tag_of_blocks 5
       example_fuel).

Definition dropped :=
  ((Some false, Some (Some [0; 1]), Some false),
   (Some false, Some (Some [0; 1]), Some false),
   (Some false, Some (Some [1]), Some false),
   (Some false, Some (Some [1]), Some false),
   (Some false, Some (Some [1]), Some false)).

Definition kept :=
  ((Some false, Some (Some [0; 1]), Some true),
   (Some false, Some (Some [0; 1]), Some true),
   (Some false, Some (Some [0; 1]), Some true),
   (Some false, Some (Some [0; 1]), Some true),
   (Some false, Some (Some [0; 1]), Some true)).

Definition block (tag : Z) : value :=
  Value_block tag [Value_const (Tagged_immediate 0)].

Definition run_made (v : value) : env :=
  (made_block, v) :: (made_is_int, Value_const (Naked_immediate 1)) :: run.

Lemma the_value_has_the_types :
  type_satisfied_b empty_static_env run the_value left = true
  /\ type_satisfied_b empty_static_env run the_value right = true
  /\ type_satisfied_b empty_static_env run (Value_const (Naked_immediate 2))
       (this_naked_immediate 2)
     = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma n_way_drops_the_case :
  n_way Join_env.compiler_choices only_get_tag_of_blocks = dropped
  /\ n_way Join_env.compiler_choices compiler_choices = dropped
  /\ n_way Join_env.repaired_choices repaired_choices = dropped.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma made_variable :
  option_map (map fst) (extension_of_first_case n_way_fork)
  = Some
      [Name_var made_is_int; Name_var Carried.y; Name_var Carried.z;
       Name_var made_block]
  /\ option_map (Keyed.lookup name_eqb (Name_var made_block))
       (extension_of_first_case n_way_fork)
     = Some (Some by_t)
  /\ option_map (Keyed.lookup name_eqb (Name_var Carried.y))
       (extension_of_first_case n_way_fork)
     = Some (Some small_or_block)
  /\ option_map (Keyed.lookup name_eqb (Name_var Carried.z))
       (extension_of_first_case n_way_fork)
     = Some (Some small_or_block)
  /\ defined n_way_fork
     = Some
         [made_block; made_is_int; p; Carried.z; Carried.t; Carried.b;
          Carried.a; Carried.y].
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma by_t_has_no_sample_value :
  type_satisfied_b empty_static_env run (block 0) by_t = false
  /\ type_satisfied_b empty_static_env run (block 1) by_t = false
  /\ option_map (has_types (run_made (block 0))) n_way_fork = Some false
  /\ option_map (has_types (run_made (block 1))) n_way_fork = Some false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma forgetful_keeps_the_case : forgetful = kept.
Proof. vm_compute. reflexivity. Qed.

End Second_route.
