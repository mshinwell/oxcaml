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

(* This file declares [environments], the group of contracts about three
   declared functions of the compiler's library of types: [T.meet],
   [T.Typing_env.add_equation] and [T.unknown_with_subkind]. Simplify calls
   them where it records a use of a continuation, prunes the arms of a
   [Switch] and makes the environment of a handler. Every field is an
   unproved claim, and the theorems of this folder that need one of them
   take the group. README.md explains the terms reading, contract, model,
   declared function and [if_returns].

   [T.meet] is the binary meet by default and the n-way meet under a flag
   (types/meet.ml 17 to 21); the model has a text of the n-way meet only.
   Two facts about the compiler's meet shape the claims. Where the tag of a
   name is met with numbers, the meet may lose a value (see [meet_valued]),
   so the claims about valuations assume that no name under a [Get_tag]
   relation holds an immediate. The environment that a meet answers need
   not be well formed (section 3), so [meet_kept] is claimed only of a meet
   with the type of one constant, such as the meet of an arm of a [Switch],
   in an environment without extensions; elsewhere a theorem takes
   [meet_keeps] or [equation_keeps] as a premise.

   A compiler file is cited from middle_end/flambda2/, and rocq/ is the
   folder of the model. The file cites lines of the compiler and
   transcribes none of them. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Flambda2_types Flambda_kind Name
  Or_bottom Target_system.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export FlambdaModelTagsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What a type of the model names                                        *)
(* ======================================================================== *)

(* The names of every relation in a type, at any depth ([names_in],
   FlambdaModelTagsSpec.v; [tag_names] there gives those of the [Get_tag]
   relations). *)
Definition relations_in (t : flambda_type) : list name :=
  names_in (map snd) t.

(* No type that [tenv] has for a name has, at any depth, an extension with
   an equation: in a case of a variant or of closures, or for when a variant
   is an immediate or a block. Such an extension appears where one case of a
   variant of several cases tells something of another name: after a meet or
   a join of such variants, and after the unboxing of a variant. *)
Definition no_extensions (tenv : Typing_env.t) : Prop :=
  forall (n : name) (ty : flambda_type)
    (mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    equation_names_with_kinds ty = [].

(* The type is an alias of a constant. A meet with it has no two cases to
   join. *)
Definition one_constant (t : flambda_type) : Prop :=
  exists c : const, get_alias_opt t = Some (Const c).

(* No variable, relation or equation of an extension occurs in the type,
   and each alias in it is of a constant of the kind at which it stands. The
   unknown type of a subkind and the type of one number name nothing. *)
Definition names_nothing (t : flambda_type) : Prop :=
  free_variables t = []
  /\ relations_in t = []
  /\ tag_names t = []
  /\ equation_names_with_kinds t = []
  /\ forall (s : simple) (k : flambda_kind),
       In (s, k) (aliases_with_kinds t) ->
       exists c : const, s = Const c /\ kind (type_for_const c) = k.

(* ======================================================================== *)
(* 2. A meet that the claims speak of                                       *)
(* ======================================================================== *)

(* The premises of every claim about [T.meet]: the environment and the two
   types have the readings [tenv], [t1] and [t2], which satisfy
   [meet_inputs_well_formed] (rocq/types/meet/FlambdaMeetSpec.v):
   [typing_env_fits] holds of [tenv], the types fit it and have one kind. *)
Definition meet_asked (R : readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) : Prop :=
  env_reads R te tenv
  /\ type_reads R ty1 t1
  /\ type_reads R ty2 t2
  /\ meet_inputs_well_formed tenv t1 t2.

(* On such inputs, what [T.meet] answers satisfies [holds] if it returns. *)
Definition meet_answers (R : readings)
    (holds :
       Typing_env.t -> flambda_type -> flambda_type ->
       Simplify.decl.Or_bottom.t (T.t * T.Typing_env.t) -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
    (t1 t2 : flambda_type),
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    if_returns (T.meet te ty1 ty2) (holds tenv t1 t2).

(* Where [T.meet] answers a type and an environment, every reading of the
   two satisfies [holds]. *)
Definition ok_answers (R : readings)
    (holds :
       Typing_env.t -> flambda_type -> flambda_type -> Typing_env.t ->
       flambda_type -> Prop)
    : Prop :=
  meet_answers R
    (fun tenv t1 t2 answer =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
         (t : flambda_type),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads R te' tenv' ->
         type_reads R ty t ->
         holds tenv t1 t2 tenv' t).

(* The valuations of which the claims about a meet speak: the static
   environment is valid, the valuation strictly satisfies [tenv], and no
   name under a [Get_tag] relation of [tenv], [t1] or [t2] holds an
   immediate in it. The last condition is there because, where the tag of a
   name is met with numbers, the compiler gives the name a type of blocks
   (types/meet_and_join.ml 1381 to 1394; types/meet_and_n_way_join.ml 1553),
   and the model proves that this loses a valuation in which the name holds
   an immediate ([compiler_meet_not_sound_outright_statement],
   rocq/types/meet/FlambdaMeetChoicesSpec.v). A [Get_tag] that has run
   rules out an immediate for its operand alone; the condition fails where
   unboxing has recorded the tag of a parameter that holds an immediate. *)
Definition meet_valued (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) : Prop :=
  statics_valid statics
  /\ typing_env_satisfied_strictly statics valuation tenv
  (* CR-someday mshinwell: [types_meet_bottom_sound_statement]
     (SimplifyTypesMeetSoundSpec.v) leaves out valuations in which a name
     under a [Get_tag] relation of the environment or of either type holds
     an immediate. *)
  /\ tags_of_blocks valuation tenv
  /\ type_tags_of_blocks valuation t1
  /\ type_tags_of_blocks valuation t2.

(* The premises of every claim about [T.Typing_env.add_equation]: the
   environment, the name and the type have the readings [tenv], [n] and [t];
   [typing_env_fits] holds of [tenv], and [t] fits it. *)
Definition equation_asked (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
    (tenv : Typing_env.t) (n : name) (t : flambda_type) : Prop :=
  env_reads R te tenv
  /\ name_of nm = Some n
  /\ type_reads R ty t
  /\ typing_env_fits tenv
  /\ type_fits tenv t.

(* On such inputs, every reading of the environment that
   [T.Typing_env.add_equation] returns satisfies [holds]. *)
Definition equation_answers (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (holds : Typing_env.t -> name -> flambda_type -> Typing_env.t -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
    (tenv : Typing_env.t) (n : name) (t : flambda_type),
    equation_asked R name_of te nm ty tenv n t ->
    if_returns (T.Typing_env.add_equation te nm ty)
      (fun te' =>
         forall tenv' : Typing_env.t,
           env_reads R te' tenv' -> holds tenv n t tenv').

(* At the width of 64 bits, for a kind with a subkind to which [subkind_of]
   gives the model's kind [k] and subkind [sk], the type that
   [T.unknown_with_subkind] returns satisfies [holds k sk]. *)
Definition subkind_type_answers
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    (holds : flambda_kind -> param_subkind -> T.t -> Prop) : Prop :=
  forall (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
    (ks : K.With_subkind.t) (k : flambda_kind) (sk : param_subkind),
    subkind_of ks = Some (k, sk) ->
    if_returns
      (T.unknown_with_subkind alloc_mode
         Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (holds k sk).

(* ======================================================================== *)
(* 3. What is kept, as a premise about a run                                *)
(* ======================================================================== *)

(* Two premises, not contracts, that a theorem may take of one call of a
   meet or of an equation: what the call answers keeps what it is given. A
   meet can return an environment that is not well formed or a type with a
   variable that the environment does not bind
   ([defining_again_not_keeps_statement], [not_lifting_not_keeps_statement],
   rocq/types/meet/FlambdaMeetChoicesSpec.v; rocq/DECISIONS.md, T7-13;
   rocq/status/T7.md 784 to 812). No statement of this folder gives either
   premise of the calls of a compiler run. *)

(* Of one call of [T.meet]: for every reading of the input environment, the
   first type and both parts of an [Ok] answer, the environment answered
   keeps the one given ([typing_env_kept]), and the type answered fits it
   and has the kind of the first type. *)
Definition meet_keeps (R : readings) (te : T.Typing_env.t) (ty1 ty2 : T.t)
    : Prop :=
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t)
         (t1 t : flambda_type),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         type_reads R ty1 t1 ->
         type_reads R ty t ->
         typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1).

(* Of one call of [T.Typing_env.add_equation]: for every reading of the
   input and returned environments, [typing_env_kept] relates the first to
   the second. *)
Definition equation_keeps (R : readings) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) : Prop :=
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       forall tenv tenv' : Typing_env.t,
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         typing_env_kept tenv tenv').

(* ======================================================================== *)
(* 4. The group                                                             *)
(* ======================================================================== *)

(* The group takes two readings besides [R]: [name_of] gives the model's
   name of a name of the compiler, and [subkind_of] the model's kind and
   parameter subkind of a kind with a subkind (the [subkind_of] of
   SimplifyExprReadingsSpec.v is one). Where [name_of] gives no name, the
   claims about an equation say nothing of it, and where [subkind_of] gives
   none, the claims about unknown types say nothing of it.
   The intended [subkind_of] gives none for arrays, blocks of floats and
   variants with a constructor whose fields are not all values. By contrast,
   [convert_subkind] gives arrays and blocks of floats as [Subkind_anything],
   and keeps the tag of such a constructor without what its fields are
   (tests/tools/flsemantics.ml 1790 to 1851; [subkind] of
   rocq/terms/FlambdaKind.v). *)
Record environments (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop := {
  (* Where [T.meet] answers a type and an environment, both have a
     reading. *)
  meet_answer_reads :
    meet_answers R
      (fun _ _ _ answer =>
         forall (ty : T.t) (te' : T.Typing_env.t),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           (exists t : flambda_type, type_reads R ty t)
           /\ exists tenv' : Typing_env.t, env_reads R te' tenv');
  (* [T.meet] loses no value: where it answers a type and an environment, a
     valuation that satisfies [meet_valued] and a value of both types under
     it give a valuation that agrees with the first on the variables that
     [tenv] knows ([extended_from]), strictly satisfies the environment
     answered, gives the value the type answered, and gives no name under a
     [Get_tag] relation of the answer an immediate value. The model's
     [model_meet_expanded_head], with the compiler's choices, does not have
     [meet_expanded_head_sound] at inputs that satisfy
     [meet_inputs_well_formed], with valuations that satisfy [meet_valued]
     ([model_meet_not_sound_in_range_statement],
     rocq/types/join/FlambdaJoinMeetCarriedSpec.v;
     [carried_inputs_statement]; [carried_valued_statement],
     FlambdaModelMeetCarriedValuedSpec.v). *)
  meet_ok :
    ok_answers R
      (fun tenv t1 t2 tenv' t =>
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           type_satisfied statics valuation v t1 ->
           type_satisfied statics valuation v t2 ->
           exists valuation' : env,
             extended_from tenv valuation valuation'
             /\ typing_env_satisfied_strictly statics valuation' tenv'
             /\ type_satisfied statics valuation' v t
             /\ tags_of_blocks valuation' tenv'
             /\ type_tags_of_blocks valuation' t);
  (* Where [T.meet] answers [Bottom], no value has both types under a
     valuation that satisfies [meet_valued]. In a bottom environment of the
     compiler every meet is [Bottom] (types/meet_and_join.ml 2509 to 2511).
     The intended reading gives a bottom environment of the compiler only
     bottom readings; nothing proves that it does. Where a bottom environment
     has a reading that is not bottom, the field can be false. *)
  meet_bottom :
    meet_answers R
      (fun tenv t1 t2 answer =>
         answer = Simplify.decl.Or_bottom.Bottom ->
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2));
  (* [T.meet] changes nothing of what may occur in terms: a simple is a
     member of the environment answered at the normal name mode exactly if
     it is one of the environment given (for a variable this is
     [in_scope_in_terms]). In the compiler a meet, and the join inside it,
     define variables at the name mode of the variables that exist only in
     types
     (types/meet_and_n_way_join.ml 258 to 261 and 456 to 458;
     types/env/meet_env.ml 321 and 332; types/env/join_env.ml 1589 and
     1653). *)
  (* CR mshinwell: this field is false of the compiler for a reading that covers
     the witness of a meet that the CR at [equation_terms] describes. *)
  meet_terms :
    ok_answers R
      (fun tenv _ _ tenv' _ =>
         forall s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv' s
           = Typing_env.mem_simple (Some Name_mode.normal) tenv s);
  (* [T.meet] forgets no name: every name that the environment given knows
     at some name mode, the environment answered knows at some name mode.
     It may say less of a name: a meet forgets the variable of a type that
     says whether a value is null and a relation of a naked immediate, and
     the meet of a variant with a mutable block keeps the variant's
     immediates (rocq/DECISIONS.md, T7-4,
     T7-5, T7-6); so no field says that what satisfies the environment
     answered satisfies the one given. Compare types/env/typing_env.ml 525
     to 550 and 696 to 699, and types/env/cached_level.ml 52 to 70. *)
  meet_names :
    ok_answers R
      (fun tenv _ _ tenv' _ =>
         forall n : name,
           Typing_env.mem None tenv n = true ->
           Typing_env.mem None tenv' n = true);
  (* Where the first type is an alias of a simple that may occur in terms,
     the type that [T.meet] answers has that alias type as a reading.
     Compare types/env/meet_env.ml 442 to 509, where the answer is the left
     input, types/meet_and_join.ml 64 to 69 and 2509 to 2521, and
     types/meet_and_n_way_join.ml 3148 to 3160. *)
  meet_alias_left :
    meet_answers R
      (fun tenv t1 _ answer =>
         forall (s : simple) (ty : T.t) (te' : T.Typing_env.t),
           get_alias_opt t1 = Some s ->
           Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           type_reads R ty t1);
  (* The same where the first type is not an alias and the second is: the
     answer has the second type as a reading. Compare the same lines. *)
  meet_alias_right :
    meet_answers R
      (fun tenv t1 t2 answer =>
         forall (s : simple) (ty : T.t) (te' : T.Typing_env.t),
           get_alias_opt t1 = None ->
           get_alias_opt t2 = Some s ->
           Typing_env.mem_simple (Some Name_mode.normal) tenv s = true ->
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           type_reads R ty t2);
  (* What a meet with the type of one constant keeps, where no type of the
     environment and neither type met has an extension with an equation: the
     environment answered keeps the one given ([typing_env_kept]), and the
     type answered fits it and has the kind of the first type. So, under
     these conditions, [typing_env_fits] holds of the environment of an arm
     of a [Switch]. *)
  meet_kept :
    ok_answers R
      (fun tenv t1 t2 tenv' t =>
         no_extensions tenv ->
         equation_names_with_kinds t1 = [] ->
         equation_names_with_kinds t2 = [] ->
         one_constant t1 \/ one_constant t2 ->
         typing_env_kept tenv tenv' /\ type_fits tenv' t /\ kind t = kind t1);
  (* The environment that [T.Typing_env.add_equation] returns has a
     reading. *)
  equation_answer_reads :
    forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t)
      (ty : T.t) (tenv : Typing_env.t) (n : name) (t : flambda_type),
      equation_asked R name_of te nm ty tenv n t ->
      if_returns (T.Typing_env.add_equation te nm ty)
        (fun te' => exists tenv' : Typing_env.t, env_reads R te' tenv');
  (* [T.Typing_env.add_equation] loses no valuation: a valuation that
     strictly satisfies the environment given, with a valid static
     environment, in which the name has a value of the type and no name under
     a [Get_tag] relation of the environment or the type holds an immediate,
     gives a valuation that agrees with it on the variables that environment
     knows, strictly satisfies the environment returned, and gives no name
     under a [Get_tag] relation of the returned environment an immediate
     value. Compare types/flambda2_types.ml 21 to 22 and
     types/env/meet_env.ml 279 to 305 and 369 to 371: the type is met with
     the type of the name, and a bottom equation makes the environment
     bottom. *)
  equation_ok :
    equation_answers R name_of
      (fun tenv n t tenv' =>
         forall (statics : static_env) (valuation : env) (v : value),
           statics_valid statics ->
           typing_env_satisfied_strictly statics valuation tenv ->
           tags_of_blocks valuation tenv ->
           type_tags_of_blocks valuation t ->
           value_of_name valuation n = Some v ->
           type_satisfied statics valuation v t ->
           exists valuation' : env,
             extended_from tenv valuation valuation'
             /\ typing_env_satisfied_strictly statics valuation' tenv'
             /\ tags_of_blocks valuation' tenv');
  (* [T.Typing_env.add_equation] changes nothing of what may occur in
     terms; compare the lines cited at [meet_terms]. *)
  (* CR mshinwell: this field and [meet_terms] are false of the compiler
     for a reading that covers the witness in README.md, section "Claims
     that do not hold of the compiler": after the current unit changes, an
     equation or a meet moves a variable of another unit to the mode of
     types, so that it is no longer a member at the normal mode. *)
  equation_terms :
    equation_answers R name_of
      (fun tenv _ _ tenv' =>
         forall s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv' s
           = Typing_env.mem_simple (Some Name_mode.normal) tenv s);
  (* [T.Typing_env.add_equation] forgets no name. The equation is added by
     a meet (types/env/meet_env.ml 279 to 305); compare otherwise the lines
     cited at [meet_names]. *)
  equation_names :
    equation_answers R name_of
      (fun tenv _ _ tenv' =>
         forall n : name,
           Typing_env.mem None tenv n = true ->
           Typing_env.mem None tenv' n = true);
  (* At the width of 64 bits, the type that [T.unknown_with_subkind]
     returns for a kind with a subkind that [subkind_of] gives has a
     reading. *)
  (* CR mshinwell: [subkind_type_reads] fails where [convert_subkind] gives
     [Subkind_anything] to an array, whose unknown type has no reading. For a
     block of floats, [subkind_type_ok] fails where that subkind allows an
     immediate that the type excludes. *)
  subkind_type_reads :
    subkind_type_answers subkind_of
      (fun _ _ ty => exists t : flambda_type, type_reads R ty t);
  (* Every reading of the unknown type of a subkind has the kind, is not an
     alias, names nothing, is well formed, and is satisfied by every value of
     the kind that is of the subkind ([value_at],
     rocq/semantics/FlambdaSubkindSpec.v). Compare
     types/grammar/more_type_creators.ml 490 to 632: the type is made of
     unknown types, of the constants of a variant and of the unknown types of
     the fields of its blocks, with no name. *)
  subkind_type_ok :
    subkind_type_answers subkind_of
      (fun k sk ty =>
         forall t : flambda_type,
           type_reads R ty t ->
           kind t = k
           /\ get_alias_opt t = None
           /\ names_nothing t
           /\ type_well_formed t = true
           /\ forall (statics : static_env) (valuation : env) (v : value),
                kind_of_value v = k ->
                value_at statics sk v = true ->
                type_satisfied statics valuation v t)
}.
