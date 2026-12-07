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


(* The proof of the statement of SimplifyIntArithTaggedBindsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the eleven
   groups of contracts and the premises of the statement are premises
   of the theorem, as the statement has them. This file follows no file
   of the compiler: it steps through the Rocq text of Simplify by the
   names of that text, and writes out no function of it.

   The way is that of SimplifyIntArithTaggedProofs.v, step for step, and
   its lemmas on the set of possible results, on the operation on two
   numbers and on the tables are used as they are. Two things change.
   Where the text gives the variable a type, the theorem of
   SimplifyBindingProofs.v gives the start of the run
   ([add_variable_starts]). And what is right in the model is said of
   runs, by the four facts on the arithmetic of
   FlambdaModelPrimitiveRunsProofs.v. *)

From Stdlib Require Import ZArith Bool List Lia.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Name Number_adjuncts Or_invalid Scalar Simple Simplified_named
  Simplify_primitive_result Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaPrimitive.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithTableProofs FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermSpec
  FlambdaPortIntArithInvalidTermProofs
  FlambdaPortIntArithExactlyKernelProofs
  FlambdaModelIntArithOtherPrimitiveSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelResultTypesFitProofs
  FlambdaModelArgumentFitsProofs FlambdaModelArgumentInTermsProofs
  FlambdaModelTagsSpec SimplifyTactics
  SimplifyIntArithTaggedProofs SimplifyBindingProofs
  SimplifyIntArithTaggedBindsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The types that the function may give the variable                     *)
(* ======================================================================== *)

(* Such a type is of the kind of the values, names no variable but an
   argument, and has no name under a [Get_tag] relation. *)
Lemma result_type_kind (arg1_m arg2_m : simple) (ty_m : flambda_type) :
  arith_result_type arg1_m arg2_m ty_m ->
  FlambdaTypeGrammar.kind ty_m = Value.
Proof.
  intros [(l & ->) | [-> | [-> | ->]]]; try reflexivity.
  destruct l as [ | i [ | i' l]]; reflexivity.
Qed.

Lemma result_type_no_tag (arg1_m arg2_m : simple) (ty_m : flambda_type) :
  arith_result_type arg1_m arg2_m ty_m -> tag_names ty_m = [].
Proof.
  intros [(l & ->) | [-> | [-> | ->]]]; try reflexivity.
  destruct l as [ | i [ | i' l]]; reflexivity.
Qed.

Lemma result_type_variables (tenv : Typing_env.t) (arg1_m arg2_m : simple)
    (ty_m : flambda_type) :
  Typing_env.mem_simple (Some Name_mode.normal) tenv arg1_m = true ->
  Typing_env.mem_simple (Some Name_mode.normal) tenv arg2_m = true ->
  arith_result_type arg1_m arg2_m ty_m ->
  forall y : variable,
    In y (free_variables ty_m) -> in_scope_in_terms tenv y.
Proof.
  intros H1 H2 [(l & ->) | [-> | [-> | ->]]] y Hy.
  - destruct l as [ | i [ | i' l]]; destruct Hy.
  - destruct Hy.
  - destruct arg1_m as [y1 | s1 | c1]; cbn in Hy; try contradiction.
    destruct Hy as [<- | []]. exact H1.
  - destruct arg2_m as [y2 | s2 | c2]; cbn in Hy; try contradiction.
    destruct Hy as [<- | []]. exact H2.
Qed.

Lemma result_type_fits (tenv : Typing_env.t) (arg1_m arg2_m : simple)
    (ty1_m ty2_m ty_m : flambda_type) :
  typing_env_fits tenv ->
  argument_typed tenv arg1_m ty1_m ->
  argument_typed tenv arg2_m ty2_m ->
  FlambdaTypeGrammar.kind ty1_m = Value ->
  FlambdaTypeGrammar.kind ty2_m = Value ->
  arith_result_type arg1_m arg2_m ty_m ->
  type_fits tenv ty_m.
Proof.
  intros Hfits Hty1 Hty2 Hk1 Hk2 [(l & ->) | [-> | [-> | ->]]].
  - exact (proj1 (result_types_fit tenv l)).
  - exact (proj2 (proj2 (result_types_fit tenv []))).
  - rewrite <- Hk1.
    exact (proj2 (proj2 (argument_typed_fits tenv arg1_m ty1_m Hfits Hty1))).
  - rewrite <- Hk2.
    exact (proj2 (proj2 (argument_typed_fits tenv arg2_m ty2_m Hfits Hty2))).
Qed.

(* The type and the simple that the check of the possible results
   takes. With a simple: the set is that one simple, and the reading of
   the type is the alias type of the other argument; or every element is
   a number whose reading is the integer of one number, of which the
   simple is the constant, and the reading of the type is the type of a
   list of integers that has it. Without: the reading of the type is the
   type of any tagged immediate, or the type of a list of integers that
   has the reading of every element. *)
Definition type_of (R : readings) (other_m : simple)
    (s : Possible_result.Set_.t) (p : T.t * option Simple.t) : Prop :=
  match snd p with
  | Some s0 =>
    (s = [Possible_result.Simple s0]
     /\ type_reads R (fst p) (alias_type_of Value other_m))
    \/ exists (c : Num.t) (l : list Z),
         number_simple R c s0
         /\ type_reads R (fst p) (these_tagged_immediates l)
         /\ forall pr : Possible_result.t,
              In pr s ->
              exists e : Num.t,
                pr = Possible_result.Exactly e
                /\ value_of R e = value_of R c
                /\ In (value_of R e) l
  | None =>
    type_reads R (fst p) any_tagged_immediate
    \/ exists l : list Z,
         type_reads R (fst p) (these_tagged_immediates l)
         /\ forall pr : Possible_result.t,
              In pr s ->
              exists e : Num.t,
                pr = Possible_result.Exactly e /\ In (value_of R e) l
  end.

Section Under_the_contracts.

  Context (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)).
  Context (HN : numbers R) (HS : sets R) (HL : lists) (HM : makers R)
    (HP : provers R) (HT : texts X) (HB : binding_texts X)
    (HD : definitions R name_of var_of kind_of)
    (HE : environments R name_of subkind_of) (HF : result_flags)
    (HA : alias_types R).
  Context (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
    (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable).
  Context
    (Hin :
       inputs_read R dacc term arg1 arg1_ty arg2 arg2_ty tenv
         (arith op arg1_m arg2_m) arg1_m ty1_m arg2_m ty2_m).
  Context (Hwidth : width_is_64 dacc).
  Context
    (Hfits1 : answer_fits R dacc arg1_ty)
    (Hfits2 : answer_fits R dacc arg2_ty).
  Context
    (Hx : bound_variable_reads var_of x x_m)
    (Hwf : typing_env_well_formed tenv = true)
    (Hfresh : Typing_env.mem None tenv (Name_var x_m) = false)
    (Hfitting : typing_env_fits tenv).
  Context
    (Hty1 : argument_typed tenv arg1_m ty1_m)
    (Hty2 : argument_typed tenv arg2_m ty2_m)
    (Hk1 : FlambdaTypeGrammar.kind ty1_m = Value)
    (Hk2 : FlambdaTypeGrammar.kind ty2_m = Value)
    (Hwf1 : FlambdaProversSpec.well_formed_input tenv ty1_m)
    (Hwf2 : FlambdaProversSpec.well_formed_input tenv ty2_m).
  Context
    (Hkeeps :
       forall (ty : T.t) (ty_m : flambda_type),
         type_reads R ty ty_m ->
         arith_result_type arg1_m arg2_m ty_m ->
         binding_keeps R X dacc x ty).
  Context (Hvalid : good_valid good).
  Context
    (Hgood :
       good_kept_by_binding good good' tenv x_m Value
         (arith op arg1_m arg2_m)).

  Local Abbreviation mw64 := Target_system.Machine_width.mk_Sixty_four.
  Local Abbreviation d := (arith op arg1_m arg2_m).
  Local Abbreviation op_m := (int_arith_op_of_port op).
  Local Abbreviation binds :=
    (fun r : SPR.t =>
       result_binds good good' R x_m Value tenv d r /\ does_not_reify r).
  Local Abbreviation possible1 := (possible_tagged_immediate tenv ty1_m).
  Local Abbreviation possible2 := (possible_tagged_immediate tenv ty2_m).

  (* The environment is a reading of the accumulator. *)
  Lemma accumulator : accumulator_reads R dacc tenv.
  Proof. destruct Hin as (Hacc & _). exact Hacc. Qed.

  (* Each argument may occur in terms, by the model's lemma. *)
  Lemma first_may_occur :
    Typing_env.mem_simple (Some Name_mode.normal) tenv arg1_m = true.
  Proof. exact (argument_typed_may_occur tenv arg1_m ty1_m Hwf Hty1). Qed.

  Lemma second_may_occur :
    Typing_env.mem_simple (Some Name_mode.normal) tenv arg2_m = true.
  Proof. exact (argument_typed_may_occur tenv arg2_m ty2_m Hwf Hty2). Qed.

  (* The term that Simplify is given is a primitive whose reading is the
     operation. *)
  Lemma term_is_a_primitive :
    exists (prim : P.t) (dbg' : Debuginfo.t),
      term = Simplify.decl.Flambda.Prim prim dbg'
      /\ primitive_reads R prim d.
  Proof.
    destruct Hin as (_ & _ & _ & _ & _ & Hterm).
    destruct term as [s | prim dbg' | | | ]; cbn [term_reads] in Hterm;
      try contradiction.
    - destruct Hterm as (s_m & _ & Hd). discriminate Hd.
    - exists prim, dbg'. split; [reflexivity | exact Hterm].
  Qed.

  (* -------------------------------------------------------------- *)
  (* What the runs of the operation are                             *)
  (* -------------------------------------------------------------- *)

  (* Every value of the operation is a tagged immediate. *)
  Lemma any_runs : runs_typed tenv d any_tagged_immediate.
  Proof. exact (int_arith_tagged_any_runs tenv op_m arg1_m arg2_m). Qed.

  (* No result: the operation has no value. *)
  Lemma invalid_runs :
    (forall i1 i2 r : Z,
       possible1 i1 ->
       possible2 i2 ->
       eval_int_arith tagged_width op_m i1 i2 = Some r ->
       False) ->
    never_runs tenv d.
  Proof.
    intros H.
    pose proof
      (int_arith_tagged_runs tenv op_m arg1_m arg2_m ty1_m ty2_m Hty1 Hty2
         Hwf1 Hwf2) as Hlemma.
    cbv beta zeta in Hlemma. destruct Hlemma as (_ & _ & _ & Hnone).
    apply Hnone. intros i1 i2 Hi1 Hi2.
    destruct (eval_int_arith tagged_width op_m i1 i2) as [r | ] eqn:Heval;
      [ | reflexivity].
    exfalso. exact (H i1 i2 r Hi1 Hi2 Heval).
  Qed.

  (* One result: the operation runs as its constant. *)
  Lemma constant_runs (c : Z) :
    (forall i1 i2 r : Z,
       possible1 i1 ->
       possible2 i2 ->
       eval_int_arith tagged_width op_m i1 i2 = Some r ->
       r = c) ->
    runs_as tenv d
      (FlambdaTermLanguage.Simple
         (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate c))).
  Proof.
    intros H.
    pose proof
      (int_arith_tagged_runs tenv op_m arg1_m arg2_m ty1_m ty2_m Hty1 Hty2
         Hwf1 Hwf2) as Hlemma.
    cbv beta zeta in Hlemma. destruct Hlemma as (Hconstant & _).
    apply Hconstant. intros i1 i2 Hi1 Hi2 r' Hr'.
    exact (H i1 i2 r' Hi1 Hi2 Hr').
  Qed.

  (* Every result is in a list: every value of the operation has the
     type of its integers. *)
  Lemma these_runs (l : list Z) :
    (forall i1 i2 r : Z,
       possible1 i1 ->
       possible2 i2 ->
       eval_int_arith tagged_width op_m i1 i2 = Some r ->
       In r l) ->
    runs_typed tenv d (these_tagged_immediates l).
  Proof.
    intros H.
    exact
      (int_arith_tagged_these_runs tenv op_m arg1_m arg2_m ty1_m ty2_m l
         Hty1 Hty2 Hwf1 Hwf2 H).
  Qed.

  Section One_side.

    (* [first]: the argument that is not known is the first. *)
    Context (first : bool).

    Local Abbreviation other := (if first then arg1 else arg2).
    Local Abbreviation other_m := (if first then arg1_m else arg2_m).

    Lemma other_reads : simple_reads R other other_m.
    Proof.
      destruct Hin as (_ & Ha1 & _ & Ha2 & _ & _).
      destruct first; assumption.
    Qed.

    (* Every result is the other argument: the operation runs as it. *)
    Lemma other_runs :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         r = (if first then i1 else i2)) ->
      runs_as tenv d (FlambdaTermLanguage.Simple other_m).
    Proof.
      intros H.
      pose proof
        (int_arith_tagged_runs tenv op_m arg1_m arg2_m ty1_m ty2_m Hty1
           Hty2 Hwf1 Hwf2) as Hlemma.
      cbv beta zeta in Hlemma.
      destruct Hlemma as (_ & Hsecond & Hfirst & _).
      destruct first.
      - apply Hfirst. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
      - apply Hsecond. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

    (* Then every value of the operation has the alias type of the
       other argument, at the kind of the values. *)
    Lemma other_typed :
      runs_as tenv d (FlambdaTermLanguage.Simple other_m) ->
      runs_typed tenv d (alias_type_of Value other_m).
    Proof.
      intros Hruns statics hp hp' rd rd' vars v Hsat Hrun.
      apply (proj2 (alias_satisfied statics vars v Value other_m)).
      split.
      - exact
          (proj1
             (proj1 (runs_as_simple tenv d other_m) Hruns statics hp hp' rd
                rd' vars v Hsat Hrun)).
      - exact
          (type_satisfied_kind statics vars v any_tagged_immediate
             (any_runs statics hp hp' rd rd' vars v Hsat Hrun)).
    Qed.

    (* The alias type of the other argument is a type that the function
       may give. *)
    Lemma other_is_a_result_type :
      arith_result_type arg1_m arg2_m (alias_type_of Value other_m).
    Proof.
      destruct first; [right; right; left | right; right; right];
        reflexivity.
    Qed.

    (* Every result is the negation of the other argument. *)
    Lemma negation_runs :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         eval_int_arith tagged_width FlambdaPrimitive.Sub 0
           (if first then i1 else i2)
         = Some r) ->
      runs_as tenv d (negation_of other_m).
    Proof.
      intros H.
      pose proof
        (int_arith_tagged_prim_runs tenv op_m arg1_m arg2_m ty1_m ty2_m
           Hty1 Hty2 Hwf1 Hwf2) as Hlemma.
      cbv beta zeta in Hlemma. destruct Hlemma as (Hneg2 & Hneg1 & _ & _).
      destruct first.
      - apply Hneg1. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
      - apply Hneg2. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

    (* Every result is the complement of the other argument. *)
    Lemma complement_runs :
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         r
         = eval_unary_int_arith Standard_tagged_immediate
             FlambdaPrimitive.Not (if first then i1 else i2)) ->
      runs_as tenv d (complement_of other_m).
    Proof.
      intros H.
      pose proof
        (int_arith_tagged_prim_runs tenv op_m arg1_m arg2_m ty1_m ty2_m
           Hty1 Hty2 Hwf1 Hwf2) as Hlemma.
      cbv beta zeta in Hlemma. destruct Hlemma as (_ & _ & Hnot2 & Hnot1).
      destruct first.
      - apply Hnot1. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
      - apply Hnot2. intros i1 i2 Hi1 Hi2 r' Hr'.
        exact (H i1 i2 r' Hi1 Hi2 Hr').
    Qed.

  End One_side.

  (* -------------------------------------------------------------- *)
  (* The variable of the result gets a type                         *)
  (* -------------------------------------------------------------- *)

  (* With a type whose reading is one that the function may give, and
     that every value of the operation has: the accumulator returned has
     a reading that is an environment under which a run starts once the
     operation has run. *)
  Lemma variable_starts (ty : T.t) (ty_m : flambda_type) :
    type_reads R ty ty_m ->
    arith_result_type arg1_m arg2_m ty_m ->
    runs_typed tenv d ty_m ->
    if_returns (DA.add_variable dacc x ty)
      (fun dacc' =>
         exists tenv' : Typing_env.t,
           accumulator_reads R dacc' tenv'
           /\ let_starts good good' tenv x_m Value d tenv').
  Proof.
    intros Hty Hclass Hruns.
    rewrite <- (result_type_kind arg1_m arg2_m ty_m Hclass).
    apply
      (add_variable_starts R X name_of var_of kind_of subkind_of HT HB HD
         HE good good' dacc x ty tenv x_m ty_m d accumulator Hx Hty Hwf
         Hfresh Hfitting).
    - exact
        (result_type_fits tenv arg1_m arg2_m ty1_m ty2_m ty_m Hfitting Hty1
           Hty2 Hk1 Hk2 Hclass).
    - exact
        (result_type_variables tenv arg1_m arg2_m ty_m first_may_occur
           second_may_occur Hclass).
    - exact Hruns.
    - exact (Hkeeps ty ty_m Hty Hclass).
    - exact Hvalid.
    - intros statics hp hp' rd rd' vars valuation v _ _ _ n w Hn.
      rewrite (result_type_no_tag arg1_m arg2_m ty_m Hclass) in Hn.
      destruct Hn.
    - rewrite (result_type_kind arg1_m arg2_m ty_m Hclass). exact Hgood.
  Qed.

  (* -------------------------------------------------------------- *)
  (* What Simplify returns at the end                               *)
  (* -------------------------------------------------------------- *)

  (* A result made of the term of a simple. *)
  Lemma created_simple (dacc' : DA.t) (s0 : Simple.t) (s_m : simple)
      (tenv' : Typing_env.t) :
    simple_reads R s0 s_m ->
    runs_as tenv d (FlambdaTermLanguage.Simple s_m) ->
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m Value d tenv' ->
    if_returns
      (SPR.create (Simplify.decl.Flambda.Simple s0) false dacc') binds.
  Proof.
    intros Hreads Hruns Hacc Hstarts.
    m_weaken
      (if_returns_both _ _ _
         (make_result R HM (Simplify.decl.Flambda.Simple s0) false
            dacc')
         (flag_of_create HF (Simplify.decl.Flambda.Simple s0) false
            dacc'))
      as r [Hr Hflag].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds. rewrite Hsn. cbv beta iota.
      exists (FlambdaTermLanguage.Simple s_m), tenv'. rewrite Hnamed, Hdacc.
      split; [ | split; [exact Hruns | split; [exact Hacc | exact Hstarts]]].
      exists s_m. split; [exact Hreads | reflexivity].
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* A result made of the term of a primitive that reads. *)
  Lemma created_prim (dacc' : DA.t) (prim : P.t) (dbg0 : Debuginfo.t)
      (d' : named) (tenv' : Typing_env.t) :
    primitive_reads R prim d' ->
    runs_as tenv d d' ->
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m Value d tenv' ->
    if_returns
      (SPR.create (Simplify.decl.Flambda.Prim prim dbg0) false dacc')
      binds.
  Proof.
    intros Hreads Hruns Hacc Hstarts.
    m_weaken
      (if_returns_both _ _ _
         (make_result R HM (Simplify.decl.Flambda.Prim prim dbg0) false
            dacc')
         (flag_of_create HF (Simplify.decl.Flambda.Prim prim dbg0) false
            dacc'))
      as r [Hr Hflag].
    destruct r as [simplified | f]; [ | contradiction].
    destruct Hr as [Hdacc Hnamed].
    destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
      [ | contradiction].
    cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds. rewrite Hsn. cbv beta iota.
      exists d', tenv'. rewrite Hnamed, Hdacc.
      split; [ | split; [exact Hruns | split; [exact Hacc | exact Hstarts]]].
      cbn [result_term_reads]. left. exact Hreads.
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* A result made of the term given: the term stays. *)
  Lemma stays (dacc' : DA.t) (tenv' : Typing_env.t) :
    accumulator_reads R dacc' tenv' ->
    let_starts good good' tenv x_m Value d tenv' ->
    if_returns (SPR.create term false dacc') binds.
  Proof.
    intros Hacc Hstarts.
    destruct term_is_a_primitive as (prim & dbg0 & Hterm & Hreads).
    rewrite Hterm.
    apply (created_prim dacc' prim dbg0 d tenv' Hreads); [ | exact Hacc
      | exact Hstarts].
    intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
  Qed.

  (* The answer that nothing is known: the term stays, and its variable
     gets the type of any tagged immediate. *)
  Lemma unknown_binds (denv : DE.t) :
    if_returns
      (Tagged_arith.simplify_result_unknown op dacc term x denv tt) binds.
  Proof.
    unfold Tagged_arith.simplify_result_unknown.
    m_any machine_width. m_assoc.
    unfold Tagged.unknown, Tagged.arg_kind.
    rewrite (kind_is_tagged R HM). m_pure.
    m_with
      (variable_starts _ any_tagged_immediate (type_any_tagged R HM)
         (or_intror (or_introl eq_refl)) any_runs)
      as dacc' (tenv' & Hacc' & Hstarts).
    exact (stays dacc' tenv' Hacc' Hstarts).
  Qed.

  (* The answer Invalid, where the operation has no result. *)
  Lemma invalid_binds (kind : K.t) :
    (forall i1 i2 r : Z,
       possible1 i1 ->
       possible2 i2 ->
       eval_int_arith tagged_width op_m i1 i2 = Some r ->
       False) ->
    if_returns (Tagged_arith.simplify_result_invalid dacc x kind tt) binds.
  Proof.
    intros H.
    m_weaken (result_invalid_is_invalid kind dacc x (make_invalid R HM))
      as r Hr.
    destruct r as [simplified | f]; [ | contradiction].
    cbn [is_invalid_result] in Hr.
    split.
    - unfold result_binds. rewrite Hr. exact (invalid_runs H).
    - unfold does_not_reify. rewrite Hr. exact I.
  Qed.

  (* The alias type that the check makes of a simple, at the kind of
     the results. *)
  Lemma alias_of_result_kind (s : Simple.t) (s_m : simple) :
    simple_reads R s s_m ->
    if_returns (T.alias_type_of Tagged.result_kind s)
      (fun ty => type_reads R ty (alias_type_of Value s_m)).
  Proof.
    intros Hs. unfold Tagged.result_kind, Tagged.arg_kind.
    rewrite (kind_is_tagged R HM). exact (alias_of_tagged R HA s s_m Hs).
  Qed.

  (* -------------------------------------------------------------- *)
  (* The check of the possible results                              *)
  (* -------------------------------------------------------------- *)

  (* The type where nothing more is known: that of any tagged
     immediate. *)
  Ltac unknown_type :=
    let machine_width := fresh "machine_width" in
    m_any machine_width;
    unfold Tagged.unknown, Tagged.arg_kind;
    rewrite (kind_is_tagged R HM); m_pure; m_ret;
    unfold type_of; cbn [fst snd]; left; exact (type_any_tagged R HM).

  (* On a set of which every element may be there, and which says of
     every pair of numbers that the two arguments may be what the
     operation gives. [kind] is the kind of the results. *)
  Lemma check_binds (first : bool) (denv : DE.t) (kind : K.t) :
    (forall (s : Simple.t) (s_m : simple),
       simple_reads R s s_m ->
       if_returns (T.alias_type_of kind s)
         (fun ty => type_reads R ty (alias_type_of Value s_m))) ->
    forall s : Possible_result.Set_.t,
      (forall pr : Possible_result.t,
         In pr s ->
         element_ok R (if first then arg1 else arg2)
           (if first then arg1_m else arg2_m) pr) ->
      (forall i1 i2 r : Z,
         possible1 i1 ->
         possible2 i2 ->
         eval_int_arith tagged_width op_m i1 i2 = Some r ->
         covered R (if first then arg1 else arg2)
           (if first then arg1_m else arg2_m) s (if first then i1 else i2)
           r) ->
      if_returns
        (Tagged_arith.simplify_check_possible_results op dacc term dbg x
           denv kind
           (fun u : unit =>
              Tagged_arith.simplify_result_invalid dacc x kind u)
           s)
        binds.
  Proof.
    intros Halias s Hok Hcover.
    pose proof (other_reads first) as Hother.
    unfold Tagged_arith.simplify_check_possible_results.
    destruct s as [ | pr1 rest]; cbn [Possible_result.Set_.is_empty];
      m_pure.
    { apply invalid_binds. intros i1 i2 r Hi1 Hi2 Heval.
      destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [] & _). }
    (* The term. *)
    apply (if_returns_bind _ _ (named_for R term dbg (pr1 :: rest))).
    { destruct rest as [ | pr2 rest];
        cbn [Possible_result.Set_.get_singleton]; m_pure.
      - destruct pr1 as [s1 | p | i]; cbn [named_for].
        + exact (make_simple R HM s1).
        + exact (make_prim R HM p dbg).
        + exact (make_term_of_number R HM i).
      - m_ret. destruct pr1; reflexivity. }
    intros named Hnamed.
    (* The type and the simple. *)
    apply
      (if_returns_bind _ _
         (type_of R (if first then arg1_m else arg2_m) (pr1 :: rest))).
    { apply
        (if_returns_bind _ _
           (fun numbers : list Num.t =>
              (Datatypes.length numbers <= Datatypes.length (pr1 :: rest))%nat
              /\ (Datatypes.length numbers = Datatypes.length (pr1 :: rest) ->
                  forall pr : Possible_result.t,
                    In pr (pr1 :: rest) ->
                    exists e : Num.t,
                      pr = Possible_result.Exactly e /\ In e numbers))).
      { unfold Possible_result.Set_.elements. m_pure.
        eapply if_returns_as_run;
          [intros n st; apply (list_filter_map HL) | ].
        apply filter_numbers.
        intros [s1 | p | e]; eexists; (split; [reflexivity | ]);
          intros e'; split; intros H; first [discriminate H | idtac].
        - injection H as <-. reflexivity.
        - injection H as <-. reflexivity. }
      intros numbers [_ Hall].
      unfold Possible_result.Set_.cardinal.
      m_with
        (if_returns_of_run _ _
           (Simplify.contracts.List.length_returns_the_length
              (list_length HL) _ (pr1 :: rest)))
        as tmp4 ->.
      m_with
        (if_returns_of_run _ _
           (Simplify.contracts.List.length_returns_the_length
              (list_length HL) _ numbers))
        as tmp5 ->.
      destruct
        (Z.eqb_spec (Z.of_nat (Datatypes.length numbers))
           (Z.of_nat (Datatypes.length (pr1 :: rest))))
        as [Hlength | Hlength].
      - (* Every element is a number. *)
        apply Nat2Z.inj in Hlength. specialize (Hall Hlength).
        m_with (set_of_list R HS numbers) as set Hset.
        unfold Tagged.these.
        m_with (type_these R HM set) as ty Hty.
        apply
          (if_returns_bind _ _
             (fun found : option Simple.t =>
                match found with
                | Some s0 =>
                  exists c : Num.t,
                    contents_of R set = [c] /\ number_simple R c s0
                | None => True
                end)).
        { m_with (set_get_singleton R HS set) as answer Hanswer.
          destruct answer as [c | ].
          - apply
              (if_returns_bind_bind (Num.to_const c)
                 Simplify.decl.Simple.const).
            m_with (make_constant_of_number R HM c) as simple Hsimple.
            m_ret. exists c. split; [exact Hanswer | exact Hsimple].
          - m_ret. exact I. }
        intros [simple | ] Hsimple; m_ret; unfold type_of; cbn [fst snd].
        + right. destruct Hsimple as (c & Hc & Hsimple).
          exists c, (map (value_of R) (contents_of R set)).
          split; [exact Hsimple | split; [exact Hty | ]].
          intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
          exists e. split; [reflexivity | ].
          destruct (Hset e He) as (c' & Hc' & Hv).
          split; [ | rewrite <- Hv; exact (in_map (value_of R) _ _ Hc')].
          rewrite Hc in Hc'. destruct Hc' as [<- | []]. symmetry. exact Hv.
        + right. exists (map (value_of R) (contents_of R set)).
          split; [exact Hty | ].
          intros pr Hpr. destruct (Hall pr Hpr) as (e & -> & He).
          exists e. split; [reflexivity | ].
          destruct (Hset e He) as (c' & Hc' & Hv). rewrite <- Hv.
          exact (in_map (value_of R) _ _ Hc').
      - (* Not every element is a number. *)
        destruct rest as [ | pr2 rest];
          cbn [Possible_result.Set_.get_singleton]; m_pure.
        + destruct pr1 as [s1 | p | i].
          * pose proof (Hok _ (or_introl eq_refl)) as Hs1'.
            cbn [element_ok] in Hs1'. subst s1.
            m_with (Halias _ _ Hother) as tmp8 Htmp8. m_ret.
            unfold type_of. cbn [fst snd]. left.
            split; [reflexivity | exact Htmp8].
          * unknown_type.
          * unknown_type.
        + unknown_type. }
    intros [ty simple_opt] Htype. cbv beta iota.
    unfold type_of in Htype. cbn [fst snd] in Htype.
    (* What the set says of every result. *)
    assert (Hlist :
      forall l : list Z,
        (forall pr : Possible_result.t,
           In pr (pr1 :: rest) ->
           exists e : Num.t,
             pr = Possible_result.Exactly e /\ In (value_of R e) l) ->
        forall i1 i2 r : Z,
          possible1 i1 ->
          possible2 i2 ->
          eval_int_arith tagged_width op_m i1 i2 = Some r ->
          In r l).
    { intros l Hall i1 i2 r Hi1 Hi2 Heval.
      destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & Hpr & Hcov).
      destruct (Hall pr Hpr) as (e & -> & He). cbn [covers] in Hcov.
      rewrite <- Hcov. exact He. }
    destruct simple_opt as [simple | ]; cbv beta iota.
    - (* A simple. *)
      destruct Htype as [[Hs Hty] | (c & l & Hc & Hty & Hall)].
      + (* The set is that one simple, which is the other argument. *)
        injection Hs as -> ->.
        pose proof (Hok _ (or_introl eq_refl)) as Hs1'.
        cbn [element_ok] in Hs1'. subst simple.
        assert (Hruns :
          runs_as tenv d
            (FlambdaTermLanguage.Simple (if first then arg1_m else arg2_m))).
        { apply (other_runs first). intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [<- | []] & Hc).
          destruct Hc as [_ Hr]. exact Hr. }
        m_with
          (variable_starts ty _ Hty (other_is_a_result_type first)
             (other_typed first Hruns))
          as dacc' (tenv' & Hacc' & Hstarts).
        m_with (make_simple R HM (if first then arg1 else arg2)) as named'
          ->.
        exact (created_simple dacc' _ _ tenv' Hother Hruns Hacc' Hstarts).
      + (* The reading of every element is the integer of one number. *)
        m_with
          (variable_starts ty _ Hty (or_introl (ex_intro _ l eq_refl))
             (these_runs l
                (Hlist l
                   (fun pr Hpr =>
                      match Hall pr Hpr with
                      | ex_intro _ e (conj He (conj _ Hl)) =>
                        ex_intro _ e (conj He Hl)
                      end))))
          as dacc' (tenv' & Hacc' & Hstarts).
        m_with (make_simple R HM simple) as named' ->.
        apply (created_simple dacc' simple _ tenv' Hc);
          [ | exact Hacc' | exact Hstarts].
        apply constant_runs. intros i1 i2 r Hi1 Hi2 Heval.
        destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & Hpr & Hcov).
        destruct (Hall pr Hpr) as (e & -> & He & _). cbn [covers] in Hcov.
        rewrite <- Hcov. exact He.
    - (* No simple. The variable gets the type first. *)
      assert (Hstart :
        if_returns (DA.add_variable dacc x ty)
          (fun dacc' =>
             exists tenv' : Typing_env.t,
               accumulator_reads R dacc' tenv'
               /\ let_starts good good' tenv x_m Value d tenv')).
      { destruct Htype as [Hany | (l & Hl & Hall)].
        - exact
            (variable_starts ty _ Hany (or_intror (or_introl eq_refl))
               any_runs).
        - exact
            (variable_starts ty _ Hl (or_introl (ex_intro _ l eq_refl))
               (these_runs l (Hlist l Hall))). }
      m_with Hstart as dacc' (tenv' & Hacc' & Hstarts).
      destruct rest as [ | pr2 rest].
      + destruct pr1 as [s1 | p | i]; cbn [named_for] in Hnamed.
        * (* The one simple, which is the other argument. *)
          subst named.
          pose proof (Hok _ (or_introl eq_refl)) as Hs1'.
          cbn [element_ok] in Hs1'. subst s1.
          apply (created_simple dacc' _ _ tenv' Hother);
            [ | exact Hacc' | exact Hstarts].
          apply (other_runs first). intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [<- | []] & Hc).
          destruct Hc as [_ Hr]. exact Hr.
        * (* The one primitive: the negation or the complement of the
             other argument. *)
          subst named.
          pose proof (Hok _ (or_introl eq_refl)) as Hp.
          cbn [element_ok] in Hp.
          destruct Hp as [Hp | Hp].
          -- apply (created_prim dacc' p dbg _ tenv' Hp);
               [ | exact Hacc' | exact Hstarts].
             apply (negation_runs first).
             intros i1 i2 r Hi1 Hi2 Heval.
             destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
               as (pr & [<- | []] & Hc).
             destruct Hc as [[_ Hr] | [Hp' _]]; [exact Hr | ].
             exfalso.
             exact (not_both_readings R p _ _ Hp Hp').
          -- apply (created_prim dacc' p dbg _ tenv' Hp);
               [ | exact Hacc' | exact Hstarts].
             apply (complement_runs first).
             intros i1 i2 r Hi1 Hi2 Heval.
             destruct (Hcover i1 i2 r Hi1 Hi2 Heval)
               as (pr & [<- | []] & Hc).
             destruct Hc as [[Hp' _] | [_ Hr]]; [ | exact Hr].
             exfalso.
             exact (not_both_readings R p _ _ Hp' Hp).
        * (* The one number: its constant. *)
          destruct Hnamed as (s0 & -> & Hs0).
          apply (created_simple dacc' s0 _ tenv' Hs0);
            [ | exact Hacc' | exact Hstarts].
          apply constant_runs. intros i1 i2 r Hi1 Hi2 Heval.
          destruct (Hcover i1 i2 r Hi1 Hi2 Heval) as (pr & [<- | []] & Hc).
          cbn [covers] in Hc. symmetry. exact Hc.
      + (* Two elements or more: the term stays. *)
        assert (Hterm : named = term) by (destruct pr1; exact Hnamed).
        subst named.
        exact (stays dacc' tenv' Hacc' Hstarts).
  Qed.

  (* ------------------------------------------------------------ *)
  (* One argument known                                           *)
  (* ------------------------------------------------------------ *)

  (* [table] is the table of the side that is known, [result c j] the
     model's operation on the number [c] of that side and a number
     [j] of the other; [unknown] and [check] are what Simplify does
     where the fold gives no set, and with the set that it gives. *)
  Lemma one_side_binds (first : bool) (denv : DE.t)
      (unknown : unit -> M SPR.t)
      (check : Possible_result.Set_.t -> M SPR.t)
      (table : Num.t -> M (answer Num.t))
      (result : Num.t -> Z -> option Z) (nums : Num.Set_.t) :
    if_returns (unknown tt) binds ->
    (forall s : Possible_result.Set_.t,
       (forall pr : Possible_result.t,
          In pr s ->
          element_ok R (if first then arg1 else arg2)
            (if first then arg1_m else arg2_m) pr) ->
       (forall i1 i2 r : Z,
          possible1 i1 ->
          possible2 i2 ->
          eval_int_arith tagged_width op_m i1 i2 = Some r ->
          covered R (if first then arg1 else arg2)
            (if first then arg1_m else arg2_m) s
            (if first then i1 else i2) r) ->
       if_returns (check s) binds) ->
    (forall c : Num.t,
       fits R c ->
       if_returns (table c)
         (fun a =>
            answer_is_sound tagged_width (value_of R) a (result c)
            /\ other_primitive_answer a (result c))) ->
    (forall c : Num.t, In c (contents_of R nums) -> fits R c) ->
    (forall i1 i2 r : Z,
       possible1 i1 ->
       possible2 i2 ->
       eval_int_arith tagged_width op_m i1 i2 = Some r ->
       exists c : Num.t,
         In c (contents_of R nums)
         /\ in_range tagged_width (if first then i1 else i2) = true
         /\ result c (if first then i1 else i2) = Some r) ->
    if_returns
      (Tagged_arith.simplify_only_one_side_known denv unknown check table
         nums
         (@Num.Set_.fold (option Possible_result.Set_.t))
         (if first then arg1 else arg2))
      binds.
  Proof.
    intros Hunknown Hcheck Htable Hfits Hlink.
    pose proof (other_reads first) as Hother.
    unfold Tagged_arith.simplify_only_one_side_known.
    set (other := if first then arg1 else arg2) in *.
    set (other_m := if first then arg1_m else arg2_m) in *.
    pose
      (inv :=
         fun (seen : list Num.t) (acc : option Possible_result.Set_.t) =>
           match acc with
           | None => True
           | Some s =>
             (forall pr : Possible_result.t,
                In pr s -> element_ok R other other_m pr)
             /\ forall c : Num.t,
                  In c seen ->
                  forall j r : Z,
                    in_range tagged_width j = true ->
                    result c j = Some r ->
                    covered R other other_m s j r
           end).
    eapply if_returns_bind.
    { eapply if_returns_as_run;
        [intros n st; apply (set_fold R HS) | ].
      apply (if_returns_fold_of_list _ inv (contents_of R nums))
        with (seen := []) (a := Some Possible_result.Set_.empty).
      - intros e seen acc He Hinv. cbv beta.
        destruct acc as [s | ]; [ | m_ret; exact I].
        destruct Hinv as [Hok Hcov].
        (* The set after one more element that may be there and that
           says what the operation is on the number [e]. *)
        assert (Hadd :
          forall pr : Possible_result.t,
            element_ok R other other_m pr ->
            (forall j r : Z,
               in_range tagged_width j = true ->
               result e j = Some r ->
               covers R other other_m pr j r) ->
            if_returns (Possible_result.Set_.add pr s)
              (fun s' => inv (seen ++ [e]) (Some s'))).
        { intros pr Hpr Hnew.
          m_weaken (add_keeps R HN HM other other_m pr s Hok) as s'
            (Hkeep & Hin' & Hcov').
          split.
          - intros pr' Hpr'.
            destruct (Hin' pr' Hpr') as [-> | Hold];
              [exact Hpr | exact (Hok pr' Hold)].
          - intros c Hc j r Hj Hr. apply in_app_or in Hc.
            destruct Hc as [Hc | [<- | []]].
            + destruct (Hcov c Hc j r Hj Hr) as (pr' & Hpr' & Hcovers).
              exists pr'. split; [exact (Hkeep pr' Hpr') | exact Hcovers].
            + exact (Hcov' j r (Hnew j r Hj Hr)). }
        m_with (Htable e (Hfits e He)) as a [Hsound Hprim].
        destruct a as [result_e | | | kind' | width | | ];
          cbn [answer_is_sound other_primitive_answer] in Hsound, Hprim.
        + (* A number. *)
          eapply if_returns_bind;
            [ | intros s' Hs'; m_ret; exact Hs'].
          apply Hadd; [exact I | ]. intros j r Hj Hr. cbn [covers].
          rewrite (Hsound j Hj) in Hr. injection Hr as <-. reflexivity.
        + (* The other argument. *)
          eapply if_returns_bind;
            [ | intros s' Hs'; m_ret; exact Hs'].
          apply Hadd; [reflexivity | ]. intros j r Hj Hr. cbn [covers].
          rewrite (Hsound j Hj) in Hr. injection Hr as <-.
          split; reflexivity.
        + (* The negation of the other argument. *)
          unfold Tagged.arg_kind. rewrite (kind_is_tagged R HM). m_pure.
          m_any machine_width.
          eapply if_returns_bind.
          { eapply if_returns_bind;
              [exact (make_zero R HM machine_width)
              | intros kind0 Hkind0; exact Hkind0]. }
          intros zero Hzero. cbv zeta.
          assert (Hreads :
            primitive_reads R
              (P.Binary (P.Int_arith_ K.Standard_int.Tagged_immediate P.Sub)
                 zero other)
              (negation_of other_m)).
          { cbn [primitive_reads].
            exists (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 0)),
              other_m.
            split; [exact Hzero | split; [exact Hother | reflexivity]]. }
          eapply if_returns_bind;
            [ | intros s' Hs'; m_ret; exact Hs'].
          apply Hadd; [left; exact Hreads | ].
          intros j r Hj Hr. cbn [covers]. left.
          split; [exact Hreads | ]. rewrite <- (Hprim j). exact Hr.
        + (* The complement of the other argument. *)
          destruct Hprim as [-> Hnot]. cbv zeta.
          assert (Hreads :
            primitive_reads R
              (P.Unary (P.Int_arith K.Standard_int.Tagged_immediate P.Not)
                 other)
              (complement_of other_m)).
          { cbn [primitive_reads]. exists other_m.
            split; [exact Hother | reflexivity]. }
          eapply if_returns_bind;
            [ | intros s' Hs'; m_ret; exact Hs'].
          apply Hadd; [right; exact Hreads | ].
          intros j r Hj Hr. cbn [covers]. right.
          split; [exact Hreads | ]. rewrite (Hnot j) in Hr.
          injection Hr as <-. reflexivity.
        + (* A negation of floats: no answer of these tables. *)
          contradiction.
        + (* Nothing is known. *)
          m_ret. exact I.
        + (* No result. *)
          m_ret. split; [exact Hok | ].
          intros c Hc j r Hj Hr. apply in_app_or in Hc.
          destruct Hc as [Hc | [<- | []]];
            [exact (Hcov c Hc j r Hj Hr) | ].
          rewrite (Hsound j Hj) in Hr. discriminate Hr.
      - split; [intros pr [] | intros c []]. }
    intros acc Hacc. cbn [app] in Hacc.
    destruct acc as [s | ]; [ | exact Hunknown].
    destruct Hacc as [Hok Hcov].
    apply (Hcheck s Hok).
    intros i1 i2 r Hi1 Hi2 Heval.
    destruct (Hlink i1 i2 r Hi1 Hi2 Heval) as (c & Hc & Hj & Hr).
    exact (Hcov c Hc _ r Hj Hr).
  Qed.

  (* ------------------------------------------------------------ *)
  (* The whole function                                           *)
  (* ------------------------------------------------------------ *)

  Lemma simplify_binds :
    if_returns
      (Tagged_arith.simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
      binds.
  Proof.
    pose proof Hin as (Hacc & Ha1 & Ht1 & Ha2 & Ht2 & Hterm).
    unfold Tagged_arith.simplify.
    m_with
      (if_returns_both _ _ _ (if_returns_both _ _ _ Hacc Hwidth)
         (if_returns_both _ _ _ Hfits1 Hfits2))
      as denv [[Hte Hmw] [Hrun1 Hrun2]].
    m_with
      (if_returns_both _ _ _ Hte (if_returns_both _ _ _ Hrun1 Hrun2))
      as te (Henv & Hans1 & Hans2).
    (* What a prover answers, by the two claims and the premise that
       its numbers fit. *)
    assert (Hprover :
      forall (ty : T.t) (ty_m : flambda_type),
        type_reads R ty ty_m ->
        FlambdaProversSpec.well_formed_input tenv ty_m ->
        if_returns
          (Simplify.decl.Number_adjuncts.For_tagged_immediates
             .unboxed_prover te ty)
          (fun answer =>
             forall nums : Num.Set_.t,
               answer = T.Known_result nums ->
               forall c : Num.t, In c (contents_of R nums) -> fits R c) ->
        if_returns
          (Simplify.decl.Number_adjuncts.For_tagged_immediates
             .unboxed_prover te ty)
          (fun answer =>
             match answer with
             | T.Known_result nums =>
               (forall c : Num.t, In c (contents_of R nums) -> fits R c)
               /\ forall i : Z,
                    possible_tagged_immediate tenv ty_m i ->
                    exists c : Num.t,
                      In c (contents_of R nums) /\ value_of R c = i
             | T.Need_meet => True
             | T.Invalid =>
               forall i : Z, ~ possible_tagged_immediate tenv ty_m i
             end)).
    { intros ty ty_m Hty Hwfty Hfit.
      m_weaken
        (if_returns_both _ _ _
           (prover_known R HP te ty tenv ty_m Henv Hty Hwfty)
           (if_returns_both _ _ _ Hfit
              (prover_invalid R HP te ty tenv ty_m Henv Hty Hwfty)))
        as answer (Hk & Hf & Hi).
      destruct answer as [nums | | ];
        [ split; [exact (Hf nums eq_refl) | exact (Hk nums eq_refl)]
        | exact I
        | exact (Hi eq_refl) ]. }
    m_with (Hprover arg1_ty ty1_m Ht1 Hwf1 Hans1) as proof1 Hp1.
    m_with (Hprover arg2_ty ty2_m Ht2 Hwf2 Hans2) as proof2 Hp2.
    cbv beta zeta.
    destruct proof1 as [nums1 | | ], proof2 as [nums2 | | ].
    - (* Both arguments known. *)
      destruct Hp1 as [Hfit1 Hknown1], Hp2 as [Hfit2 Hknown2].
      unfold Tagged.ok_to_evaluate. m_pure.
      m_any u1. m_any u2. m_any cardinal1. m_any more.
      destruct more; [exact (unknown_binds denv) | ].
      m_with (set_cross_product R HS nums1 nums2) as all_pairs Hpairs.
      pose
        (inv :=
           fun (seen : list (Num.t * Num.t))
             (acc : Possible_result.Set_.t) =>
             (forall pr : Possible_result.t,
                In pr acc ->
                exists e : Num.t, pr = Possible_result.Exactly e)
             /\ forall c1 c2 : Num.t,
                  In (c1, c2) seen ->
                  fits R c1 ->
                  fits R c2 ->
                  in_range tagged_width (value_of R c1) = true ->
                  in_range tagged_width (value_of R c2) = true ->
                  forall r : Z,
                    eval_int_arith tagged_width op_m (value_of R c1)
                      (value_of R c2)
                    = Some r ->
                    forall j : Z, covered R arg1 arg1_m acc j r).
      eapply if_returns_bind.
      { eapply if_returns_as_run;
          [intros n st; apply (pair_set_fold R HS) | ].
        apply (if_returns_fold_of_list _ inv (pair_contents_of R all_pairs))
          with (seen := []) (a := Possible_result.Set_.empty).
        - intros [c1 c2] seen acc _ [Hall Hcov]. cbv beta iota.
          m_any machine_width.
          m_with
            (if_returns_under
               (fits R c1
                /\ fits R c2
                /\ in_range tagged_width (value_of R c1) = true
                /\ in_range tagged_width (value_of R c2) = true)
               _ _
               (fun H =>
                  op_correct R HN machine_width op c1 c2 (proj1 H)
                    (proj1 (proj2 H)) (proj1 (proj2 (proj2 H)))
                    (proj2 (proj2 (proj2 H)))))
            as answer Hanswer.
          assert (Hok :
            forall pr : Possible_result.t,
              In pr acc -> element_ok R arg1 arg1_m pr).
          { intros pr Hpr. destruct (Hall pr Hpr) as (e & ->). exact I. }
          destruct answer as [e | ].
          + m_weaken
              (add_keeps R HN HM arg1 arg1_m (Possible_result.Exactly e) acc
               Hok)
              as acc' (Hkeep & Hnew & Hcov').
            split.
            * intros pr Hpr.
              destruct (Hnew pr Hpr) as [-> | Hold];
                [exists e; reflexivity | exact (Hall pr Hold)].
            * intros c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j.
              apply in_app_or in Hc. destruct Hc as [Hc | [Hc | []]].
              -- destruct (Hcov c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j)
                   as (pr & Hpr & Hcovers).
                 exists pr. split; [exact (Hkeep pr Hpr) | exact Hcovers].
              -- injection Hc as <- <-. apply Hcov'. cbn [covers].
                 symmetry.
                 exact
                   (Hanswer (conj Hf1 (conj Hf2 (conj Hr1 Hr2))) r Hr).
          + m_ret. split; [exact Hall | ].
            intros c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j.
            apply in_app_or in Hc. destruct Hc as [Hc | [Hc | []]];
              [exact (Hcov c1' c2' Hc Hf1 Hf2 Hr1 Hr2 r Hr j) | ].
            injection Hc as <- <-.
            rewrite (Hanswer (conj Hf1 (conj Hf2 (conj Hr1 Hr2)))) in Hr.
            discriminate Hr.
        - split; [intros pr [] | intros c1 c2 []]. }
      intros acc [Hall Hcov]. cbn [app] in Hcov.
      apply (check_binds true denv _ alias_of_result_kind acc).
      + intros pr Hpr. destruct (Hall pr Hpr) as (e & ->). exact I.
      + intros i1 i2 r Hi1 Hi2 Heval.
        destruct (Hknown1 i1 Hi1) as (c1 & Hc1 & Hv1).
        destruct (Hknown2 i2 Hi2) as (c2 & Hc2 & Hv2).
        apply
          (Hcov c1 c2 (Hpairs c1 c2 Hc1 Hc2) (Hfit1 c1 Hc1) (Hfit2 c2 Hc2)).
        * rewrite Hv1. exact (proj1 Hi1).
        * rewrite Hv2. exact (proj1 Hi2).
        * rewrite Hv1, Hv2. exact Heval.
    - (* The first argument known, the second not. *)
      destruct Hp1 as [Hfit1 Hknown1].
      unfold Tagged.ok_to_evaluate. m_pure. m_any u1.
      m_with Hmw as machine_width ->.
      apply
        (one_side_binds false denv _ _ _
           (fun c j =>
              eval_int_arith tagged_width op_m (value_of R c) j)
           nums1).
      + exact (unknown_binds denv).
      + intros s Hok Hcov.
        exact (check_binds false denv _ alias_of_result_kind s Hok Hcov).
      + intros c Hc. exact (rhs_table R HN HM op c Hc).
      + exact Hfit1.
      + intros i1 i2 r Hi1 Hi2 Heval.
        destruct (Hknown1 i1 Hi1) as (c & Hc & Hv). exists c.
        split; [exact Hc | split; [exact (proj1 Hi2) | ]].
        rewrite Hv. exact Heval.
    - (* The second prover answers Invalid. *)
      apply invalid_binds. intros i1 i2 r _ Hi2 _. exact (Hp2 i2 Hi2).
    - (* The second argument known, the first not. *)
      destruct Hp2 as [Hfit2 Hknown2].
      unfold Tagged.ok_to_evaluate. m_pure. m_any u1.
      m_with Hmw as machine_width ->.
      apply
        (one_side_binds true denv _ _ _
           (fun c j =>
              eval_int_arith tagged_width op_m j (value_of R c))
           nums2).
      + exact (unknown_binds denv).
      + intros s Hok Hcov.
        exact (check_binds true denv _ alias_of_result_kind s Hok Hcov).
      + intros c Hc. exact (lhs_table R HN HM op c Hc).
      + exact Hfit2.
      + intros i1 i2 r Hi1 Hi2 Heval.
        destruct (Hknown2 i2 Hi2) as (c & Hc & Hv). exists c.
        split; [exact Hc | split; [exact (proj1 Hi1) | ]].
        rewrite Hv. exact Heval.
    - (* Neither argument known. *)
      exact (unknown_binds denv).
    - apply invalid_binds. intros i1 i2 r _ Hi2 _. exact (Hp2 i2 Hi2).
    - (* The first prover answers Invalid. *)
      apply invalid_binds. intros i1 i2 r Hi1 _ _. exact (Hp1 i1 Hi1).
    - apply invalid_binds. intros i1 i2 r Hi1 _ _. exact (Hp1 i1 Hi1).
    - apply invalid_binds. intros i1 i2 r Hi1 _ _. exact (Hp1 i1 Hi1).
  Qed.

End Under_the_contracts.

(* THE THEOREM. The readings, the eleven groups and the premises on the
   inputs are its premises. *)
Theorem simplify_arith_tagged_binds : simplify_arith_tagged_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HN HS HL HM HP HT HB HD HE HF
    HA good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m
    ty1_m arg2_m ty2_m x_m Hin Hwidth Hfits1 Hfits2 Hty1 Hty2 Hk1 Hk2 Hwf1
    Hwf2 Hbinds.
  destruct Hbinds
    as (Hx & Hfresh & Hwf & Hfitting & Hkeeps & Hvalid & Hgood).
  exact
    (simplify_binds R X name_of var_of kind_of subkind_of HN HS HL HM HP HT
       HB HD HE HF HA good good' op dacc term dbg arg1 arg1_ty arg2 arg2_ty
       x tenv arg1_m ty1_m arg2_m ty2_m x_m Hin Hwidth Hfits1 Hfits2 Hx Hwf
       Hfresh Hfitting Hty1 Hty2 Hk1 Hk2 Hwf1 Hwf2 Hkeeps Hvalid Hgood).
Qed.
