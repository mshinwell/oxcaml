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

(* CR mshinwell: one premise of this file writes two calls of the
   compiler's text in their order: [km_const] of [arith_kind_makers] is
   of [bind (ko_to_const o i) (fun c => Simple.const c)], the two calls
   by which [these] of [Int_ops_for_binary_arith] makes the simple of
   the one number of a set (middle_end/flambda2/simplify/
   simplify_binary_primitive.ml, line 317). It is a premise of these
   proofs, not a transcription of that text as a function (PROVENANCE.md
   has the row). The start condition [arith_kind_start] names three
   calls that the text makes (DE.machine_width, the module's prover,
   DA.add_variable), each asked from the states after the state of the
   call, not in their order. This file has the MIT header of an original
   file: are more credits owed? *)

(* THE ARITHMETIC OF TWO INTEGERS THAT ARE NOT TAGGED IMMEDIATES, IN THE
   FORM OF THE STATES: [Binary_arith_like.simplify] at
   [Int_ops_for_binary_arith] of the six modules of naked integers
   (Simplify_binary_primitive.v 1018 to 1029: [Binary_int_arith_naked_
   immediate], [_int8], [_int16], [_int32], [_int64], [_nativeint]).
   One statement of the function over the module's declared calls
   ([binary_int_arith_kind_correct]) and its six instances.

   WHAT THE STATEMENT CONCLUDES ([arith_kind_result]). Of the states of
   record ([record_states starts], SimplifyTextCallsSpec.v), from a state
   [s0] with [ok] that holds the inputs and satisfies the start
   condition: IF THE TEXT RETURNS a result [r] at the state [s'], then
   [r] is not [Rewritten], and
   - where it is Invalid, the model's term [d] has no value in [tenv]
     ([never_runs]);
   - where it is Ok, its flag [try_reify] is false; its term reads, at
     [s'], as a term [d'] of the model ([arith_kinds_term_reads]) and
     [d] runs as [d'] in [tenv] ([runs_as]); and the accumulator of the
     result is one that [DA.add_variable] answered, in a call of the
     text after [s0], at a type that reads as a type of the model that
     has the kind of the module, fits [tenv], has its free variables in
     scope and that every value of [d] has ([arith_type_ok]): the
     property [Q] that the premise of that call gives holds of it, and
     the state after that call comes before [s'].
   [d] is the model's arithmetic at the module's kind [km] on what the
   two arguments read as.

   THE BINDING IS A PREMISE, NOT A THEOREM HERE. The premise on
   [DA.add_variable] is a nest ([add_variable_gives]): from every state
   with [ok] after [s0] that holds the accumulator, the variable and a
   type, where the call returns and the type read at the state of the
   call is one of [arith_type_ok], [Q] holds. [Q] is the caller's: the
   theorem of the binding in the form of the states
   (add_variable_starts_states, of a unit that is read and not yet
   landed) gives the [Q] that the [Let] starts; that composition is
   not here.

   THE READINGS. Of the values of the compiler at each state ([Rs]),
   of its expressions at each state ([Xs]) as landed; of the numbers of
   the module ONE READING FOR EVERY STATE ([Nk], over the module's
   types of numbers, of sets and of sets of pairs): a number is a value
   of OCaml that holds no identifier. Of a term ([arith_kinds_term_reads]):
   a simple; the arithmetic of two integers of any kind; the complement
   of one integer of any kind. Defined here; no landed reading has the
   arithmetic of the naked integers.

   THE PREMISES.
   - THE LAW: the readings follow the states ([readings_follow],
     SimplifyStatesSpec.v).
   - THE TWO CLAIMS OF TEXT OF A VALUE at every state
     ([value_text_claims], SimplifyValueTextsStatesSpec.v): [DA.denv] and
     [DE.typing_env] answer the fields of the texts.
   - THE NUMBERS AND THEIR SETS, at every state ([arith_kind_numbers],
     [arith_kind_sets]), and the two functions of lists ([lists],
     SimplifyContractsSpec.v): claims of the module's declared functions
     of numbers, in the form of the landed groups [numbers] and [sets]
     at the width of the kind of the model. A function of numbers reads
     no table.
   - THE MAKERS ([arith_kind_makers]): claims of the declared calls that
     make a term, a type or a simple, each from the states with [ok]
     that hold its inputs, read at the state after; and of the four
     that make a term or a result, which are pure at every state.
   - THE TWO COMPARISONS that the set of the possible results calls
     ([arith_kind_compares]): pure at every state; 0 only on equal
     values.
   - WHAT IS HELD ([arith_kind_held]): the numbers of a set held and the
     pairs of a set of pairs held are held; the kind of the results of
     the module is held.
   - THE PROVER ([arith_kind_prover]), in THE SHAPE OF A CLAIM ON A
     PROVER THROUGH THE MEET ([through_meet_claim]): from every state
     with [ok] that holds its inputs, where it returns, its answer read
     at the state after is COVERED by what the model's prover answers
     ([kind_prover]) at the inputs read at the state before: where it
     answers a set, every number that the model's answer allows is read
     from a number of the set; where it answers Invalid, the model's
     answer allows none ([numbers_covered]). NOTHING IS ASKED OF AN
     ANSWER [Need_meet].
   - THE KINDS, equalities of no state: [K_Standard_int_or_float_to_kind]
     gives the kind of that name ([result_kind_is]); and, of each
     instance, its two declared kinds are its constructors.
   - THE START CONDITION ([arith_kind_start]), of the state [s0]: the
     typing environment of the text of the accumulator reads as [tenv];
     the two arguments and their two types read; the term reads as [d]
     at the later states that hold it; the machine width that
     [DE.machine_width] answers after [s0] is the 64-bit one; the
     numbers of a set that the prover answers after [s0] fit and read
     in the range of the kind; and the nest of [DA.add_variable].
   - THE MODEL'S PREMISES of FlambdaModelIntArithKindsSpec.v, beside:
     [tenv] fits ([typing_env_fits]: the alias type of an argument fits
     it); the two arguments are typed in [tenv] at their two types
     ([argument_typed]), which are well formed inputs and of the kind of
     the module.
   NO CLAIM THAT A CALL KEEPS THE STATES IS TAKEN: the calls of the
   walk are calls of the list of record. NOT ASSUMED: a claim on
   [Rebuilt_expr.create_apply_cont] or [Rebuilt_expr.create_switch].

   WHAT IS NOT SAID: the tagged immediates (SimplifyIntArithTaggedSpec.v
   and its restatements); the shifts and the comparisons; the [Let]
   (see THE BINDING); a 32-bit target; a run out of fuel or that
   raises.

   The proofs are in SimplifyBinaryIntArithKindsCorrectProofs.v. This
   file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.env.Downwards_acc.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Reg_width_const Simple Simplified_named
  Simplify_primitive_result Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec FlambdaProvers FlambdaProversSpec FlambdaTypingEnvSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec.
From SimplifyPortAgainstModel Require Export FlambdaModelIntArithKindsSpec
  SimplifyContractsSpec SimplifyUnaryKindsContractsSpec
  FlambdaPortIntArithTableKindsSpec SimplifyStatesSpec SimplifyTextCallsSpec
  SimplifyStateLawsMachineSpec SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyReachedSpec.
Import ListNotations.

Local Open Scope Z_scope.

Module SBP := SimplifyPort.Simplify_binary_primitive.
Module NAI := SimplifyPort.decl.Number_adjuncts.
Module TS := SimplifyPort.decl.Target_system.
Module SN := SimplifyPort.decl.Simplified_named.

(* ======================================================================== *)
(* 1. The reading of a term                                                 *)
(* ======================================================================== *)

(* A primitive of the compiler reads as the model's: the arithmetic of two
   integers of any kind, and the complement of one, on simples that
   read. *)
Definition arith_kinds_prim_reads (R : readings) (prim : P.t) (d : named)
    : Prop :=
  match prim with
  | P.Binary (P.Int_arith_ k op) a1 a2 =>
    exists m1 m2 : simple,
      simple_reads R a1 m1 /\ simple_reads R a2 m2
      /\ d
         = FlambdaModel.Prim
             (FlambdaPrimitiveModel.Binary
                (FlambdaPrimitiveModel.Int_arith (standard_int_of_compiler k)
                   (int_arith_op_of_port op)))
             [m1; m2]
  | P.Unary (P.Int_arith k P.Not) a =>
    exists m : simple,
      simple_reads R a m /\ d = complement_at (standard_int_of_compiler k) m
  | _ => False
  end.

(* A simplified term reads as the model's: a simple, or a primitive that
   reads. The debugging information is not read. *)
Definition arith_kinds_term_reads (R : readings)
    (t : SN.simplified_named) (d : named) : Prop :=
  match t with
  | SN.Simple v =>
    exists m : simple, simple_reads R v m /\ d = FlambdaModel.Simple m
  | SN.Prim prim _ => arith_kinds_prim_reads R prim d
  | SN.Set_of_closures _ _ | SN.Rec_info _ => False
  end.

(* A term that Simplify is given reads as the model's, in the same
   way. *)
Definition arith_kinds_named_reads (R : readings) (term : Named.t)
    (d : named) : Prop :=
  match term with
  | SimplifyPort.decl.Flambda.Simple v =>
    exists m : simple, simple_reads R v m /\ d = FlambdaModel.Simple m
  | SimplifyPort.decl.Flambda.Prim prim _ => arith_kinds_prim_reads R prim d
  | SimplifyPort.decl.Flambda.Set_of_closures _ _
  | SimplifyPort.decl.Flambda.Static_consts _
  | SimplifyPort.decl.Flambda.Rec_info _ =>
    False
  end.

(* ======================================================================== *)
(* 2. The declared calls of a module of integers                            *)
(* ======================================================================== *)

(* What the text calls of the module [I] of [Int_ops_for_binary_arith]
   ([I.Num] and its sets, the prover, the type and the term of numbers,
   the two declared kinds) and the type that its [unknown] answers. The
   types are those of three codes: of the numbers, of their sets, of the
   sets of their pairs. *)
Record arith_kind_ops (cn cs cp : dcode) : Type := {
  ko_zero : TS.Machine_width.t -> M (dEl cn);
  ko_one : TS.Machine_width.t -> M (dEl cn);
  ko_minus_one : TS.Machine_width.t -> M (dEl cn);
  ko_equal : dEl cn -> dEl cn -> M bool;
  ko_compare : dEl cn -> dEl cn -> M int;
  ko_add : dEl cn -> dEl cn -> M (dEl cn);
  ko_sub : dEl cn -> dEl cn -> M (dEl cn);
  ko_mul : dEl cn -> dEl cn -> M (dEl cn);
  ko_and : dEl cn -> dEl cn -> M (dEl cn);
  ko_or : dEl cn -> dEl cn -> M (dEl cn);
  ko_xor : dEl cn -> dEl cn -> M (dEl cn);
  ko_div : dEl cn -> dEl cn -> M (option (dEl cn));
  ko_mod : dEl cn -> dEl cn -> M (option (dEl cn));
  ko_udiv : dEl cn -> dEl cn -> M (option (dEl cn));
  ko_umod : dEl cn -> dEl cn -> M (option (dEl cn));
  ko_fold : forall A : Type, (dEl cn -> A -> M A) -> dEl cs -> A -> M A;
  ko_pair_fold :
    forall A : Type, (dEl cn * dEl cn -> A -> M A) -> dEl cp -> A -> M A;
  ko_cross_product : dEl cs -> dEl cs -> M (dEl cp);
  ko_of_list : list (dEl cn) -> M (dEl cs);
  ko_get_singleton : dEl cs -> M (option (dEl cn));
  ko_to_const : dEl cn -> M SimplifyPort.decl.Reg_width_const.t;
  ko_these : dEl cs -> M T.t;
  ko_term : dEl cn -> M Named.t;
  ko_prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs));
  ko_kind : K.Standard_int_or_float.t;
  ko_int_kind : K.Standard_int.t;
  ko_any : T.t
}.

Arguments ko_zero {cn cs cp} _ _.
Arguments ko_one {cn cs cp} _ _.
Arguments ko_minus_one {cn cs cp} _ _.
Arguments ko_equal {cn cs cp} _ _ _.
Arguments ko_compare {cn cs cp} _ _ _.
Arguments ko_add {cn cs cp} _ _ _.
Arguments ko_sub {cn cs cp} _ _ _.
Arguments ko_mul {cn cs cp} _ _ _.
Arguments ko_and {cn cs cp} _ _ _.
Arguments ko_or {cn cs cp} _ _ _.
Arguments ko_xor {cn cs cp} _ _ _.
Arguments ko_div {cn cs cp} _ _ _.
Arguments ko_mod {cn cs cp} _ _ _.
Arguments ko_udiv {cn cs cp} _ _ _.
Arguments ko_umod {cn cs cp} _ _ _.
Arguments ko_fold {cn cs cp} _ {A} _ _ _.
Arguments ko_pair_fold {cn cs cp} _ {A} _ _ _.
Arguments ko_cross_product {cn cs cp} _ _ _.
Arguments ko_of_list {cn cs cp} _ _.
Arguments ko_get_singleton {cn cs cp} _ _.
Arguments ko_to_const {cn cs cp} _ _.
Arguments ko_these {cn cs cp} _ _.
Arguments ko_term {cn cs cp} _ _.
Arguments ko_prover {cn cs cp} _ _ _.
Arguments ko_kind {cn cs cp} _.
Arguments ko_int_kind {cn cs cp} _.
Arguments ko_any {cn cs cp} _.

(* ======================================================================== *)
(* 3. The claims                                                            *)
(* ======================================================================== *)

Section Claims.

  Context {cn cs cp : dcode} (o : arith_kind_ops cn cs cp).

  (* The reading of the numbers of the module, of every state. *)
  Context (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp)).

  (* The width of the kind of the model. *)
  Context (w : Z).

  (* A function that answers a number, on two numbers that fit and read
     in range: the number answered fits and reads as the model's
     result. *)
  Definition sound_at (f : dEl cn -> dEl cn -> M (dEl cn))
      (op : P.binary_int_arith_op) : Prop :=
    forall a b : dEl cn,
      n_fits Nk a -> n_fits Nk b ->
      in_range w (n_value Nk a) = true ->
      in_range w (n_value Nk b) = true ->
      if_returns (f a b)
        (fun c =>
           n_fits Nk c
           /\ eval_int_arith w (int_arith_op_of_port op) (n_value Nk a)
                (n_value Nk b)
              = Some (n_value Nk c)).

  (* A function that may answer no number, on two such numbers: a number
     answered fits and reads as the model's result. *)
  Definition some_sound_at (f : dEl cn -> dEl cn -> M (option (dEl cn)))
      (op : P.binary_int_arith_op) : Prop :=
    forall a b : dEl cn,
      n_fits Nk a -> n_fits Nk b ->
      in_range w (n_value Nk a) = true ->
      in_range w (n_value Nk b) = true ->
      if_returns (f a b)
        (fun answer =>
           forall c : dEl cn,
             answer = Some c ->
             n_fits Nk c
             /\ eval_int_arith w (int_arith_op_of_port op) (n_value Nk a)
                  (n_value Nk b)
                = Some (n_value Nk c)).

  (* The same: where no number is answered, the model has no result. *)
  Definition none_at (f : dEl cn -> dEl cn -> M (option (dEl cn)))
      (op : P.binary_int_arith_op) : Prop :=
    forall a b : dEl cn,
      n_fits Nk a -> n_fits Nk b ->
      in_range w (n_value Nk a) = true ->
      in_range w (n_value Nk b) = true ->
      if_returns (f a b)
        (fun answer =>
           answer = None ->
           eval_int_arith w (int_arith_op_of_port op) (n_value Nk a)
             (n_value Nk b)
           = None).

  (* THE NUMBERS, at every state: the landed group [numbers]
     (SimplifyContractsSpec.v) over the module's functions, at the
     width [w]. ASSUMED. Read: simplify/number_adjuncts.ml, the module
     of the kind (its [Num] at 201 to 229 and the functions of its
     numbers' module of numbers/: one_bit_fewer.ml,
     numeric_types.ml); the model: its decision D14. *)
  Record arith_kind_numbers : Prop := {
    kn_zero :
      constant_reads_as (n_value Nk) (n_fits Nk)
        (ko_zero o TS.Machine_width.mk_Sixty_four) 0;
    kn_one :
      constant_reads_as (n_value Nk) (n_fits Nk)
        (ko_one o TS.Machine_width.mk_Sixty_four) 1;
    kn_minus_one :
      constant_reads_as (n_value Nk) (n_fits Nk)
        (ko_minus_one o TS.Machine_width.mk_Sixty_four) (-1);
    kn_equal : tests_equality (n_value Nk) (n_fits Nk) (ko_equal o);
    kn_compare :
      forall a b : dEl cn,
        pure_if_returns (ko_compare o a b)
          (fun c => c = 0 -> n_value Nk a = n_value Nk b);
    kn_add : sound_at (ko_add o) P.Add;
    kn_sub : sound_at (ko_sub o) P.Sub;
    kn_mul : sound_at (ko_mul o) P.Mul;
    kn_and : sound_at (ko_and o) P.And;
    kn_or : sound_at (ko_or o) P.Or;
    kn_xor : sound_at (ko_xor o) P.Xor;
    kn_div : some_sound_at (ko_div o) (P.Div Scalar.Signedness.Signed);
    kn_mod : some_sound_at (ko_mod o) (P.Mod Scalar.Signedness.Signed);
    kn_udiv : some_sound_at (ko_udiv o) (P.Div Scalar.Signedness.Unsigned);
    kn_umod : some_sound_at (ko_umod o) (P.Mod Scalar.Signedness.Unsigned);
    kn_div_none : none_at (ko_div o) (P.Div Scalar.Signedness.Signed);
    kn_mod_none : none_at (ko_mod o) (P.Mod Scalar.Signedness.Signed);
    kn_udiv_none : none_at (ko_udiv o) (P.Div Scalar.Signedness.Unsigned);
    kn_umod_none : none_at (ko_umod o) (P.Mod Scalar.Signedness.Unsigned)
  }.

  (* THE SETS, at every state: the landed group [sets] over the
     module's sets, with the product said both ways (its pairs are those
     of the two sets, and no other). ASSUMED. Read: stdlib/set.ml 385 to 388;
     algorithms/container_types.ml 268 to 270 and 316 to 319. *)
  Record arith_kind_sets : Prop := {
    ks_fold :
      forall (A : Type) (f : dEl cn -> A -> M A) (s : dEl cs) (init : A)
        (n : nat) (st : ocaml_state),
        run (ko_fold o f s init) n st
        = run (fold_of_list f (n_contents Nk s) init) n st;
    ks_pair_fold :
      forall (A : Type) (f : dEl cn * dEl cn -> A -> M A) (s : dEl cp)
        (init : A) (n : nat) (st : ocaml_state),
        run (ko_pair_fold o f s init) n st
        = run (fold_of_list f (n_pair_contents Nk s) init) n st;
    ks_cross_product :
      forall s1 s2 : dEl cs,
        if_returns (ko_cross_product o s1 s2)
          (fun pairs =>
             forall c1 c2 : dEl cn,
               In (c1, c2) (n_pair_contents Nk pairs)
               <-> In c1 (n_contents Nk s1) /\ In c2 (n_contents Nk s2));
    ks_of_list :
      forall l : list (dEl cn),
        if_returns (ko_of_list o l)
          (fun s =>
             (forall c : dEl cn,
                In c l ->
                exists c' : dEl cn,
                  In c' (n_contents Nk s) /\ n_value Nk c' = n_value Nk c)
             /\ (forall c' : dEl cn,
                   In c' (n_contents Nk s) ->
                   exists c : dEl cn,
                     In c l /\ n_value Nk c = n_value Nk c'
                     /\ (n_fits Nk c -> n_fits Nk c')));
    ks_get_singleton :
      forall s : dEl cs,
        if_returns (ko_get_singleton o s)
          (fun answer =>
             match answer with
             | Some c => n_contents Nk s = [c]
             | None => forall c : dEl cn, n_contents Nk s <> [c]
             end)
  }.

  Context (St : states) (Rs : ocaml_state -> readings) (km : standard_int).

  (* THE MAKERS, each from the states with [ok] that hold its inputs,
     read at the state after. ASSUMED. Read: simplify/number_adjuncts.ml
     (the module of the kind: [term_unboxed], [these_unboxed],
     [Num.to_const]); term_basics/simple.ml 52 to 53;
     identifiers/reg_width_const.ml; kinds/flambda_kind.ml
     ([Standard_int.to_kind]); types/grammar/type_grammar.ml
     ([alias_type_of]); terms/flambda.ml ([Named.create_simple],
     [create_prim]); terms/flambda_primitive.ml 2698 to 2760
     ([compare]); simplify/simplify_primitive_result.ml 27 to 39. *)
  Record arith_kind_makers : Prop := {
    (* The term of a number that fits is the term of a simple, held at
       the state after, that reads as the constant of the kind of that
       number. *)
    km_term :
      forall i : dEl cn,
        if_returns_ok St i (ko_term o i)
          (fun _ t s' =>
             n_fits Nk i ->
             exists v : Simple.t,
               t = SimplifyPort.decl.Flambda.Simple v
               /\ held St s' v
               /\ simple_reads (Rs s') v
                    (FlambdaModel.Const (const_of_int km (n_value Nk i))));
    (* The simple of the constant of a number that fits reads as the
       constant of the kind of that number. *)
    km_const :
      forall i : dEl cn,
        if_returns_ok St i
          (bind (ko_to_const o i) (fun c => Simple.const c))
          (fun _ v s' =>
             n_fits Nk i ->
             simple_reads (Rs s') v
               (FlambdaModel.Const (const_of_int km (n_value Nk i))));
    (* The type of a set reads as the type of the numbers of its
       contents, at the kind. *)
    km_these :
      forall s : dEl cs,
        if_returns_ok St s (ko_these o s)
          (fun _ ty s' =>
             type_reads (Rs s') ty
               (these_of_kind km (map (n_value Nk) (n_contents Nk s))));
    (* The type that [unknown] answers reads, at every state with [ok],
       as the type of every number of the kind. *)
    km_any :
      forall s : ocaml_state,
        ok St s -> type_reads (Rs s) (ko_any o) (any_of_kind km);
    (* [K.Standard_int.to_kind] gives the kind of that name. *)
    km_to_kind :
      forall sk : K.Standard_int.t,
        if_returns_ok St sk (K.Standard_int.to_kind sk)
          (fun _ kd _ =>
             kind_of_compiler kd
             = kind_of_standard_int (standard_int_of_compiler sk));
    (* The simple of the integer 0, at the 64-bit width and at the kind
       of the integers of the kind, reads as the constant 0 of the
       kind. *)
    km_zero :
      forall (mw : TS.Machine_width.t) (kd : K.t),
        if_returns_ok St (mw, kd) (Simple.const_int_of_kind mw kd 0)
          (fun _ v s' =>
             mw = TS.Machine_width.mk_Sixty_four ->
             kind_of_compiler kd = kind_of_standard_int km ->
             simple_reads (Rs s') v (FlambdaModel.Const (const_of_int km 0)));
    (* The alias type of a simple reads as the model's alias type of
       what the simple reads as, at the kind. *)
    km_alias :
      forall (kd : K.t) (v : Simple.t),
        if_returns_ok St (kd, v) (T.alias_type_of kd v)
          (fun _ ty s' =>
             forall m : simple,
               simple_reads (Rs s') v m ->
               type_reads (Rs s') ty
                 (alias_type_of (kind_of_compiler kd) m));
    (* THE FOUR THAT FOLLOW ARE PURE: of every state, they never raise
       and leave the state as it was. [Named.create_simple] and
       [Named.create_prim] return the term of the simple or of the
       primitive with the debugging information. *)
    km_create_simple :
      forall v : Simple.t,
        pure_if_returns (Named.create_simple v)
          (fun t => t = SimplifyPort.decl.Flambda.Simple v);
    km_create_prim :
      forall (prim : P.t) (dbg : SimplifyPort.decl.Debuginfo.t),
        pure_if_returns (Named.create_prim prim dbg)
          (fun t => t = SimplifyPort.decl.Flambda.Prim prim dbg);
    (* [SPR.create]: a result that is not Invalid, with the term given,
       the flag given and the accumulator given. *)
    km_create :
      forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
        pure_if_returns (SPR.create term try_reify dacc)
          (fun r =>
             match r with
             | SN.Simplified simplified =>
               SPR.dacc simplified = dacc
               /\ SPR.try_reify simplified = try_reify
               /\ match SPR.simplified_named simplified with
                  | SimplifyPort.decl.Or_invalid.Ok sn =>
                    is_the_term term (SN.named sn)
                  | SimplifyPort.decl.Or_invalid.Invalid => False
                  end
             | SN.Rewritten _ => False
             end);
    (* [SPR.create_invalid]: a result that is Invalid. *)
    km_create_invalid :
      forall dacc : DA.t,
        pure_if_returns (SPR.create_invalid dacc)
          (fun r =>
             match r with
             | SN.Simplified simplified =>
               SPR.simplified_named simplified
               = SimplifyPort.decl.Or_invalid.Invalid
             | SN.Rewritten _ => False
             end)
  }.

  (* THE TWO COMPARISONS that the set of the possible results calls,
     at every state: each never raises, leaves the state as it was, and
     answers 0 only on two equal values. ASSUMED. Read:
     term_basics/simple.ml ([compare], of the identifiers);
     terms/flambda_primitive.ml 2698 to 2760. *)
  Record arith_kind_compares : Prop := {
    kc_simple :
      forall a b : Simple.t,
        pure_if_returns (Simple.compare a b) (fun c => c = 0 -> a = b);
    kc_prim :
      forall p1 p2 : P.t,
        pure_if_returns (P.compare p1 p2) (fun c => c = 0 -> p1 = p2)
  }.

  (* WHAT IS HELD, laws of the states of record: the numbers of a set
     held and the pairs of a set of pairs held are held (the landed law
     that the elements of a set are its contents, [g_contents_by_elements]
     of SimplifyStateLawsMachineSpec.v, at the tagged immediates, with
     the elements a call of the list); and the kind of the results of
     the module, a value that holds no identifier, at every state with
     [ok]. ASSUMED. *)
  Record arith_kind_held : Prop := {
    kh_contents :
      forall (s : ocaml_state) (nums : dEl cs) (c : dEl cn),
        ok St s -> held St s nums -> In c (n_contents Nk nums) -> held St s c;
    kh_pair_contents :
      forall (s : ocaml_state) (pairs : dEl cp) (c1 c2 : dEl cn),
        ok St s -> held St s pairs ->
        In (c1, c2) (n_pair_contents Nk pairs) -> held St s (c1, c2);
    kh_kind :
      forall s : ocaml_state,
        ok St s -> held St s (SBP.K_Standard_int_or_float_to_kind (ko_kind o))
  }.

  (* WHAT AN ANSWER OF THE PROVER IS COVERED BY: where it is a set, every
     number of the width that the model's answer allows is read from a
     number of the set; where it is Invalid, the model's answer allows
     none. Nothing is asked of [Need_meet]. *)
  Definition numbers_covered
      (answer_m : option (Meet_shortcut.t (list Z)))
      (answer : T.meet_shortcut (dEl cs)) : Prop :=
    match answer with
    | T.Known_result nums =>
      forall i : Z,
        possible_of_answer w answer_m i ->
        exists c : dEl cn, In c (n_contents Nk nums) /\ n_value Nk c = i
    | T.Invalid => forall i : Z, ~ possible_of_answer w answer_m i
    | T.Need_meet => True
    end.

End Claims.

Arguments sound_at {cn cs cp} Nk w f op.
Arguments some_sound_at {cn cs cp} Nk w f op.
Arguments none_at {cn cs cp} Nk w f op.
Arguments arith_kind_numbers {cn cs cp} o Nk w.
Arguments arith_kind_sets {cn cs cp} o Nk.
Arguments arith_kind_makers {cn cs cp} o Nk St Rs km.
Arguments arith_kind_compares : clear implicits.
Arguments arith_kind_held {cn cs cp} o Nk St.
Arguments numbers_covered {cn cs cp} Nk w answer_m answer.

(* THE SHAPE OF A CLAIM ON A PROVER THROUGH THE MEET, one for every such
   call: from every state with [ok] that holds the input [x], where the
   call returns, for every input of the model that [x] reads as at the
   state before, the answer is covered, at the state after, by what the
   model's prover answers there. [input_reads] and [covered] are the
   claim's own; [model] is the model's prover. *)
Definition through_meet_claim (St : states) (Rs : ocaml_state -> readings)
    {X A Xm Am : Type} {CX : dcoded X} (call : X -> M A)
    (model : Xm -> Am) (input_reads : readings -> X -> Xm -> Prop)
    (covered : readings -> Am -> A -> Prop) : Prop :=
  forall x : X,
    if_returns_ok St x (call x)
      (fun s a s' =>
         forall xm : Xm,
           input_reads (Rs s) x xm -> covered (Rs s') (model xm) a).

(* The inputs of a prover of numbers read: the environment and the type,
   which is a well formed input. *)
Definition prover_input_reads (R : readings) (x : T.Typing_env.t * T.t)
    (xm : Typing_env.t * flambda_type) : Prop :=
  env_reads R (fst x) (fst xm)
  /\ type_reads R (snd x) (snd xm)
  /\ well_formed_input (fst xm) (snd xm).

(* THE CLAIM OF THE PROVER OF THE MODULE, in that shape, at the model's
   prover of the kind. ASSUMED. Read: simplify/number_adjuncts.ml (the
   module's [unboxed_prover]); types/provers.ml ([meet_naked_immediates],
   [meet_naked_number]). *)
Definition arith_kind_prover {cn cs cp : dcode} (o : arith_kind_ops cn cs cp)
    (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp)) (St : states)
    (Rs : ocaml_state -> readings) (km : standard_int) : Prop :=
  through_meet_claim St Rs
    (fun x : T.Typing_env.t * T.t => ko_prover o (fst x) (snd x))
    (fun xm : Typing_env.t * flambda_type =>
       kind_prover km (fst xm) (snd xm))
    prover_input_reads
    (fun _ answer_m answer =>
       numbers_covered Nk (int_width km) answer_m answer).

(* [K_Standard_int_or_float_to_kind] gives the kind of that name. An
   equality of no state. ASSUMED. Read: kinds/flambda_kind.ml 1327 to
   1337. *)
Definition result_kind_is : Prop :=
  forall k : K.Standard_int_or_float.t,
    kind_of_compiler (SBP.K_Standard_int_or_float_to_kind k)
    = kind_of_int_or_float k.

(* ======================================================================== *)
(* 4. The start condition and the conclusion                                *)
(* ======================================================================== *)

(* THE TYPES THAT THE FUNCTION MAY GIVE THE VARIABLE, as the theorem of
   the binding takes them: of the kind, fitting [tenv], with their free
   variables in scope, and had by every value of [d]. *)
Definition arith_type_ok (tenv : Typing_env.t) (d : named)
    (kind_m : flambda_kind) (ty_m : flambda_type) : Prop :=
  FlambdaTypeGrammar.kind ty_m = kind_m
  /\ type_fits tenv ty_m
  /\ (forall y : variable,
        In y (free_variables ty_m) -> in_scope_in_terms tenv y)
  /\ runs_typed tenv d ty_m.

(* THE NEST OF [DA.add_variable]: from every state with [ok] after [s0]
   that holds the accumulator, the variable and a type, where the call
   returns and the type reads, at the state of the call, as a type that
   [arith_type_ok] admits, [Q] holds of the state of the call, the
   accumulator answered and the state after. *)
Definition add_variable_gives (St : states) (Rs : ocaml_state -> readings)
    (dacc : DA.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (kind_m : flambda_kind) (Q : ocaml_state -> DA.t -> ocaml_state -> Prop)
    (s0 : ocaml_state) : Prop :=
  forall ty : T.t,
    later_ok St s0 (dacc, x, ty) (DA.add_variable dacc x ty)
      (fun s dacc' s' =>
         forall ty_m : flambda_type,
           type_reads (Rs s) ty ty_m -> arith_type_ok tenv d kind_m ty_m ->
           Q s dacc' s').

(* THE START CONDITION, of the state [s0] of the call of the text. *)
Definition arith_kind_start {cn cs cp : dcode} (o : arith_kind_ops cn cs cp)
    (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp)) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : DA.t) (term : Named.t) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (d : named) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (km : standard_int) (Q : ocaml_state -> DA.t -> ocaml_state -> Prop)
    (s0 : ocaml_state) : Prop :=
  env_reads (Rs s0) (accumulator_typing_env (Xs s0) dacc) tenv
  /\ simple_reads (Rs s0) arg1 arg1_m
  /\ type_reads (Rs s0) arg1_ty ty1_m
  /\ simple_reads (Rs s0) arg2 arg2_m
  /\ type_reads (Rs s0) arg2_ty ty2_m
  /\ (forall s : ocaml_state,
        ok St s -> stays St s0 s -> held St s term ->
        arith_kinds_named_reads (Rs s) term d)
  /\ (let denv :=
        SimplifyPort.env.Downwards_acc.denv (da_text (Xs s0) dacc) in
      later_ok St s0 denv (DE.machine_width denv)
        (fun _ mw _ => mw = TS.Machine_width.mk_Sixty_four))
  /\ (forall (te : T.Typing_env.t) (ty : T.t),
        later_ok St s0 (te, ty) (ko_prover o te ty)
          (fun _ answer _ =>
             forall nums : dEl cs,
               answer = T.Known_result nums ->
               forall c : dEl cn,
                 In c (n_contents Nk nums) ->
                 n_fits Nk c
                 /\ in_range (int_width km) (n_value Nk c) = true))
  /\ add_variable_gives St Rs dacc x tenv d (kind_of_standard_int km) Q s0.

(* WHAT THE STATEMENT CONCLUDES OF A RESULT [r] AT THE STATE [s'], from
   the state [s0]. *)
Definition arith_kind_result (St : states) (Rs : ocaml_state -> readings)
    (tenv : Typing_env.t) (d : named)
    (Q : ocaml_state -> DA.t -> ocaml_state -> Prop) (s0 : ocaml_state)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | SN.Rewritten _ => False
  | SN.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      SPR.try_reify simplified = false
      /\ (exists d' : named,
            arith_kinds_term_reads (Rs s') (SN.named sn) d'
            /\ runs_as tenv d d')
      /\ exists s1 s1' : ocaml_state,
           stays St s0 s1 /\ Q s1 (SPR.dacc simplified) s1'
           /\ stays St s1' s'
    end
  end.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* THE STATEMENT OF ONE MODULE: its declared calls [o], the reading [Nk]
   of its numbers, the model's kind [km], and the instance [simplify] of
   [Binary_arith_like] at it. [d] is the model's arithmetic at [km] on
   what the two arguments read as. *)
Definition binary_int_arith_kind_correct {cn cs cp : dcode}
    (o : arith_kind_ops cn cs cp) (km : standard_int)
    (simplify :
       P.binary_int_arith_op -> DA.t -> Named.t ->
       SimplifyPort.decl.Debuginfo.t -> Simple.t -> T.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Nk : gnum_readings (dEl cn) (dEl cs) (dEl cp)),
    readings_follow (record_states starts) Rs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    arith_kind_numbers o Nk (int_width km) ->
    arith_kind_sets o Nk -> lists ->
    arith_kind_makers o Nk (record_states starts) Rs km ->
    arith_kind_compares ->
    arith_kind_held o Nk (record_states starts) ->
    arith_kind_prover o Nk (record_states starts) Rs km ->
    result_kind_is ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (dbg : SimplifyPort.decl.Debuginfo.t) (arg1 : Simple.t)
      (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Binary
             (FlambdaPrimitiveModel.Int_arith km (int_arith_op_of_port op)))
          [arg1_m; arg2_m]
      in
      typing_env_fits tenv ->
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      well_formed_input tenv ty1_m ->
      well_formed_input tenv ty2_m ->
      FlambdaTypeGrammar.kind ty1_m = kind_of_standard_int km ->
      FlambdaTypeGrammar.kind ty2_m = kind_of_standard_int km ->
      if_returns_okp (record_states starts)
        (arith_kind_start o Nk (record_states starts) Rs Xs dacc term arg1
           arg1_ty arg2 arg2_ty x tenv d arg1_m ty1_m arg2_m ty2_m km Q)
        (op, dacc, term, dbg, arg1, arg1_ty, arg2, arg2_ty, x)
        (simplify op dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun s0 r s' =>
           arith_kind_result (record_states starts) Rs tenv d Q s0 r s').

(* ======================================================================== *)
(* 6. The six instances                                                     *)
(* ======================================================================== *)

(* The declared calls of each module, by their names in decl/, at the
   codes of its types of numbers, of sets and of sets of pairs. *)
Definition num_code_naked_immediates : dcode :=
  dcode_of NAI.For_naked_immediates.Num.t.
Definition set_code_naked_immediates : dcode :=
  dcode_of NAI.For_naked_immediates.Num.Set_.t.
Definition pair_code_naked_immediates : dcode :=
  dcode_of NAI.For_naked_immediates.Num.Pair.Set_.t.

Definition ops_naked_immediates :
    arith_kind_ops num_code_naked_immediates set_code_naked_immediates
      pair_code_naked_immediates :=
  @Build_arith_kind_ops num_code_naked_immediates set_code_naked_immediates
    pair_code_naked_immediates
    (* ko_zero *) NAI.For_naked_immediates.Num.zero
    (* ko_one *) NAI.For_naked_immediates.Num.one
    (* ko_minus_one *) NAI.For_naked_immediates.Num.minus_one
    (* ko_equal *) NAI.For_naked_immediates.Num.equal
    (* ko_compare *) NAI.For_naked_immediates.Num.compare
    (* ko_add *) NAI.For_naked_immediates.Num.add
    (* ko_sub *) NAI.For_naked_immediates.Num.sub
    (* ko_mul *) NAI.For_naked_immediates.Num.mul
    (* ko_and *) NAI.For_naked_immediates.Num.and_
    (* ko_or *) NAI.For_naked_immediates.Num.or_
    (* ko_xor *) NAI.For_naked_immediates.Num.xor
    (* ko_div *) NAI.For_naked_immediates.Num.div
    (* ko_mod *) NAI.For_naked_immediates.Num.mod_
    (* ko_udiv *) NAI.For_naked_immediates.Num.unsigned_div
    (* ko_umod *) NAI.For_naked_immediates.Num.unsigned_mod
    (* ko_fold *) (@NAI.For_naked_immediates.Num.Set_.fold)
    (* ko_pair_fold *) (@NAI.For_naked_immediates.Num.Pair.Set_.fold)
    (* ko_cross_product *) NAI.For_naked_immediates.Num.cross_product
    (* ko_of_list *) NAI.For_naked_immediates.Num.Set_.of_list
    (* ko_get_singleton *) NAI.For_naked_immediates.Num.Set_.get_singleton
    (* ko_to_const *) NAI.For_naked_immediates.Num.to_const
    (* ko_these *) NAI.For_naked_immediates.these_unboxed
    (* ko_term *) NAI.For_naked_immediates.term_unboxed
    (* ko_prover *) NAI.For_naked_immediates.unboxed_prover
    (* ko_kind *) NAI.For_naked_immediates.standard_int_or_float_kind
    (* ko_int_kind *) NAI.For_naked_immediates.standard_int_kind
    (* ko_any *) T.any_naked_immediate.

Definition num_code_int8s : dcode :=
  dcode_of NAI.For_int8s.Num.t.
Definition set_code_int8s : dcode :=
  dcode_of NAI.For_int8s.Num.Set_.t.
Definition pair_code_int8s : dcode :=
  dcode_of NAI.For_int8s.Num.Pair.Set_.t.

Definition ops_int8s :
    arith_kind_ops num_code_int8s set_code_int8s pair_code_int8s :=
  @Build_arith_kind_ops num_code_int8s set_code_int8s pair_code_int8s
    (* ko_zero *) NAI.For_int8s.Num.zero
    (* ko_one *) NAI.For_int8s.Num.one
    (* ko_minus_one *) NAI.For_int8s.Num.minus_one
    (* ko_equal *) NAI.For_int8s.Num.equal
    (* ko_compare *) NAI.For_int8s.Num.compare
    (* ko_add *) NAI.For_int8s.Num.add
    (* ko_sub *) NAI.For_int8s.Num.sub
    (* ko_mul *) NAI.For_int8s.Num.mul
    (* ko_and *) NAI.For_int8s.Num.and_
    (* ko_or *) NAI.For_int8s.Num.or_
    (* ko_xor *) NAI.For_int8s.Num.xor
    (* ko_div *) NAI.For_int8s.Num.div
    (* ko_mod *) NAI.For_int8s.Num.mod_
    (* ko_udiv *) NAI.For_int8s.Num.unsigned_div
    (* ko_umod *) NAI.For_int8s.Num.unsigned_mod
    (* ko_fold *) (@NAI.For_int8s.Num.Set_.fold)
    (* ko_pair_fold *) (@NAI.For_int8s.Num.Pair.Set_.fold)
    (* ko_cross_product *) NAI.For_int8s.Num.cross_product
    (* ko_of_list *) NAI.For_int8s.Num.Set_.of_list
    (* ko_get_singleton *) NAI.For_int8s.Num.Set_.get_singleton
    (* ko_to_const *) NAI.For_int8s.Num.to_const
    (* ko_these *) NAI.For_int8s.these_unboxed
    (* ko_term *) NAI.For_int8s.term_unboxed
    (* ko_prover *) NAI.For_int8s.unboxed_prover
    (* ko_kind *) NAI.For_int8s.standard_int_or_float_kind
    (* ko_int_kind *) NAI.For_int8s.standard_int_kind
    (* ko_any *) T.any_naked_int8.

Definition num_code_int16s : dcode :=
  dcode_of NAI.For_int16s.Num.t.
Definition set_code_int16s : dcode :=
  dcode_of NAI.For_int16s.Num.Set_.t.
Definition pair_code_int16s : dcode :=
  dcode_of NAI.For_int16s.Num.Pair.Set_.t.

Definition ops_int16s :
    arith_kind_ops num_code_int16s set_code_int16s pair_code_int16s :=
  @Build_arith_kind_ops num_code_int16s set_code_int16s pair_code_int16s
    (* ko_zero *) NAI.For_int16s.Num.zero
    (* ko_one *) NAI.For_int16s.Num.one
    (* ko_minus_one *) NAI.For_int16s.Num.minus_one
    (* ko_equal *) NAI.For_int16s.Num.equal
    (* ko_compare *) NAI.For_int16s.Num.compare
    (* ko_add *) NAI.For_int16s.Num.add
    (* ko_sub *) NAI.For_int16s.Num.sub
    (* ko_mul *) NAI.For_int16s.Num.mul
    (* ko_and *) NAI.For_int16s.Num.and_
    (* ko_or *) NAI.For_int16s.Num.or_
    (* ko_xor *) NAI.For_int16s.Num.xor
    (* ko_div *) NAI.For_int16s.Num.div
    (* ko_mod *) NAI.For_int16s.Num.mod_
    (* ko_udiv *) NAI.For_int16s.Num.unsigned_div
    (* ko_umod *) NAI.For_int16s.Num.unsigned_mod
    (* ko_fold *) (@NAI.For_int16s.Num.Set_.fold)
    (* ko_pair_fold *) (@NAI.For_int16s.Num.Pair.Set_.fold)
    (* ko_cross_product *) NAI.For_int16s.Num.cross_product
    (* ko_of_list *) NAI.For_int16s.Num.Set_.of_list
    (* ko_get_singleton *) NAI.For_int16s.Num.Set_.get_singleton
    (* ko_to_const *) NAI.For_int16s.Num.to_const
    (* ko_these *) NAI.For_int16s.these_unboxed
    (* ko_term *) NAI.For_int16s.term_unboxed
    (* ko_prover *) NAI.For_int16s.unboxed_prover
    (* ko_kind *) NAI.For_int16s.standard_int_or_float_kind
    (* ko_int_kind *) NAI.For_int16s.standard_int_kind
    (* ko_any *) T.any_naked_int16.

Definition num_code_int32s : dcode :=
  dcode_of NAI.For_int32s.Num.t.
Definition set_code_int32s : dcode :=
  dcode_of NAI.For_int32s.Num.Set_.t.
Definition pair_code_int32s : dcode :=
  dcode_of NAI.For_int32s.Num.Pair.Set_.t.

Definition ops_int32s :
    arith_kind_ops num_code_int32s set_code_int32s pair_code_int32s :=
  @Build_arith_kind_ops num_code_int32s set_code_int32s pair_code_int32s
    (* ko_zero *) NAI.For_int32s.Num.zero
    (* ko_one *) NAI.For_int32s.Num.one
    (* ko_minus_one *) NAI.For_int32s.Num.minus_one
    (* ko_equal *) NAI.For_int32s.Num.equal
    (* ko_compare *) NAI.For_int32s.Num.compare
    (* ko_add *) NAI.For_int32s.Num.add
    (* ko_sub *) NAI.For_int32s.Num.sub
    (* ko_mul *) NAI.For_int32s.Num.mul
    (* ko_and *) NAI.For_int32s.Num.and_
    (* ko_or *) NAI.For_int32s.Num.or_
    (* ko_xor *) NAI.For_int32s.Num.xor
    (* ko_div *) NAI.For_int32s.Num.div
    (* ko_mod *) NAI.For_int32s.Num.mod_
    (* ko_udiv *) NAI.For_int32s.Num.unsigned_div
    (* ko_umod *) NAI.For_int32s.Num.unsigned_mod
    (* ko_fold *) (@NAI.For_int32s.Num.Set_.fold)
    (* ko_pair_fold *) (@NAI.For_int32s.Num.Pair.Set_.fold)
    (* ko_cross_product *) NAI.For_int32s.Num.cross_product
    (* ko_of_list *) NAI.For_int32s.Num.Set_.of_list
    (* ko_get_singleton *) NAI.For_int32s.Num.Set_.get_singleton
    (* ko_to_const *) NAI.For_int32s.Num.to_const
    (* ko_these *) NAI.For_int32s.these_unboxed
    (* ko_term *) NAI.For_int32s.term_unboxed
    (* ko_prover *) NAI.For_int32s.unboxed_prover
    (* ko_kind *) NAI.For_int32s.standard_int_or_float_kind
    (* ko_int_kind *) NAI.For_int32s.standard_int_kind
    (* ko_any *) T.any_naked_int32.

Definition num_code_int64s : dcode :=
  dcode_of NAI.For_int64s.Num.t.
Definition set_code_int64s : dcode :=
  dcode_of NAI.For_int64s.Num.Set_.t.
Definition pair_code_int64s : dcode :=
  dcode_of NAI.For_int64s.Num.Pair.Set_.t.

Definition ops_int64s :
    arith_kind_ops num_code_int64s set_code_int64s pair_code_int64s :=
  @Build_arith_kind_ops num_code_int64s set_code_int64s pair_code_int64s
    (* ko_zero *) NAI.For_int64s.Num.zero
    (* ko_one *) NAI.For_int64s.Num.one
    (* ko_minus_one *) NAI.For_int64s.Num.minus_one
    (* ko_equal *) NAI.For_int64s.Num.equal
    (* ko_compare *) NAI.For_int64s.Num.compare
    (* ko_add *) NAI.For_int64s.Num.add
    (* ko_sub *) NAI.For_int64s.Num.sub
    (* ko_mul *) NAI.For_int64s.Num.mul
    (* ko_and *) NAI.For_int64s.Num.and_
    (* ko_or *) NAI.For_int64s.Num.or_
    (* ko_xor *) NAI.For_int64s.Num.xor
    (* ko_div *) NAI.For_int64s.Num.div
    (* ko_mod *) NAI.For_int64s.Num.mod_
    (* ko_udiv *) NAI.For_int64s.Num.unsigned_div
    (* ko_umod *) NAI.For_int64s.Num.unsigned_mod
    (* ko_fold *) (@NAI.For_int64s.Num.Set_.fold)
    (* ko_pair_fold *) (@NAI.For_int64s.Num.Pair.Set_.fold)
    (* ko_cross_product *) NAI.For_int64s.Num.cross_product
    (* ko_of_list *) NAI.For_int64s.Num.Set_.of_list
    (* ko_get_singleton *) NAI.For_int64s.Num.Set_.get_singleton
    (* ko_to_const *) NAI.For_int64s.Num.to_const
    (* ko_these *) NAI.For_int64s.these_unboxed
    (* ko_term *) NAI.For_int64s.term_unboxed
    (* ko_prover *) NAI.For_int64s.unboxed_prover
    (* ko_kind *) NAI.For_int64s.standard_int_or_float_kind
    (* ko_int_kind *) NAI.For_int64s.standard_int_kind
    (* ko_any *) T.any_naked_int64.

Definition num_code_nativeints : dcode :=
  dcode_of NAI.For_nativeints.Num.t.
Definition set_code_nativeints : dcode :=
  dcode_of NAI.For_nativeints.Num.Set_.t.
Definition pair_code_nativeints : dcode :=
  dcode_of NAI.For_nativeints.Num.Pair.Set_.t.

Definition ops_nativeints :
    arith_kind_ops num_code_nativeints set_code_nativeints
      pair_code_nativeints :=
  @Build_arith_kind_ops num_code_nativeints set_code_nativeints
    pair_code_nativeints
    (* ko_zero *) NAI.For_nativeints.Num.zero
    (* ko_one *) NAI.For_nativeints.Num.one
    (* ko_minus_one *) NAI.For_nativeints.Num.minus_one
    (* ko_equal *) NAI.For_nativeints.Num.equal
    (* ko_compare *) NAI.For_nativeints.Num.compare
    (* ko_add *) NAI.For_nativeints.Num.add
    (* ko_sub *) NAI.For_nativeints.Num.sub
    (* ko_mul *) NAI.For_nativeints.Num.mul
    (* ko_and *) NAI.For_nativeints.Num.and_
    (* ko_or *) NAI.For_nativeints.Num.or_
    (* ko_xor *) NAI.For_nativeints.Num.xor
    (* ko_div *) NAI.For_nativeints.Num.div
    (* ko_mod *) NAI.For_nativeints.Num.mod_
    (* ko_udiv *) NAI.For_nativeints.Num.unsigned_div
    (* ko_umod *) NAI.For_nativeints.Num.unsigned_mod
    (* ko_fold *) (@NAI.For_nativeints.Num.Set_.fold)
    (* ko_pair_fold *) (@NAI.For_nativeints.Num.Pair.Set_.fold)
    (* ko_cross_product *) NAI.For_nativeints.Num.cross_product
    (* ko_of_list *) NAI.For_nativeints.Num.Set_.of_list
    (* ko_get_singleton *) NAI.For_nativeints.Num.Set_.get_singleton
    (* ko_to_const *) NAI.For_nativeints.Num.to_const
    (* ko_these *) NAI.For_nativeints.these_unboxed
    (* ko_term *) NAI.For_nativeints.term_unboxed
    (* ko_prover *) NAI.For_nativeints.unboxed_prover
    (* ko_kind *) NAI.For_nativeints.standard_int_or_float_kind
    (* ko_int_kind *) NAI.For_nativeints.standard_int_kind
    (* ko_any *) T.any_naked_nativeint.

(* THE SIX STATEMENTS. Each takes the two landed equalities that give the
   module's two declared kinds (the field of [kind_contracts],
   SimplifyUnaryKindsContractsSpec.v, for the first), then the statement
   of the module at the model's kind of that name. *)
Definition binary_int_arith_naked_immediate_correct_statement : Prop :=
  NAI.For_naked_immediates.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_immediate ->
  NAI.For_naked_immediates.standard_int_kind
  = K.Standard_int.Naked_immediate ->
  binary_int_arith_kind_correct ops_naked_immediates Standard_naked_immediate
    SBP.Binary_int_arith_naked_immediate.simplify.

Definition binary_int_arith_int8_correct_statement : Prop :=
  NAI.For_int8s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int8 ->
  NAI.For_int8s.standard_int_kind = K.Standard_int.Naked_int8 ->
  binary_int_arith_kind_correct ops_int8s Standard_naked_int8
    SBP.Binary_int_arith_int8.simplify.

Definition binary_int_arith_int16_correct_statement : Prop :=
  NAI.For_int16s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int16 ->
  NAI.For_int16s.standard_int_kind = K.Standard_int.Naked_int16 ->
  binary_int_arith_kind_correct ops_int16s Standard_naked_int16
    SBP.Binary_int_arith_int16.simplify.

Definition binary_int_arith_int32_correct_statement : Prop :=
  NAI.For_int32s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int32 ->
  NAI.For_int32s.standard_int_kind = K.Standard_int.Naked_int32 ->
  binary_int_arith_kind_correct ops_int32s Standard_naked_int32
    SBP.Binary_int_arith_int32.simplify.

Definition binary_int_arith_int64_correct_statement : Prop :=
  NAI.For_int64s.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_int64 ->
  NAI.For_int64s.standard_int_kind = K.Standard_int.Naked_int64 ->
  binary_int_arith_kind_correct ops_int64s Standard_naked_int64
    SBP.Binary_int_arith_int64.simplify.

Definition binary_int_arith_nativeint_correct_statement : Prop :=
  NAI.For_nativeints.standard_int_or_float_kind
  = K.Standard_int_or_float.Naked_nativeint ->
  NAI.For_nativeints.standard_int_kind = K.Standard_int.Naked_nativeint ->
  binary_int_arith_kind_correct ops_nativeints Standard_naked_nativeint
    SBP.Binary_int_arith_nativeint.simplify.
