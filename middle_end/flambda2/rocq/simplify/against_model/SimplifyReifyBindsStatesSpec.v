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

(* CR mshinwell: reify_with_tests writes out the call of T.reify with the
   two functions that lifting/Reification.v gives it (lines 296 to 299),
   which that file has from
   middle_end/flambda2/simplify/lifting/reification.ml, lines 165 to 172.
   This original file has the MIT header of the files written for these
   proofs; the transcription rule gives that donor's LGPL
   2.1/linking-exception notice. Are additional donor credits needed for
   this definition? *)

(* The theorem here, [try_to_reify_binds_states], is about [try_to_reify]
   (lifting/Reification.v, lines 281 to 333), which may replace the
   defining expression of a [Let] by a simple. It states [try_to_reify_binds]
   (SimplifyReifyBindsSpec.v) in the form of the states, at the states of
   record; the proof is in SimplifyReifyBindsStatesProofs.v. README.md
   explains the terms reading, contract, states of record, held, over a
   machine and nest of premises on calls.

   From a state of record that holds the accumulator, the bound variable
   and the kind and that satisfies [reify_binds_start], if the text
   returns, [reified_binds] (SimplifyReifyBindsSpec.v) holds of the pair
   returned. At each state, [Rs], [Vs] and [Xs] give the readings of
   simples, types and typing environments, of variables and of
   expressions. [tnm] and [tc] are views of the tables of names and of
   constants of a state, and [nmr] and [cr] give readings of their entries.

   The theorem assumes the contracts [reification_ok] and
   [reify_text_claims] (below), [name_kind_claims], [equation_claims] and
   [value_text_claims], and the laws [state_laws], [reify_text_held] and
   [reading_follows] of [Vs], all unproved. Of the model, it assumes that
   [x_m] is in scope in the terms of [tenv1] and [typing_env_fits] of
   [tenv1]. The companion [try_to_reify_keeps_states] assumes no contract.
   Each premise has an instance at [port_machine], proved equivalent to it.
   [reify_with_tests] writes out lines 296 to 299 of lifting/Reification.v
   (simplify/lifting/reification.ml, lines 165 to 172). *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.lifting.Reification.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Int_ids Name Name_mode
  Option Or_invalid Simple Simplified_named Symbol_projection Target_system
  Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export FlambdaModelTagsSpec
  SimplifyReifyBindsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsSpec
  SimplifyExprStateLawsSpec SimplifyStateLawsMachineSpec
  SimplifyMachineReadingsSpec SimplifyValueTextsMachineSpec
  SimplifyValueTextsStatesSpec SimplifyNameKindMachineSpec
  SimplifyNameKindStatesSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyReifyBindsMachineSpec.
From SimplifyAgainstModel Require SimplifyExprRewriteReadingsSpec.
Import ListNotations.

(* The description that the table of constants gives an identifier. *)
Abbreviation const_descr := Simplify.decl.Int_ids.Const.Descr.t.

(* ======================================================================== *)
(* 1. The call of [T.reify], and the reading of what it answers             *)
(* ======================================================================== *)

(* The call of [T.reify] that [try_to_reify] makes, with two functions on
   the environment [denv]: whether a variable is defined at toplevel in
   [denv], and whether [denv] has a symbol projection for it. The list of
   record has it as one call ([text_calls_lifting]). *)
Definition reify_with_tests (denv : DE.t) (te : T.Typing_env.t) (ty : T.t)
    : M T.reification_result :=
  T.reify te
    (fun var => DE.is_defined_at_toplevel denv var)
    (fun var =>
       bind (DE.find_symbol_projection denv var)
         (fun found => Simplify.decl.Option.is_some found))
    te ty.

(* The simple [v] that a call answered, from the state [s] to the state
   [s'], has the reading [s_m]: either [s] holds [v] and [v] has the reading
   [s_m] there, or the table of constants of [s'] gives [v] a description
   that [cr] relates to a constant [c], and [s_m] is [Const c]. *)
Definition reified_reads (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop) (s s' : ocaml_state)
    (v : Simple.t) (s_m : simple) : Prop :=
  (held St s v /\ simple_reads (Rs s) v s_m)
  \/ exists (d : const_descr) (c : const),
       SimplifyStatesSpec.lookup tc s' v = Some d /\ cr d c /\ s_m = Const c.

(* The case of an answer of [T.reify], one for each constructor, as the
   forms over a machine take an answer apart. *)
Definition answer_case (answer : T.reification_result)
    : answer_shape Simple.t :=
  match answer with
  | T.Cannot_reify => shape_cannot
  | T.Lift _ => shape_lift
  | T.Simple s => shape_simple s
  | T.Invalid_ => shape_invalid
  end.

(* ======================================================================== *)
(* 2. The bound variable                                                    *)
(* ======================================================================== *)

(* From every state with [ok] that comes after [s0] and holds [x], if
   [Bound_var.var x] returns a variable, [Vs] gives it the reading [x_m] at
   the state after. *)
Definition bound_variable_var_reads (St : states)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (x : Simplify.decl.Bound_var.t) (x_m : variable)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (Simplify.decl.Bound_var.var x)
    (fun _ v s' => Vs s' v = x_m).

(* [gbound_variable_var_reads] at the machine of the text. *)
Definition port_bound_variable_var_reads (St : states)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (x : Simplify.decl.Bound_var.t) (x_m : variable)
    (s0 : ocaml_state) : Prop :=
  gbound_variable_var_reads opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Variable_.t)
    Simplify.decl.Bound_var.var Vs x x_m s0.

(* ======================================================================== *)
(* 3. The premises on what the calls return: the two nests                  *)
(* ======================================================================== *)

(* Premises on the calls [T.kind ty], [T.alias_type_of] of [s] at that
   kind and [Name.var v], the first asked after [s0] and each other after
   the end of the call before, and then [equation_keeps_calls]
   (SimplifyEquationClaimsPortSpec.v) on the equation that gives that name
   the alias type. [te0] is the typing environment of the accumulator. *)
Definition alias_equation_keeps_calls (St : states)
    (Rs : ocaml_state -> readings) (te0 : T.Typing_env.t)
    (v : Simplify.decl.Variable_.t) (ty : T.t) (s : Simple.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 ty (T.kind ty)
    (fun _ k s1 =>
       later_ok St s1 (k, s) (T.alias_type_of k s)
         (fun _ alias s2 =>
            later_ok St s2 v (Simplify.decl.Name.var v)
              (fun _ nm s3 => equation_keeps_calls St Rs te0 nm alias s3))).

(* What the nest asks after [T.reify] has answered, from the states that
   come after [s0], the state where that call ended. For an answer
   [Simple s], it asks [alias_equation_keeps_calls] where [Simple.equal] of
   [s] and the simple of [v] answers false. *)
Definition answer_binds_calls (St : states) (Rs : ocaml_state -> readings)
    (te0 : T.Typing_env.t) (mode : Simplify.decl.Name_mode.t)
    (v : Simplify.decl.Variable_.t) (ty : T.t) (allow_lifting : bool)
    (answer : T.reification_result) (s0 : ocaml_state) : Prop :=
  match answer with
  | T.Cannot_reify => True
  (* CR-someday mshinwell: This arm leaves out the runs in which [T.reify]
     answers [Lift], the name mode is normal and lifting is allowed: there
     the text lifts a constant, and the model does not say what a lifted
     constant is. *)
  | T.Lift _ =>
    later_ok St s0 mode (Simplify.decl.Name_mode.is_normal mode)
      (fun _ normal _ => normal && allow_lifting = false)
  | T.Simple s =>
    later_ok St s0 v (Simplify.decl.Simple.var v)
      (fun _ sv s1 =>
         later_ok St s1 (s, sv) (Simplify.decl.Simple.equal s sv)
           (fun _ same s2 =>
              same = false ->
              alias_equation_keeps_calls St Rs te0 v ty s s2))
  | T.Invalid_ => True
  end.

(* What the nest asks of the call of [T.Typing_env.find] on [te] and [nm],
   from the state [s] of the call to the state [s'] after. If [te] has the
   reading [tenv1] at [s], [nm] has there, through the view of the names,
   the reading [Name_var x_m], and [Typing_env.mem] finds that name in
   [tenv1], then the model's [find] gives the name a type at the kind
   [kind_of kind], and the answer [ty] has that type as a reading at [s'].
   The nest asks it at this call site, at every fuel and from every
   eligible state. The compiler's find is in types/env/typing_env.ml,
   lines 408 to 478, and the model's is [find], which calls
   [find_with_binding_time_and_mode'] (FlambdaTypingEnv.v). If a name from
   another unit is absent locally but present in the resolver's map, the
   compiler returns its type unchanged, even for another requested kind or a
   bottom environment. *)
Definition found_type_reads (Rs : ocaml_state -> readings) {ND : Type}
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind)
    (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (kind : K.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state) (ty : T.t)
    (s' : ocaml_state) : Prop :=
  env_reads (Rs s) te tenv1 ->
  reads_at tnm nmr s nm (Name_var x_m) ->
  Typing_env.mem None tenv1 (Name_var x_m) = true ->
  exists t : flambda_type,
    Typing_env.find tenv1 (Name_var x_m) (Some (kind_of kind)) = Some t
    /\ type_reads (Rs s') ty t.

(* The nest of the theorem: premises on the declared calls of
   [try_to_reify], in the order of the text, the first asked after [s0],
   the state of the call of the text, and each other after the end of the
   call before. At the call of the find it also asks [found_type_reads].
   The last call before the split on the answer is [reify_with_tests], and
   [answer_binds_calls] takes the
   typing environment that the text of the accumulator has at [sa], the
   state of the first call. *)
Definition reify_binds_calls (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (Simplify.decl.Bound_var.name_mode x)
    (fun sa mode s1 =>
     later_ok St s1 x (Simplify.decl.Bound_var.var x)
       (fun _ v s2 =>
        later_ok St s2 dacc (DA.denv dacc)
          (fun _ denv s3 =>
           later_ok St s3 v (Simplify.decl.Name.var v)
             (fun _ nm s4 =>
              later_ok St s4 denv (DE.typing_env denv)
                (fun _ te s5 =>
                 later_ok St s5 (te, nm, Some kind)
                   (T.Typing_env.find te nm (Some kind))
                   (fun sc ty s6 =>
                    found_type_reads Rs tnm nmr kind_of te nm kind tenv1 x_m
                      sc ty s6
                    /\ later_ok St s6 denv (DE.typing_env denv)
                         (fun _ te' s7 =>
                          later_ok St s7 (denv, te', ty)
                            (reify_with_tests denv te' ty)
                            (fun _ answer s8 =>
                               answer_binds_calls St Rs
                                 (accumulator_typing_env (Xs sa) dacc) mode
                                 v ty allow_lifting answer s8)))))))).

(* The nest of the companion: the calls of [reify_binds_calls] up to
   [T.reify], with no reading; where the answer is [Lift],
   [Name_mode.is_normal] of the name mode and the flag [allow_lifting] are
   not both true. *)
Definition reify_does_not_lift_calls (St : states) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (Simplify.decl.Bound_var.name_mode x)
    (fun _ mode s1 =>
     later_ok St s1 x (Simplify.decl.Bound_var.var x)
       (fun _ v s2 =>
        later_ok St s2 dacc (DA.denv dacc)
          (fun _ denv s3 =>
           later_ok St s3 v (Simplify.decl.Name.var v)
             (fun _ nm s4 =>
              later_ok St s4 denv (DE.typing_env denv)
                (fun _ te s5 =>
                 later_ok St s5 (te, nm, Some kind)
                   (T.Typing_env.find te nm (Some kind))
                   (fun _ ty s6 =>
                    later_ok St s6 denv (DE.typing_env denv)
                      (fun _ te' s7 =>
                       later_ok St s7 (denv, te', ty)
                         (reify_with_tests denv te' ty)
                         (fun _ answer s8 =>
                            match answer with
                            (* CR-someday mshinwell: This arm leaves out
                               the runs that lift a constant, in which the
                               text calls [create_static_const] and
                               [lift]. *)
                            | T.Lift _ =>
                              later_ok St s8 mode
                                (Simplify.decl.Name_mode.is_normal mode)
                                (fun _ normal _ =>
                                   normal && allow_lifting = false)
                            | _ => True
                            end)))))))).

(* [greify_binds_calls] and [greify_does_not_lift_calls]
   (SimplifyReifyBindsMachineSpec.v) at the machine of the text, the codes
   of the declared types and the readings of each state. *)
Definition port_reify_binds_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind)
    (dacc : DA.t) (x : Simplify.decl.Bound_var.t) (kind : K.t)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s0 : ocaml_state) : Prop :=
  greify_binds_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of Simplify.decl.Name_mode.t)
    (fun s => port_readings (Rs s)) ND tnm nmr kind_of
    (fun s d => accumulator_typing_env (Xs s) d) answer_case
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal Simplify.decl.Simple.var
    Simplify.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation dacc x kind allow_lifting tenv1 x_m s0.

Definition port_reify_does_not_lift_calls (St : states) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  greify_does_not_lift_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of Simplify.decl.Name_mode.t) answer_case
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal dacc x kind allow_lifting s0.

(* The instances at the machine of the text are equivalent to the
   definitions above. *)
Definition port_bound_variable_reads_iff_statement : Prop :=
  forall (St : states)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (x : Simplify.decl.Bound_var.t) (x_m : variable) (s0 : ocaml_state),
    port_bound_variable_var_reads St Vs x x_m s0
    <-> bound_variable_var_reads St Vs x x_m s0.

Definition port_reify_binds_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ND : Type)
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s0 : ocaml_state),
    port_reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind
      allow_lifting tenv1 x_m s0
    <-> reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind allow_lifting
          tenv1 x_m s0.

Definition port_does_not_lift_calls_iff_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    port_reify_does_not_lift_calls St dacc x kind allow_lifting s0
    <-> reify_does_not_lift_calls St dacc x kind allow_lifting s0.

(* The start condition, at the state [s] where the text is called: the
   typing environment that the text of the accumulator has at [s] has the
   reading [tenv1] there, which asks no call to return;
   [bound_variable_var_reads] holds; and so does the nest
   [reify_binds_calls]. *)
Definition reify_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv1
  /\ bound_variable_var_reads St Vs x x_m s
  /\ reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind allow_lifting
       tenv1 x_m s.

(* [greify_binds_start] at the machine of the text. *)
Definition port_reify_binds_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state) : Prop :=
  greify_binds_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of Simplify.decl.Name_mode.t)
    (fun st => port_readings (Rs st)) ND tnm nmr kind_of
    (fun st d => accumulator_typing_env (Xs st) d) answer_case
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal Simplify.decl.Simple.var
    Simplify.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation Vs dacc x kind allow_lifting tenv1 x_m s.

Definition port_reify_binds_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ND : Type)
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state),
    port_reify_binds_start St Rs Xs tnm nmr Vs kind_of dacc x kind
      allow_lifting tenv1 x_m s
    <-> reify_binds_start St Rs Xs tnm nmr Vs kind_of dacc x kind
          allow_lifting tenv1 x_m s.

(* [accumulator_typing_env X dacc] takes the text of [dacc] ([da_text X]),
   its environment, the text of that environment ([de_text X]) and the
   typing environment of that text. *)
Definition accumulator_typing_env_is_statement : Prop :=
  forall (X : expr_readings) (dacc : DA.t),
    accumulator_typing_env X dacc
    = Simplify.env.Downwards_env.typing_env
        (de_text X (Simplify.env.Downwards_acc.denv (da_text X dacc))).

(* ======================================================================== *)
(* 4. The groups                                                            *)
(* ======================================================================== *)

(* Contracts on six declared calls of the text, each asked from the states
   with [ok] that hold the arguments of the call. Those on [Name.var] and
   [T.kind] are in [name_kind_claims] (SimplifyNameKindStatesSpec.v), and
   the one on [T.Typing_env.add_equation] is in [equation_claims]
   (SimplifyEquationClaimsPortSpec.v); what the theorem asks of the find
   is [found_type_reads]. *)
Record reification_ok (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop) : Prop := {
  (* If [te] and [ty] have the readings [tenv] and [t] at the state of the
     call, and [t] and the types of [tenv] are well formed: for an answer
     [Simple v], some reading of [v] by [reified_reads] is found in [tenv]
     at the normal name mode, has the kind of [t], and in each valuation
     that satisfies [tenv] strictly evaluates to every value of [t]; for an
     answer Invalid, no value has the type [t] in such a valuation. The
     compiler may answer a name with a coercion (types/reify.ml, lines 251
     to 261; types/env/aliases.ml, lines 848 to 853 and 886 to 887;
     identifiers/int_ids.ml, lines 814 to 825), which a simple of the model
     does not have. *)
  reify_ok :
    forall (denv : DE.t) (te : T.Typing_env.t) (ty : T.t)
      (tenv : Typing_env.t) (t : flambda_type),
      if_returns_ok St (denv, te, ty) (reify_with_tests denv te ty)
        (fun s answer s' =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty t ->
           well_formed_input tenv t ->
           (forall v : Simple.t,
              answer = T.Simple v ->
              exists s_m : simple,
                reified_reads St Rs tc cr s s' v s_m
                /\ Typing_env.mem_simple (Some Name_mode.normal) tenv s_m
                   = true
                /\ simple_of_kind tenv s_m (FlambdaTypeGrammar.kind t)
                /\ only_value_of tenv t s_m)
           /\ (answer = T.Invalid_ -> no_value_of tenv t));
  (* [Simple.var] of [v] answers a simple whose reading at the state after
     is [Var] of the reading that [Vs] gives [v] at the state of the call.
     Its evidence is at [simple_of_variable] of [reification]. *)
  simple_of_variable_ok :
    forall v : Simplify.decl.Variable_.t,
      if_returns_ok St v (Simplify.decl.Simple.var v)
        (fun s sv s' => simple_reads (Rs s') sv (Var (Vs s v)));
  (* [Simple.equal] of a simple and itself answers true. The compiler
     compares identifiers (identifiers/int_ids.ml, lines 720 to 721 and 784
     to 787), which are integers (the same file, line 29;
     algorithms/table_by_int_id.ml, lines 17 to 20; utils/numbers.ml, lines
     17 to 30; utils/identifiable.ml, lines 266 to 268). *)
  simple_equal_self_ok :
    forall s : Simple.t,
      if_returns_ok St s (Simplify.decl.Simple.equal s s)
        (fun _ e _ => e = true);
  (* If [s] has the reading [s_m] at the state of the call,
     [T.alias_type_of k s] answers a type whose reading at the state after
     is the model's alias type of [s_m] at the kind [kind_of k]. Its
     evidence is at [alias_type_reads] of [reification]. *)
  alias_type_ok :
    forall (k : K.t) (s : Simple.t) (s_m : simple),
      if_returns_ok St (k, s) (T.alias_type_of k s)
        (fun st ty s' =>
           simple_reads (Rs st) s s_m ->
           type_reads (Rs s') ty (alias_type_of (kind_of k) s_m));
  (* [Named.create_simple] answers the term of the simple given
     (terms/flambda.ml, line 1398). Its evidence is at [simple_created] of
     [reification]. *)
  create_simple_ok :
    forall s : Simple.t,
      if_returns_ok St s (Named.create_simple s)
        (fun _ named _ => named = Simplify.decl.Flambda.Simple s);
  (* For a simple or a primitive, [Simplified_named.create] answers a
     record with the same term, the primitive with its debugging
     information (simplify/simplified_named.ml, lines 38 to 61). Its
     evidence is at [term_of_created] of [reification]. *)
  term_of_created_ok :
    forall (machine_width : Simplify.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns_ok St (machine_width, term)
        (Simplify.decl.Simplified_named.create machine_width term)
        (fun _ sn _ =>
           is_the_term term (Simplify.decl.Simplified_named.named sn))
}.

(* [greification_ok] at the machine of the text. *)
Definition port_reification_ok (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop) : Prop :=
  greification_ok opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result) (dcode_of Named.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Simplified_named.t)
    (fun s => port_readings (Rs s)) Vs kind_of tc cr T.Simple T.Invalid_
    Simplify.decl.Flambda.Simple
    (fun term sn =>
       is_the_term term (Simplify.decl.Simplified_named.named sn))
    reify_with_tests Simplify.decl.Simple.var
    Simplify.decl.Simple.equal T.alias_type_of Named.create_simple
    Simplify.decl.Simplified_named.create.

Definition port_reification_ok_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop),
    port_reification_ok St Rs Vs kind_of tc cr
    <-> reification_ok St Rs Vs kind_of tc cr.

(* [answer_case] gives each constructor its own case: the case
   [shape_simple v] is that of the answer [T.Simple v] alone, and so on for
   the other three. *)
Definition answer_case_ties_statement : Prop :=
  (forall (a : T.reification_result) (v : Simple.t),
     answer_case a = shape_simple v <-> a = T.Simple v)
  /\ (forall a : T.reification_result,
        answer_case a = shape_invalid <-> a = T.Invalid_)
  /\ (forall a : T.reification_result,
        answer_case a = shape_cannot <-> a = T.Cannot_reify)
  /\ (forall a : T.reification_result,
        answer_case a = shape_lift <-> exists l, a = T.Lift l).

(* Two claims of text at a reading of expressions [X], each of a declared
   call and its text, from the group [reification]
   (SimplifyReifyContractsSpec.v). With [value_text_claims]
   (SimplifyValueTextsStatesSpec.v), the theorem takes them in place of
   that group. *)
Record reify_text_claims (X : expr_readings) : Prop := {
  (* The declared [add_equation_on_variable] runs as its text,
     env/Downwards_env.v, lines 957 to 964. Its evidence is at
     [text_de_add_equation_on_variable] of [reification]. *)
  reify_text_add_equation_on_variable :
    forall (denv : Simplify.decl.Downwards_env.t)
      (v : Simplify.decl.Variable_.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text
        (Simplify.decl.Downwards_env.add_equation_on_variable denv v ty)
        (de_text X)
        (Simplify.env.Downwards_env.add_equation_on_variable
           (de_text X denv) v ty);
  (* The declared [with_denv] runs as its text, env/Downwards_acc.v, lines
     240 to 241. Its evidence is at [text_da_with_denv] of
     [reification]. *)
  reify_text_with_denv :
    forall (dacc : DA.t) (denv : Simplify.decl.Downwards_env.t),
      runs_as_text (Simplify.decl.Downwards_acc.with_denv dacc denv)
        (da_text X)
        (Simplify.env.Downwards_acc.with_denv (da_text X dacc) denv)
}.

(* [greify_text_claims] at the machine of the text, with the readings of
   expressions of each state. *)
Definition port_reify_text_claims (Xs : ocaml_state -> expr_readings)
    : Prop :=
  greify_text_claims port_machine (fun s => da_text (Xs s))
    (fun s => de_text (Xs s))
    Simplify.decl.Downwards_env.add_equation_on_variable
    Simplify.env.Downwards_env.add_equation_on_variable
    Simplify.decl.Downwards_acc.with_denv
    Simplify.env.Downwards_acc.with_denv.

Definition port_reify_text_claims_iff_statement : Prop :=
  forall Xs : ocaml_state -> expr_readings,
    port_reify_text_claims Xs
    <-> forall s : ocaml_state, reify_text_claims (Xs s).

(* The group [reification] gives the two claims. *)
Definition reification_gives_text_claims_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    SimplifyReifyContractsSpec.reification R X name_of var_of kind_of ->
    reify_text_claims X.

(* Two laws of [text_held_laws] (SimplifyExprStateLawsSpec.v): at a state
   with [ok], the text that [Xs] gives of an accumulator, or of an
   environment, that the state holds is held. *)
Record reify_text_held (St : states) (Xs : ocaml_state -> expr_readings)
    : Prop := {
  (* [da_text_held] of [text_held_laws]. *)
  reify_da_text_held : reading_held St (fun s => da_text (Xs s));
  (* [de_text_held] of [text_held_laws]. *)
  reify_de_text_held : reading_held St (fun s => de_text (Xs s))
}.

(* [greify_text_held] at the machine of the text. *)
Definition port_reify_text_held (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  greify_text_held opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of DE.t) (dcode_of Simplify.env.Downwards_env.t)
    (fun s => da_text (Xs s)) (fun s => de_text (Xs s)).

Definition port_reify_text_held_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_reify_text_held St Xs <-> reify_text_held St Xs.

(* The group [text_held_laws] gives [reify_text_held]. *)
Definition text_held_laws_give_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> SimplifyExprRewriteReadingsSpec.rewrite_readings),
    text_held_laws St Xs Ws -> reify_text_held St Xs.

(* ======================================================================== *)
(* 5. The equality against the simple of a variable                         *)
(* ======================================================================== *)

(* Under [state_laws] and the claim that [Simple.equal] of a simple and
   itself answers true: from a state with [ok] that holds two simples with
   the readings [s_m] and [Var x_m], if [Simple.equal] answers false, [s_m]
   is not [Var x_m]. The proof uses the laws [vars_by_table] and
   [names_one_law] of [state_laws]. *)
Definition equal_false_not_the_variable_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (alias_of : K.t -> Simple.t -> M T.t),
    state_laws St Rs tc cr tn nr alias_of ->
    (forall s : Simple.t,
       if_returns_ok St s (Simplify.decl.Simple.equal s s)
         (fun _ e _ => e = true)) ->
    forall (s sv : Simple.t) (s_m : simple) (x_m : variable),
      if_returns_ok St (s, sv) (Simplify.decl.Simple.equal s sv)
        (fun st e _ =>
           simple_reads (Rs st) s s_m ->
           simple_reads (Rs st) sv (Var x_m) ->
           e = false -> s_m <> Var x_m).

(* ======================================================================== *)
(* 6. The statement                                                         *)
(* ======================================================================== *)

(* From every state of record that holds the accumulator, the bound
   variable and the kind and that satisfies [reify_binds_start], if
   [try_to_reify] returns, [reified_binds] holds of the pair returned, with
   the readings of the state after. *)
Definition try_to_reify_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    reify_text_held (record_states starts) Xs ->
    reading_follows (record_states starts) Vs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, reify_text_claims (Xs s)) ->
    reification_ok (record_states starts) Rs Vs kind_of tc cr ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (dacc : DA.t) (dbg : Simplify.decl.Debuginfo.t)
      (term : Simplify.decl.Simplified_named.t)
      (x : Simplify.decl.Bound_var.t) (kind_c : K.t)
      (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable),
      in_scope_in_terms tenv1 x_m ->
      typing_env_fits tenv1 ->
      if_returns_okp (record_states starts)
        (fun s =>
           reify_binds_start (record_states starts) Rs Xs tnm nmr Vs kind_of
             dacc x kind_c allow_lifting tenv1 x_m s)
        (dacc, x, kind_c)
        (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind_c
           allow_lifting)
        (fun _ out s' =>
           reified_binds (Rs s') (Xs s') x_m tenv1 term dacc out).

(* The whole premise of the theorem at the machine of the text:
   [greify_binds_premise] (SimplifyReifyBindsMachineSpec.v), which holds
   the laws, the contracts, the two conditions on [tenv1], and that the
   state of the call has [ok], holds the inputs and satisfies the start
   condition. *)
Definition port_reify_binds_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    {N : Type} (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (dacc : DA.t) (x : Simplify.decl.Bound_var.t) (kind : K.t)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s : ocaml_state) : Prop :=
  greify_binds_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result) (dcode_of Named.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Simplified_named.t)
    (dcode_of Simplify.decl.Name_mode.t) (dcode_of Num.t)
    (dcode_of Num.Set_.t) (dcode_of Num.Pair.Set_.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t) const_descr N ND
    (fun st => port_readings (Rs st)) (fun st => port_num_readings (Rs st))
    tc cr tn nr tnm nmr Vs kind_of (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) answer_case T.Simple
    T.Invalid_ Simplify.decl.Flambda.Simple
    (fun term sn =>
       is_the_term term (Simplify.decl.Simplified_named.named sn))
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal Simplify.decl.Simple.var
    Simplify.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation Named.create_simple
    Simplify.decl.Simplified_named.create Num.Set_.elements
    Num.Pair.Set_.elements
    Simplify.decl.Downwards_env.add_equation_on_variable
    Simplify.env.Downwards_env.add_equation_on_variable
    Simplify.decl.Downwards_acc.with_denv
    Simplify.env.Downwards_acc.with_denv dacc x kind allow_lifting tenv1
    x_m s.

(* The theorem with [port_reify_binds_premise] as its one premise. *)
Definition try_to_reify_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (dacc : DA.t) (dbg : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (x : Simplify.decl.Bound_var.t) (kind_c : K.t)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (n : nat) (s : ocaml_state),
    port_reify_binds_premise (record_states starts) Rs Xs tnm nmr Vs kind_of
      tc cr tn nr dacc x kind_c allow_lifting tenv1 x_m s ->
    wp
      (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun out s' => reified_binds (Rs s') (Xs s') x_m tenv1 term dacc out)
      any_exn n s.

(* The two statements are equivalent. *)
Definition reify_machine_statement_iff_statement : Prop :=
  try_to_reify_binds_machine_statement
  <-> try_to_reify_binds_states_statement.

(* ======================================================================== *)
(* 7. The companion: the state on return                                    *)
(* ======================================================================== *)

(* Where the flag [allow_lifting] is false, [reify_does_not_lift_calls]
   holds from every state. *)
Definition no_flag_does_not_lift_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : Simplify.decl.Bound_var.t)
    (kind : K.t) (s0 : ocaml_state),
    reify_does_not_lift_calls St dacc x kind false s0.

(* [reify_binds_calls] implies [reify_does_not_lift_calls] from the same
   state. *)
Definition reify_calls_do_not_lift_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ND : Type)
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s0 : ocaml_state),
    reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind allow_lifting
      tenv1 x_m s0 ->
    reify_does_not_lift_calls St dacc x kind allow_lifting s0.

(* The companion: from every state of record that holds the accumulator,
   the term, the bound variable and the kind and that satisfies
   [reify_does_not_lift_calls], if [try_to_reify] returns, the state after
   has [ok], holds what the state of the call held and the pair returned,
   and comes after it. *)
Definition try_to_reify_keeps_states_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t)
    (dbg : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (x : Simplify.decl.Bound_var.t) (kind_c : K.t) (allow_lifting : bool),
    if_returns_okp (record_states starts)
      (fun s =>
         reify_does_not_lift_calls (record_states starts) dacc x kind_c
           allow_lifting s)
      (dacc, term, x, kind_c)
      (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun s out s' =>
         ok (record_states starts) s'
         /\ grows (record_states starts) s s'
         /\ stays (record_states starts) s s'
         /\ held (record_states starts) s' out).
