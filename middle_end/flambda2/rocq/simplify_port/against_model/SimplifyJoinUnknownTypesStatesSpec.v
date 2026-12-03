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

(* CR mshinwell: functions of the text of
   [DE.add_parameters_with_unknown_types] are written out in this file.
   (PROVENANCE.md has the row.) This file has the MIT header of an
   original file: are more credits owed? *)


(* THE PARAMETERS OF A
   CONTINUATION AT THE UNKNOWN TYPES OF THEIR SUBKINDS (the
   declared [DE.add_parameters_with_unknown_types], for either value
   of its flag [extra] and with neither of its optional arguments:
   so Join_points.v calls it where it makes the environment of a
   handler without a join) AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT: THE
   STATEMENT, AND ITS WHOLE PREMISE. NOTHING IS PROVED HERE. THE
   STATEMENT ([unknown_types_machine_statement]) IS PROVED IN
   SimplifyJoinUnknownTypesStatesProofs.v ([unknown_types_machine]).
   Proved in the first part of that file: that each instance over
   a machine is the form of the states, and that the functions
   written here are those of the text.

   THE STATEMENT, IN ONE SENTENCE: at the states of record, from a
   state at which the whole premise holds, IF THE FUNCTION RETURNS,
   the typing environment of the text of the environment that it
   returns reads, AT THE STATE AFTER, as an environment of the model
   that has [params_typed] (the landed definition,
   SimplifyJoinUnknownTypesSpec.v, not changed): it keeps the
   environment given; the names that it knows are those of that
   environment and the parameters, and no other; the simples that
   may occur in terms are those that could and the parameters; and,
   UNDER ITS VALIDITY AND TAG PREMISES (the static environment is
   valid; no name under a [Get_tag] relation of the environment
   given holds an immediate in the valuation), a valuation that
   satisfies the environment given strictly, with the parameters
   bound to values of their kinds and subkinds, gives one that
   satisfies it strictly and in which no name under a [Get_tag]
   relation of it holds an immediate. IT STATES AGAIN, in the form
   of the codes, the landed [add_parameters_unknown_types_statement]
   of that file: THE CONCLUSION IS THE LANDED ONE, read at the state
   after; THE PREMISE IS THE CODED ONE, and no theorem here derives
   it from the landed premises.

   WHAT IS HERE.
   - THE TEXTS (section 1). THE THREE FUNCTIONS THAT THE TEXT GIVES TO
     FUNCTIONS OF LISTS ARE COPIES OF THE TEXT (env/Downwards_env.v
     1085; 1093 to 1096; 1056 to 1059, with the name mode that the
     text takes where it is given none), so that a claim can name
     each: the unknown allocation mode of a parameter
     ([unknown_mode_of]); the unknown type of the subkind of a
     parameter at a mode and a width ([unknown_type_of]); the
     definition of a parameter with its type
     ([unknown_typed_step]). THAT THEY ARE THE FUNCTIONS OF THE TEXT IS
     CHECKED BY ROCQ ([unknown_types_text_is_parts_statement],
     [add_parameters_text_is_fold_statement]: the text is the list
     of the parameters, then the three functions of lists at those
     three functions, with a comparison of two lengths before the
     last; proved by computation). THREE FUNCTIONS OF LISTS GONE
     THROUGH FROM THE FIRST ELEMENT are written here
     ([map_from_first], [map2_from_first],
     [fold_left2_from_first]): the landed files have the fold of
     one list only ([fold_of_list], SimplifyContractsSpec.v).
   - THE FOUR CLAIMS OF TEXT IN THE FORM OF THE STATES
     ([unknown_types_text_claims]), their instance over a machine
     ([port_unknown_types_text_claims]), and that THE TWO ARE ONE
     ([port_unknown_types_text_claims_iff_statement]).
   - THE NEST IN THE FORM OF THE STATES ([unknown_types_asks_calls],
     made of [unknown_modes_made_calls],
     [unknown_types_made_calls] and [unknown_fold_asks_calls]), its
     instance ([port_unknown_types_asks_calls]), and that THE TWO ARE
     ONE ([port_unknown_types_asks_calls_iff_statement]).
   - THE WHOLE PREMISE ([port_unknown_types_premise], the instance of
     [gunknown_types_premise],
     SimplifyJoinUnknownTypesMachineSpec.v), and THE SAME PART BY
     PART, IN THE FORM OF THE STATES
     ([port_unknown_types_premise_parts_statement]): the eleven
     laws and claims by their names at the machine of the text;
     that the state has [ok] and holds the environment and the
     parameters; and the start ([unknown_types_start]).

   WHAT THE FORM BEFORE THE CODES HAD AND THIS HAS NOT (the sealed unit
   unknown-types-states-3, which is proved): the law that the view
   of the names follows the states (the name of the variable of a
   parameter is read at the state at which the equation is called:
   THE PROOF DOES NOT NEED THE LAW); a nest asked from every state of
   record; three claims of text of every state, type and function;
   the claims of a definition as several fields of every reading.

   REACH IS NOT GAINED BY GOING UP. The premise has the claim of an
   equation without the simples ([port_equation_sound_claims],
   SimplifyTermsCallsPortSpec.v), the claims of a definition and
   the three properties asked of each equation. A part of it is
   recorded as false of the compiler in the landed form: the head
   of the landed statement names [equation_terms] of
   [environments]. OF THAT PART THE GROUPS HERE SAY NOTHING: that an
   equation keeps the simples at the normal name mode is asked of
   the equations of the nest only, of every reading
   ([equation_terms_calls], SimplifyTermsCallsPortSpec.v). It was
   a part of the claim of an equation that the statement took, of
   one reading at every state with [ok] ([equation_ok],
   SimplifyEquationClaimsPortSpec.v, which has it still). README.md
   (the section "Claims that do not hold of the compiler", the
   entry AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES)
   records an equation, at a state in which the current unit is
   not the unit of a variable, that returns with that variable at
   the name mode of types: under a reading of that entry's
   coverage, which gives the variable its modes, the premise is
   not met at such a call. NOTHING SHOWS IT OF THE EQUATIONS OF THIS
   FUNCTION IN A RUN OF THE COMPILER. Tested: by a count on runs,
   which found no call against it where it asked it and which is
   not the premise (the head of
   SimplifyJoinUnknownTypesMachineSpec.v, the paragraph WHAT A COUNT
   ON RUNS FOUND AT THE EQUATION). REACH IS NOT GAINED BY THAT
   CHANGE EITHER.

   NOT SAID: that the function returns; anything of an exception;
   anything of the other fields of the environment answered; at
   which kind the environment answered has each parameter; anything
   of the function called with allocation modes or with a name
   mode.

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_acc Downwards_env Flambda2_types
  Flambda_debug_uid Flambda_kind List ListLabels Name Name_mode Simple
  Stdlib_ Target_system Variable_.
From SimplifyPortAgainstModel Require Export SimplifyJoinUnknownTypesSpec
  SimplifyExprReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStateLawsMachineSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyEquationClaimsPortSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinParametersPortSpec
  SimplifyJoinEquationsStatesSpec SimplifyJoinUseEnvTextsSpec
  SimplifyDefinitionsStatesSpec SimplifyNameKindStatesSpec
  SimplifyReturnsAsTextSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinUnknownTypesMachineSpec.
Import ListNotations.

#[local] Abbreviation bp_t := SimplifyPort.decl.Bound_parameter.t.
#[local] Abbreviation bps_t := SimplifyPort.decl.Bound_parameters.t.
#[local] Abbreviation mode_t := SimplifyPort.decl.Alloc_mode.For_types.t.
#[local] Abbreviation width_t :=
  SimplifyPort.decl.Target_system.Machine_width.t.
#[local] Abbreviation det_t := SimplifyPort.env.Downwards_env.t.
#[local] Abbreviation denv_t := SimplifyPort.decl.Downwards_env.t.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

(* THE MAP OF A LIST FROM ITS FIRST ELEMENT: the function on the first
   element, then the map of the rest. *)
Fixpoint map_from_first {A B : Type} (f : A -> M B) (l : list A) {struct l}
    : M (list B) :=
  match l with
  | [] => ret []
  | a :: l' =>
    bind (f a)
      (fun b => bind (map_from_first f l') (fun l'' => ret (b :: l'')))
  end.

(* THE MAP OF TWO LISTS FROM THEIR FIRST ELEMENTS. Of two lists of two
   lengths it raises, as the compiler's function does. *)
Fixpoint map2_from_first {A B C : Type} (f : A -> B -> M C) (la : list A)
    (lb : list B) {struct la} : M (list C) :=
  match la, lb with
  | [], [] => ret []
  | a :: la', b :: lb' =>
    bind (f a b)
      (fun c => bind (map2_from_first f la' lb') (fun lc => ret (c :: lc)))
  | _, _ =>
    raise_ SimplifyPort.decl.Stdlib_.Invalid_argument "List.map2"%string
  end.

(* THE FOLD OF TWO LISTS FROM THEIR FIRST ELEMENTS. The same of two
   lengths. *)
Fixpoint fold_left2_from_first {Acc A B : Type} (f : Acc -> A -> B -> M Acc)
    (acc : Acc) (la : list A) (lb : list B) {struct la} : M Acc :=
  match la, lb with
  | [], [] => ret acc
  | a :: la', b :: lb' =>
    bind (f acc a b) (fun acc' => fold_left2_from_first f acc' la' lb')
  | _, _ =>
    raise_ SimplifyPort.decl.Stdlib_.Invalid_argument
      "List.fold_left2"%string
  end.

(* THE FUNCTION THAT THE TEXT GIVES THE DECLARED [List.map]
   (env/Downwards_env.v 1085): of any parameter, an unknown allocation
   mode. A COPY OF THE TEXT. *)
Definition unknown_mode_of (_ : bp_t) : M mode_t :=
  SimplifyPort.decl.Alloc_mode.For_types.unknown tt.

Definition unknown_modes_map (l : list bp_t) : M (list mode_t) :=
  SimplifyPort.decl.List.map unknown_mode_of l.

Definition unknown_modes_map_text (l : list bp_t) : M (list mode_t) :=
  map_from_first unknown_mode_of l.

(* THE FUNCTION THAT THE TEXT GIVES THE DECLARED [ListLabels.map2]
   (env/Downwards_env.v 1093 to 1096), at a width: the kind with a
   subkind of the parameter, then the unknown type of it at the mode
   and the width. A COPY OF THE TEXT. *)
Definition unknown_type_of (width : width_t) (param : bp_t)
    (alloc_mode : mode_t) : M T.t :=
  let! tmp1 := SimplifyPort.decl.Bound_parameter.kind param in
  T.unknown_with_subkind (Some alloc_mode) width tmp1.

Definition unknown_types_map2 (width : width_t) (l : list bp_t)
    (modes : list mode_t) : M (list T.t) :=
  SimplifyPort.decl.ListLabels.map2 (unknown_type_of width) l modes.

Definition unknown_types_map2_text (width : width_t) (l : list bp_t)
    (modes : list mode_t) : M (list T.t) :=
  map2_from_first (unknown_type_of width) l modes.

(* THE FUNCTION THAT THE TEXT GIVES THE DECLARED [List.fold_left2]
   (env/Downwards_env.v 1056 to 1059, in [add_parameters], where it is
   given no name mode): the variable and the debugging identifier of
   the parameter; the bound variable made of them at the normal
   mode; then the variable added with its type to the record of the
   text ([add_variable0]: its definition, then the equation of the
   type on its name). A COPY OF THE TEXT. *)
Definition unknown_typed_step (extra : bool) (t : det_t) (param : bp_t)
    (param_type : T.t) : M det_t :=
  let* '(param_var, param_duid) :=
    SimplifyPort.decl.Bound_parameter.var_and_uid param
  in
  let* var :=
    SimplifyPort.decl.Bound_var.create param_var param_duid
      SimplifyPort.decl.Name_mode.normal
  in
  SimplifyPort.env.Downwards_env.add_variable0 extra t var param_type.

Definition unknown_typed_fold (extra : bool) (t : det_t) (l : list bp_t)
    (tys : list T.t) : M det_t :=
  SimplifyPort.decl.List.fold_left2 (unknown_typed_step extra) t l tys.

Definition unknown_typed_fold_text (extra : bool) (t : det_t)
    (l : list bp_t) (tys : list T.t) : M det_t :=
  fold_left2_from_first (unknown_typed_step extra) t l tys.

(* The text of [DE.add_parameters_with_unknown_types], given neither
   optional argument, is the list of the parameters, then the map
   that makes the modes, then the map of two lists that makes the
   types at the width of the record, then the text of
   [add_parameters] on those types. *)
Definition unknown_types_text_is_parts_statement : Prop :=
  forall (extra : bool) (t : det_t) (params : bps_t),
    SimplifyPort.env.Downwards_env.add_parameters_with_unknown_types extra
      None None t params
    = bind (SimplifyPort.decl.Bound_parameters.to_list params)
        (fun l =>
           bind (unknown_modes_map l)
             (fun modes =>
                bind
                  (unknown_types_map2
                     (SimplifyPort.env.Downwards_env.machine_width t) l
                     modes)
                  (fun tys =>
                     SimplifyPort.env.Downwards_env.add_parameters extra
                       None t params tys))).

(* The text of [add_parameters], given no name mode, is the list of
   the parameters, then a computation that answers nothing (the
   comparison of the two lengths, with its fatal error), then the
   fold of two lists at the function above. *)
Definition add_parameters_text_is_fold_statement : Prop :=
  forall (extra : bool) (t : det_t) (params : bps_t) (tys : list T.t),
    exists check : list bp_t -> M unit,
      SimplifyPort.env.Downwards_env.add_parameters extra None t params tys
      = bind (SimplifyPort.decl.Bound_parameters.to_list params)
          (fun l =>
             bind (check l) (fun _ => unknown_typed_fold extra t l tys)).

(* ======================================================================== *)
(* 2. The four claims of text, in the form of the states                    *)
(* ======================================================================== *)

Record unknown_types_text_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [DE.add_parameters_with_unknown_types], given neither optional
     argument, where it returns from a state that holds the
     environment and the parameters, returns as its text: the text
     on the record of the text of the environment, read at the state
     of the call, returns the record of the text of the environment
     answered, read at the state after. *)
  (* ASSUMED. Text: env/Downwards_env.v 1069 to 1099, with 1034 to
     1060 ([add_parameters]), 917 to 926 ([add_variable0]) and 439 to
     487 ([define_variable0]), which it calls; the original:
     simplify/env/downwards_env.ml 506 to 524, with 488 to 504, 422 to
     426 and 196 to 232. Tested, of the claim
     [text_de_add_parameters_with_unknown_types] of every state,
     outside this tree (test 61, 27 November 2026, on inputs built by
     hand): the compiler's function against the text, the same
     outcome on 600 inputs (on 360 of them an exception is caught on
     both; the state after is not compared); a control differs on
     192 of 192. EVERY TEST WAS OF ONE STATE AND ONE READING: none read
     the answer by a reading of the state after. MAY FAIL IF, at a
     call from such a state that returns, the reading of an
     environment is not compatible with the record of the text. *)
  add_unknown_as_text :
    forall (extra : bool) (denv : denv_t) (params : bps_t),
      returns_as_text St (denv, params)
        (SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
           extra None None denv params)
        (fun s' denv' => port_de_text Xs s' denv')
        (fun s =>
           SimplifyPort.env.Downwards_env.add_parameters_with_unknown_types
             extra None None (port_de_text Xs s denv) params);
  (* The declared [List.map], AT THE FUNCTION OF THE TEXT, where it
     returns from a state that holds the list, returns as the map
     from the first element, with the same fuel. *)
  (* ASSUMED. Read: stdlib/list.ml 86 to 94. Tested, of the claim
     [map_inv] of every state, outside this tree (the same test): it
     holds on 6 lists; a control differs on 4 of 4. Not tested: that
     the calls are made in the order of the list; the state after.
     THE WORDS OF THAT TEST DO NOT SAY THAT THIS FUNCTION WAS AMONG
     THOSE TESTED. *)
  modes_map_as_text :
    forall l : list bp_t,
      returns_as_text St l (unknown_modes_map l) (fun _ r => r)
        (fun _ => unknown_modes_map_text l);
  (* The declared [ListLabels.map2], AT THE FUNCTION OF THE TEXT, where
     it returns from a state that holds the width and the two lists,
     returns as the map from the first elements. *)
  (* ASSUMED. Read: stdlib/list.ml 136 to 146 (stdlib/listLabels.ml
     includes that file). Tested, of the claim [map2_inv] of every
     state, outside this tree (the same test): it holds on 36 pairs
     of lists (the function returns on the 6 pairs of one length and
     on no pair of two lengths); a control differs on 4 of 4. Not
     tested: the order of the calls; the state after. THE WORDS OF
     THAT TEST DO NOT SAY THAT THIS FUNCTION WAS AMONG THOSE TESTED. *)
  types_map2_as_text :
    forall (width : width_t) (l : list bp_t) (modes : list mode_t),
      returns_as_text St (width, l, modes) (unknown_types_map2 width l modes)
        (fun _ r => r) (fun _ => unknown_types_map2_text width l modes);
  (* The declared [List.fold_left2], AT THE FUNCTION OF THE TEXT, where
     it returns from a state that holds the record of the text and
     the two lists, returns as the fold from the first elements. *)
  (* ASSUMED. Read: stdlib/list.ml 164 to 168. Tested, of the claim
     [fold_left2_inv] of every state, outside this tree (the same
     test): it holds on 36 pairs of lists; a control differs on 4 of
     4. Not tested: the order of the calls; the state after. THE
     WORDS OF THAT TEST DO NOT SAY THAT THIS FUNCTION WAS AMONG THOSE
     TESTED. *)
  typed_fold_as_text :
    forall (extra : bool) (t : det_t) (l : list bp_t) (tys : list T.t),
      returns_as_text St (t, l, tys) (unknown_typed_fold extra t l tys)
        (fun _ r => r) (fun _ => unknown_typed_fold_text extra t l tys)
}.

(* The instance of the form over a machine of the four claims of
   text. *)
Definition port_unknown_types_text_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gunknown_types_text_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.t) (dcode_of bps_t) (dcode_of bp_t) (dcode_of width_t)
    (dcode_of mode_t) (dcode_of denv_t) (dcode_of det_t) (port_de_text Xs)
    (fun extra denv params =>
       SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params)
    (fun extra t params =>
       SimplifyPort.env.Downwards_env.add_parameters_with_unknown_types
         extra None None t params)
    unknown_modes_map unknown_modes_map_text unknown_types_map2
    unknown_types_map2_text unknown_typed_fold unknown_typed_fold_text.

(* THE INSTANCE IS THE GROUP IN THE FORM OF THE STATES. *)
Definition port_unknown_types_text_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_unknown_types_text_claims St Xs <-> unknown_types_text_claims St Xs.

(* ======================================================================== *)
(* 3. The nest, in the form of the states                                   *)
(* ======================================================================== *)

(* WHAT IS ASKED OF THE ALLOCATION MODES MADE, one for each element of
   a list, from the states that follow [s0]: wherever the call that
   makes an unknown mode returns, the same is asked of the elements
   after it, from the state after; and [asked] is asked of the modes
   that the calls returned, in their order, and of the state after
   the last. *)
Fixpoint unknown_modes_made_calls (St : states) {A : Type} (l : list A)
    (asked : list mode_t -> ocaml_state -> Prop) (s0 : ocaml_state)
    {struct l} : Prop :=
  match l with
  | [] => asked [] s0
  | _ :: l' =>
    later_ok St s0 tt (SimplifyPort.decl.Alloc_mode.For_types.unknown tt)
      (fun _ mode s1 =>
         unknown_modes_made_calls St l'
           (fun modes s => asked (mode :: modes) s) s1)
  end.

(* WHAT IS ASKED OF THE TYPES MADE for the parameters and their
   allocation modes, pair by pair, at a width, from the states that
   follow [s0]: wherever the call that gives the kind with a subkind
   of a parameter returns, and wherever the call that then gives the
   unknown type of it, at the mode and the width, returns, the same
   is asked of the pairs after it; and [asked] is asked of the types
   that the calls returned, in the order of the parameters, and of
   the state after the last. For two lists of two lengths it asks
   nothing. *)
Fixpoint unknown_types_made_calls (St : states) (width : width_t)
    (params : list bp_t) (modes : list mode_t)
    (asked : list T.t -> ocaml_state -> Prop) (s0 : ocaml_state)
    {struct params} : Prop :=
  match params, modes with
  | [], [] => asked [] s0
  | param :: params, mode :: modes =>
    later_ok St s0 param (SimplifyPort.decl.Bound_parameter.kind param)
      (fun _ ks s1 =>
         later_ok St s1 (Some mode, width, ks)
           (T.unknown_with_subkind (Some mode) width ks)
           (fun _ ty s2 =>
              unknown_types_made_calls St width params modes
                (fun tys s => asked (ty :: tys) s) s2))
  | _, _ => True
  end.

(* WHAT IS ASKED OF THE CALLS FOR THE PARAMETERS, FROM THE TYPES ON,
   from the states that follow [s0]: the landed [fold_asks]
   (SimplifyJoinUnknownTypesSpec.v), each call asked from the states
   that follow the state in which the call before it ended and that
   hold its input. The calls for one parameter and its type, from
   the typing environment [te]: the variable of the parameter; the
   bound variable made of it at the normal mode; the kind of the
   type; the bound name of the bound variable; the definition in
   [te]; the variable of the bound variable; its name. Then the
   equation of the type on that name, in the environment that the
   definition answered, is asked that it keeps
   ([equation_keeps_calls], SimplifyEquationClaimsPortSpec.v), that
   it keeps the simples at the normal name mode
   ([equation_terms_calls], SimplifyTermsCallsPortSpec.v) and that
   it adds no name ([equation_adds_no_name_calls],
   SimplifyJoinEquationsStatesSpec.v); and the next pair is asked
   from the environment that the equation answers, after the state
   after the equation. *)
Fixpoint unknown_fold_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list bp_t) (tys : list T.t) (s0 : ocaml_state)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    later_ok St s0 param
      (SimplifyPort.decl.Bound_parameter.var_and_uid param)
      (fun _ vu s1 =>
         later_ok St s1 (fst vu, snd vu)
           (SimplifyPort.decl.Bound_var.create (fst vu) (snd vu)
              SimplifyPort.decl.Name_mode.normal)
           (fun _ bv s2 =>
              later_ok St s2 ty (T.kind ty)
                (fun _ k s3 =>
                   later_ok St s3 bv
                     (SimplifyPort.decl.Bound_name.create_var bv)
                     (fun _ the_name s4 =>
                        later_ok St s4 (te, the_name, k)
                          (T.Typing_env.add_definition te the_name k)
                          (fun _ te1 s5 =>
                             later_ok St s5 bv
                               (SimplifyPort.decl.Bound_var.var bv)
                               (fun _ v s6 =>
                                  later_ok St s6 v
                                    (SimplifyPort.decl.Name.var v)
                                    (fun _ nm s7 =>
                                       equation_keeps_calls St Rs te1 nm ty
                                         s7
                                       /\ equation_terms_calls St Rs te1 nm
                                            ty s7
                                       /\ equation_adds_no_name_calls St Rs
                                            te1 nm ty s7
                                       /\ later_ok St s7 (te1, nm, ty)
                                            (T.Typing_env.add_equation te1
                                               nm ty)
                                            (fun _ te' s8 =>
                                               unknown_fold_asks_calls St Rs
                                                 te' params tys s8))))))))
  | _, _ => True
  end.

(* THE NEST, of the state [s] of the call: the modes; then the types,
   at the width of the record of the text of the environment, read
   at [s]; then the fold over the parameters and those types, from
   the typing environment of that record. *)
Definition unknown_types_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (denv : denv_t) (params' : bps_t) (s : ocaml_state)
    : Prop :=
  unknown_modes_made_calls St (SimplifyJoinReadingsSpec.params_of J params')
    (fun modes s1 =>
       unknown_types_made_calls St
         (SimplifyPort.env.Downwards_env.machine_width
            (port_de_text Xs s denv))
         (SimplifyJoinReadingsSpec.params_of J params') modes
         (fun tys s2 =>
            unknown_fold_asks_calls St Rs (port_de_te Xs s denv)
              (SimplifyJoinReadingsSpec.params_of J params') tys s2)
         s1)
    s.

(* The instance of the nest over a machine, at the declared calls,
   the codes of the declared types and the readings of each state. *)
Definition port_unknown_types_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (denv : denv_t) (params' : bps_t) (s : ocaml_state)
    : Prop :=
  gunknown_types_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of bps_t) (dcode_of bp_t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of width_t) (dcode_of mode_t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of denv_t)
    (dcode_of det_t) (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) SimplifyPort.decl.Name_mode.t
    (fun st => port_readings (Rs st)) (port_param_readings J)
    SimplifyPort.decl.Name_mode.normal (port_de_text Xs)
    SimplifyPort.env.Downwards_env.typing_env
    SimplifyPort.env.Downwards_env.machine_width
    SimplifyPort.decl.Bound_parameter.kind
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind SimplifyPort.decl.Alloc_mode.For_types.unknown
    denv params' s.

(* THE INSTANCE IS THE NEST IN THE FORM OF THE STATES. *)
Definition port_unknown_types_asks_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (denv : denv_t)
    (params' : bps_t) (s : ocaml_state),
    port_unknown_types_asks_calls St Rs Xs J denv params' s
    <-> unknown_types_asks_calls St Rs Xs J denv params' s.

(* ======================================================================== *)
(* 4. The whole premise, at the machine of the text                         *)
(* ======================================================================== *)

(* THE START, in the form of the states, of the state [s] of the call:
   the typing environment of the text of the environment reads as
   [tenv]; the parameters read as [params] and [kinds]; of the model
   alone, [tenv] fits, the parameters are distinct, and [tenv] knows
   none of them; if there is a parameter, the width of the machine
   of the record of the text is the 64-bit one; and the nest. *)
Definition unknown_types_start (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (denv : denv_t) (params' : bps_t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (port_de_te Xs s denv) tenv
  /\ params_read_at X J tv vr s params' params kinds
  /\ typing_env_fits tenv
  /\ NoDup params
  /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params
  /\ (params <> [] ->
      SimplifyPort.env.Downwards_env.machine_width (port_de_text Xs s denv)
      = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four)
  /\ unknown_types_asks_calls St Rs Xs J denv params' s.

(* THE LAWS AND THE CLAIMS, BY THEIR NAMES AT THE MACHINE OF THE TEXT:
   the kit's law of the readings; the law of the text; that the view
   of the variables follows the states; the premise on the reading
   of a variable; the instances ([port_definitions_claims],
   [port_name_kind_claims]) of the claims of a
   definition and of the name of a variable and the kind of a type;
   the instances of the claims of the parameters, of the variable of
   a parameter, of an equation without the simples
   ([port_equation_sound_claims], SimplifyTermsCallsPortSpec.v), of
   the unknown type of a subkind, and of the four claims of text. *)
Definition unknown_types_groups (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable) : Prop :=
  port_type_env_follow St Rs
  /\ port_de_text_held St Xs
  /\ view_follows St tv
  /\ port_variables_by_view St Vs tv vr
  /\ port_definitions_claims St Rs Vs kind_of
  /\ port_name_kind_claims St Rs tnm nmr Vs kind_of
  /\ port_parameter_claims St Rs X J tv vr tnm nmr
  /\ port_param_variable_claims St J
  /\ port_equation_sound_claims St Rs tnm nmr
  /\ port_subkind_claims St Rs (subkind_of X)
  /\ port_unknown_types_text_claims St Xs.

(* THE WHOLE PREMISE, AT THE MACHINE OF THE TEXT: the instance of
   [gunknown_types_premise] (SimplifyJoinUnknownTypesMachineSpec.v) at
   the codes of the declared types, the readings of each state, the
   readings of the parameters of the folder, the two views, the
   reading of a variable at a state, the record of the text of an
   environment with its two projections, and the declared calls; of
   the inputs of a call and of the state [s] of that call. THE
   READINGS OF A SUBKIND AND OF A KIND ARE OF NO STATE. *)
Definition port_unknown_types_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (denv : denv_t) (params' : bps_t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state) : Prop :=
  gunknown_types_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of bps_t) (dcode_of bp_t)
    (dcode_of SimplifyPort.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of width_t) (dcode_of mode_t)
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of denv_t)
    (dcode_of det_t) (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) Dv Dn
    SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    SimplifyPort.decl.Name_mode.normal
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    (port_de_text Xs) SimplifyPort.env.Downwards_env.typing_env
    SimplifyPort.env.Downwards_env.machine_width
    SimplifyPort.decl.Bound_parameters.to_list
    SimplifyPort.decl.Bound_parameter.name
    SimplifyPort.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    SimplifyPort.decl.Bound_parameter.var_and_uid
    SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    SimplifyPort.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind SimplifyPort.decl.Alloc_mode.For_types.unknown
    (fun extra denv params =>
       SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params)
    (fun extra t params =>
       SimplifyPort.env.Downwards_env.add_parameters_with_unknown_types
         extra None None t params)
    unknown_modes_map unknown_modes_map_text unknown_types_map2
    unknown_types_map2_text unknown_typed_fold unknown_typed_fold_text denv
    params' tenv params kinds s.

(* THE WHOLE PREMISE, PART BY PART, IN THE FORM OF THE STATES: the eleven
   laws and claims by their names; that the state of the call has
   [ok] and holds the environment and the parameters; and the
   start. *)
Definition port_unknown_types_premise_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (denv : denv_t) (params' : bps_t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state),
    port_unknown_types_premise St Rs X Xs J tv vr tnm nmr Vs denv params'
      tenv params kinds s
    <-> (unknown_types_groups St Rs X Xs J tv vr tnm nmr Vs
         /\ ok St s
         /\ held St s (denv, params')
         /\ unknown_types_start St Rs X Xs J tv vr denv params' tenv params
              kinds s).

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* THE STATEMENT, AT THE STATES OF RECORD, WITH ITS WHOLE PREMISE AS ITS
   ONE PREMISE, for either value of the flag. From a state at which
   the premise holds, IF THE FUNCTION RETURNS, the typing environment
   of the text of the environment that it returns reads, AT THE STATE
   AFTER, as an environment of the model that has [params_typed]
   (SimplifyJoinUnknownTypesSpec.v). PROVED: [unknown_types_machine],
   SimplifyJoinUnknownTypesStatesProofs.v. *)
Definition unknown_types_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (extra : bool) (denv : denv_t) (params' : bps_t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (n : nat) (s : ocaml_state),
    port_unknown_types_premise (record_states starts) Rs X Xs J tv vr tnm
      nmr Vs denv params' tenv params kinds s ->
    wp
      (SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params')
      (fun denv' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (port_de_te Xs s' denv') tenv'
           /\ params_typed tenv params kinds tenv')
      any_exn n s.
