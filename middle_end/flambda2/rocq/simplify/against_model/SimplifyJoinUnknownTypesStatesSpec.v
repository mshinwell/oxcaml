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


(* This file states a theorem, proved in SimplifyJoinUnknownTypesStatesProofs.v,
   about [DE.add_parameters_with_unknown_types] called with neither optional
   argument, as Join_points.v calls it for a handler without a join. It is
   stated at the states of the machine of the Rocq text, with a reading [Rs s]
   at each state [s]; at [s], the text of a declared environment [denv] is the
   Rocq record [port_de_text Xs s denv]. README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   [unknown_types_machine_statement] starts at a state of record
   ([record_states], SimplifyTextCallsSpec.v) at which the premise
   [port_unknown_types_premise] holds. If the function returns, the typing
   environment of the text of the environment returned has, at the state after,
   a reading [tenv'] with [params_typed] (SimplifyJoinUnknownTypesSpec.v), as in
   [add_parameters_unknown_types_statement]: [tenv'] keeps [tenv], a reading of
   the typing environment given ([typing_env_kept]); its names, and its simples
   at the normal name mode, are those of [tenv] and the parameters; and a
   valuation that strictly satisfies [tenv], with the parameters bound to values
   of their kinds and subkinds, agrees on the variables of [tenv'] with one that
   strictly satisfies [tenv'], under conditions on the static environment and on
   [Get_tag]. The premise is the instance at the machine of the Rocq text of
   [gunknown_types_premise] (SimplifyJoinUnknownTypesMachineSpec.v); among its
   parts are the unproved claims [unknown_types_text_claims] and the premises on
   calls [unknown_types_asks_calls]. The text uses [unknown_mode_of],
   [unknown_type_of] and [unknown_typed_step] as its list callbacks. The file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_acc Downwards_env Flambda2_types
  Flambda_debug_uid Flambda_kind List ListLabels Name Name_mode Simple
  Stdlib_ Target_system Variable_.
From SimplifyAgainstModel Require Export SimplifyJoinUnknownTypesSpec
  SimplifyExprReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStateLawsMachineSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyEquationClaimsPortSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinParametersPortSpec
  SimplifyJoinEquationsStatesSpec SimplifyJoinUseEnvTextsSpec
  SimplifyDefinitionsStatesSpec SimplifyNameKindStatesSpec
  SimplifyReturnsAsTextSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinUnknownTypesMachineSpec.
Import ListNotations.

#[local] Abbreviation bp_t := Simplify.decl.Bound_parameter.t.
#[local] Abbreviation bps_t := Simplify.decl.Bound_parameters.t.
#[local] Abbreviation mode_t := Simplify.decl.Alloc_mode.For_types.t.
#[local] Abbreviation width_t :=
  Simplify.decl.Target_system.Machine_width.t.
#[local] Abbreviation det_t := Simplify.env.Downwards_env.t.
#[local] Abbreviation denv_t := Simplify.decl.Downwards_env.t.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

(* The map of a list in the monad, element by element from the front. *)
Fixpoint map_from_first {A B : Type} (f : A -> M B) (l : list A) {struct l}
    : M (list B) :=
  match l with
  | [] => ret []
  | a :: l' =>
    bind (f a)
      (fun b => bind (map_from_first f l') (fun l'' => ret (b :: l'')))
  end.

(* The map of two lists, pair by pair from the front. If it reaches an element
   without a partner, it raises [Invalid_argument]. *)
Fixpoint map2_from_first {A B C : Type} (f : A -> B -> M C) (la : list A)
    (lb : list B) {struct la} : M (list C) :=
  match la, lb with
  | [], [] => ret []
  | a :: la', b :: lb' =>
    bind (f a b)
      (fun c => bind (map2_from_first f la' lb') (fun lc => ret (c :: lc)))
  | _, _ =>
    raise_ Simplify.decl.Stdlib_.Invalid_argument "List.map2"%string
  end.

(* The fold of two lists, pair by pair from the front, with the same check. *)
Fixpoint fold_left2_from_first {Acc A B : Type} (f : Acc -> A -> B -> M Acc)
    (acc : Acc) (la : list A) (lb : list B) {struct la} : M Acc :=
  match la, lb with
  | [], [] => ret acc
  | a :: la', b :: lb' =>
    bind (f acc a b) (fun acc' => fold_left2_from_first f acc' la' lb')
  | _, _ =>
    raise_ Simplify.decl.Stdlib_.Invalid_argument
      "List.fold_left2"%string
  end.

(* A copy of the function that the text gives the declared [List.map]
   (env/Downwards_env.v, line 1085): an unknown allocation mode for any
   parameter. *)
Definition unknown_mode_of (_ : bp_t) : M mode_t :=
  Simplify.decl.Alloc_mode.For_types.unknown tt.

Definition unknown_modes_map (l : list bp_t) : M (list mode_t) :=
  Simplify.decl.List.map unknown_mode_of l.

Definition unknown_modes_map_text (l : list bp_t) : M (list mode_t) :=
  map_from_first unknown_mode_of l.

(* A copy of the function that the text gives the declared [ListLabels.map2]
   (env/Downwards_env.v, lines 1093 to 1096): the unknown type of the kind
   with subkind of the parameter, at the mode and the width. *)
Definition unknown_type_of (width : width_t) (param : bp_t)
    (alloc_mode : mode_t) : M T.t :=
  let! tmp1 := Simplify.decl.Bound_parameter.kind param in
  T.unknown_with_subkind (Some alloc_mode) width tmp1.

Definition unknown_types_map2 (width : width_t) (l : list bp_t)
    (modes : list mode_t) : M (list T.t) :=
  Simplify.decl.ListLabels.map2 (unknown_type_of width) l modes.

Definition unknown_types_map2_text (width : width_t) (l : list bp_t)
    (modes : list mode_t) : M (list T.t) :=
  map2_from_first (unknown_type_of width) l modes.

(* A copy of the function that the text gives the declared [List.fold_left2]
   in [add_parameters] (env/Downwards_env.v, lines 1056 to 1059), at the
   normal name mode, which [add_parameters] takes when given none. It adds the
   bound variable of the parameter, with its type, to the record of the text
   ([add_variable0]: its definition, then the equation of its type). *)
Definition unknown_typed_step (extra : bool) (t : det_t) (param : bp_t)
    (param_type : T.t) : M det_t :=
  let* '(param_var, param_duid) :=
    Simplify.decl.Bound_parameter.var_and_uid param
  in
  let* var :=
    Simplify.decl.Bound_var.create param_var param_duid
      Simplify.decl.Name_mode.normal
  in
  Simplify.env.Downwards_env.add_variable0 extra t var param_type.

Definition unknown_typed_fold (extra : bool) (t : det_t) (l : list bp_t)
    (tys : list T.t) : M det_t :=
  Simplify.decl.List.fold_left2 (unknown_typed_step extra) t l tys.

Definition unknown_typed_fold_text (extra : bool) (t : det_t)
    (l : list bp_t) (tys : list T.t) : M det_t :=
  fold_left2_from_first (unknown_typed_step extra) t l tys.

(* Given neither optional argument, the text of
   [DE.add_parameters_with_unknown_types] is the list of the parameters, then
   the map that makes the modes, then the map of two lists that makes the
   types at the width of the record, then [add_parameters] on those types. *)
Definition unknown_types_text_is_parts_statement : Prop :=
  forall (extra : bool) (t : det_t) (params : bps_t),
    Simplify.env.Downwards_env.add_parameters_with_unknown_types extra
      None None t params
    = bind (Simplify.decl.Bound_parameters.to_list params)
        (fun l =>
           bind (unknown_modes_map l)
             (fun modes =>
                bind
                  (unknown_types_map2
                     (Simplify.env.Downwards_env.machine_width t) l
                     modes)
                  (fun tys =>
                     Simplify.env.Downwards_env.add_parameters extra
                       None t params tys))).

(* Given no name mode, the text of [add_parameters] is the list of the
   parameters, then a check whose result is the unit value (the comparison of
   the two lengths, with its fatal error), then the fold of two lists at
   [unknown_typed_step]. *)
Definition add_parameters_text_is_fold_statement : Prop :=
  forall (extra : bool) (t : det_t) (params : bps_t) (tys : list T.t),
    exists check : list bp_t -> M unit,
      Simplify.env.Downwards_env.add_parameters extra None t params tys
      = bind (Simplify.decl.Bound_parameters.to_list params)
          (fun l =>
             bind (check l) (fun _ => unknown_typed_fold extra t l tys)).

(* ======================================================================== *)
(* 2. The four claims of text, in the form of the states                    *)
(* ======================================================================== *)

(* Each claim is in the form [returns_as_text] (SimplifyReturnsAsTextSpec.v):
   from every state with [ok] that holds the inputs, at every fuel, if the
   declared call returns, the Rocq text, run from the same state with the same
   fuel, returns the same answer, as read at the state after, and the same
   state after. *)
Record unknown_types_text_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [DE.add_parameters_with_unknown_types], given neither optional argument,
     returns as its text from a state that holds the environment and the
     parameters. The text is applied to the record of the text of the
     environment at the state of the call, and the answer is read as the
     record of its text at the state after. Text:
     env/Downwards_env.v, lines 1069 to 1099, with lines 1034 to 1060
     ([add_parameters]), 917 to 926 ([add_variable0]) and 439 to 487
     ([define_variable0]), which it calls; the original:
     simplify/env/downwards_env.ml, lines 506 to 524, with 488 to 504, 422 to
     426 and 196 to 232. *)
  add_unknown_as_text :
    forall (extra : bool) (denv : denv_t) (params : bps_t),
      returns_as_text St (denv, params)
        (Simplify.decl.Downwards_env.add_parameters_with_unknown_types
           extra None None denv params)
        (fun s' denv' => port_de_text Xs s' denv')
        (fun s =>
           Simplify.env.Downwards_env.add_parameters_with_unknown_types
             extra None None (port_de_text Xs s denv) params);
  (* The declared [List.map], at [unknown_mode_of], returns as
     [map_from_first] from a state that holds the list. Read: stdlib/list.ml,
     lines 86 to 94. *)
  modes_map_as_text :
    forall l : list bp_t,
      returns_as_text St l (unknown_modes_map l) (fun _ r => r)
        (fun _ => unknown_modes_map_text l);
  (* The declared [ListLabels.map2], at [unknown_type_of], returns as
     [map2_from_first] from a state that holds the width and the two lists.
     Read: stdlib/list.ml, lines 136 to 146, which stdlib/listLabels.ml
     includes. *)
  types_map2_as_text :
    forall (width : width_t) (l : list bp_t) (modes : list mode_t),
      returns_as_text St (width, l, modes) (unknown_types_map2 width l modes)
        (fun _ r => r) (fun _ => unknown_types_map2_text width l modes);
  (* The declared [List.fold_left2], at [unknown_typed_step], returns as
     [fold_left2_from_first] from a state that holds the record of the text
     and the two lists. Read: stdlib/list.ml, lines 164 to 168. *)
  typed_fold_as_text :
    forall (extra : bool) (t : det_t) (l : list bp_t) (tys : list T.t),
      returns_as_text St (t, l, tys) (unknown_typed_fold extra t l tys)
        (fun _ r => r) (fun _ => unknown_typed_fold_text extra t l tys)
}.

(* The instance at the machine of the Rocq text of
   [gunknown_types_text_claims] (SimplifyJoinUnknownTypesMachineSpec.v). *)
Definition port_unknown_types_text_claims (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gunknown_types_text_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.t) (dcode_of bps_t) (dcode_of bp_t) (dcode_of width_t)
    (dcode_of mode_t) (dcode_of denv_t) (dcode_of det_t) (port_de_text Xs)
    (fun extra denv params =>
       Simplify.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params)
    (fun extra t params =>
       Simplify.env.Downwards_env.add_parameters_with_unknown_types
         extra None None t params)
    unknown_modes_map unknown_modes_map_text unknown_types_map2
    unknown_types_map2_text unknown_typed_fold unknown_typed_fold_text.

(* The instance is equivalent to [unknown_types_text_claims]. *)
Definition port_unknown_types_text_claims_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_unknown_types_text_claims St Xs <-> unknown_types_text_claims St Xs.

(* ======================================================================== *)
(* 3. The premises on the calls, in the form of the states                  *)
(* ======================================================================== *)

(* Premises on the calls that make an unknown allocation mode for each element
   of [l], one call after another from the states after [s0] ([later_ok],
   SimplifyStatesSpec.v). At the end, [asked] must hold of the modes
   returned, in their order, and of the state after the last call. *)
Fixpoint unknown_modes_made_calls (St : states) {A : Type} (l : list A)
    (asked : list mode_t -> ocaml_state -> Prop) (s0 : ocaml_state)
    {struct l} : Prop :=
  match l with
  | [] => asked [] s0
  | _ :: l' =>
    later_ok St s0 tt (Simplify.decl.Alloc_mode.For_types.unknown tt)
      (fun _ mode s1 =>
         unknown_modes_made_calls St l'
           (fun modes s => asked (mode :: modes) s) s1)
  end.

(* The same for the calls that make the types of the parameters at the width
   [width], pair by pair with their modes: [Bound_parameter.kind], then
   [T.unknown_with_subkind] at the mode and the width. On lists of two
   lengths it asks nothing. *)
Fixpoint unknown_types_made_calls (St : states) (width : width_t)
    (params : list bp_t) (modes : list mode_t)
    (asked : list T.t -> ocaml_state -> Prop) (s0 : ocaml_state)
    {struct params} : Prop :=
  match params, modes with
  | [], [] => asked [] s0
  | param :: params, mode :: modes =>
    later_ok St s0 param (Simplify.decl.Bound_parameter.kind param)
      (fun _ ks s1 =>
         later_ok St s1 (Some mode, width, ks)
           (T.unknown_with_subkind (Some mode) width ks)
           (fun _ ty s2 =>
              unknown_types_made_calls St width params modes
                (fun tys s => asked (ty :: tys) s) s2))
  | _, _ => True
  end.

(* The same for the calls of the fold, one parameter and its type after
   another from the typing environment [te]: the calls that [fold_asks]
   (SimplifyJoinUnknownTypesSpec.v) names. For each parameter, the equation
   of its type on its name, in the environment that its definition returns,
   must satisfy [equation_keeps_calls] (SimplifyEquationClaimsPortSpec.v),
   [equation_terms_calls] (SimplifyTermsCallsPortSpec.v) and
   [equation_adds_no_name_calls] (SimplifyJoinEquationsStatesSpec.v). No
   statement of the tree gives [equation_terms_calls] of these equations in a
   run of the compiler. *)
Fixpoint unknown_fold_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (params : list bp_t) (tys : list T.t) (s0 : ocaml_state)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    later_ok St s0 param
      (Simplify.decl.Bound_parameter.var_and_uid param)
      (fun _ vu s1 =>
         later_ok St s1 (fst vu, snd vu)
           (Simplify.decl.Bound_var.create (fst vu) (snd vu)
              Simplify.decl.Name_mode.normal)
           (fun _ bv s2 =>
              later_ok St s2 ty (T.kind ty)
                (fun _ k s3 =>
                   later_ok St s3 bv
                     (Simplify.decl.Bound_name.create_var bv)
                     (fun _ the_name s4 =>
                        later_ok St s4 (te, the_name, k)
                          (T.Typing_env.add_definition te the_name k)
                          (fun _ te1 s5 =>
                             later_ok St s5 bv
                               (Simplify.decl.Bound_var.var bv)
                               (fun _ v s6 =>
                                  later_ok St s6 v
                                    (Simplify.decl.Name.var v)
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

(* The premises on the calls of the function, from the state [s] of the call:
   on the modes, then on the types at the width of the text of [denv] at [s],
   then on the fold from the typing environment of that text. *)
Definition unknown_types_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (denv : denv_t) (params' : bps_t) (s : ocaml_state)
    : Prop :=
  unknown_modes_made_calls St (SimplifyJoinReadingsSpec.params_of J params')
    (fun modes s1 =>
       unknown_types_made_calls St
         (Simplify.env.Downwards_env.machine_width
            (port_de_text Xs s denv))
         (SimplifyJoinReadingsSpec.params_of J params') modes
         (fun tys s2 =>
            unknown_fold_asks_calls St Rs (port_de_te Xs s denv)
              (SimplifyJoinReadingsSpec.params_of J params') tys s2)
         s1)
    s.

(* The instance at the machine of the Rocq text of [gunknown_types_asks_calls]
   (SimplifyJoinUnknownTypesMachineSpec.v), at the declared calls and the
   reading of each state. *)
Definition port_unknown_types_asks_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (denv : denv_t) (params' : bps_t) (s : ocaml_state)
    : Prop :=
  gunknown_types_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of bps_t) (dcode_of bp_t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of width_t) (dcode_of mode_t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of denv_t)
    (dcode_of det_t) (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) Simplify.decl.Name_mode.t
    (fun st => port_readings (Rs st)) (port_param_readings J)
    Simplify.decl.Name_mode.normal (port_de_text Xs)
    Simplify.env.Downwards_env.typing_env
    Simplify.env.Downwards_env.machine_width
    Simplify.decl.Bound_parameter.kind
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind Simplify.decl.Alloc_mode.For_types.unknown
    denv params' s.

(* The instance is equivalent to [unknown_types_asks_calls]. *)
Definition port_unknown_types_asks_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (denv : denv_t)
    (params' : bps_t) (s : ocaml_state),
    port_unknown_types_asks_calls St Rs Xs J denv params' s
    <-> unknown_types_asks_calls St Rs Xs J denv params' s.

(* ======================================================================== *)
(* 4. The whole premise, at the machine of the text                         *)
(* ======================================================================== *)

(* The premises at the state [s] of the call on the inputs and their readings,
   as in [gunknown_types_start] (SimplifyJoinUnknownTypesMachineSpec.v), and
   the premises on calls. [params_read_at] (SimplifyJoinEquationsStatesSpec.v)
   gives the readings of the parameters. *)
Definition unknown_types_start (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (denv : denv_t) (params' : bps_t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (port_de_te Xs s denv) tenv
  /\ params_read_at X J tv vr s params' params kinds
  /\ typing_env_fits tenv
  /\ NoDup params
  /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params
  /\ (params <> [] ->
      Simplify.env.Downwards_env.machine_width (port_de_text Xs s denv)
      = Simplify.decl.Target_system.Machine_width.mk_Sixty_four)
  /\ unknown_types_asks_calls St Rs Xs J denv params' s.

(* The laws and the groups of claims that the premise takes, by their names
   at the machine of the Rocq text. *)
Definition unknown_types_groups (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable) : Prop :=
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

(* The premise of the statement, of the inputs of a call and of its state
   [s]: the instance at the machine of the Rocq text of
   [gunknown_types_premise] (SimplifyJoinUnknownTypesMachineSpec.v). The
   readings of a subkind and of a kind do not depend on the state. *)
Definition port_unknown_types_premise (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (denv : denv_t) (params' : bps_t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (s : ocaml_state) : Prop :=
  gunknown_types_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t) (dcode_of bps_t) (dcode_of bp_t)
    (dcode_of Simplify.decl.Name.t) (dcode_of K.With_subkind.t)
    (dcode_of K.t) (dcode_of width_t) (dcode_of mode_t)
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.decl.Simple.t)
    (dcode_of Simplify.decl.Bound_var.t) (dcode_of denv_t)
    (dcode_of det_t) (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) Dv Dn
    Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    (port_param_readings J) tv vr tnm nmr Vs (subkind_of X) kind_of
    Simplify.decl.Name_mode.normal
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    (port_de_text Xs) Simplify.env.Downwards_env.typing_env
    Simplify.env.Downwards_env.machine_width
    Simplify.decl.Bound_parameters.to_list
    Simplify.decl.Bound_parameter.name
    Simplify.decl.Bound_parameter.kind K.With_subkind.kind T.bottom
    Simplify.decl.Bound_parameter.var_and_uid
    Simplify.decl.Bound_var.create Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    Simplify.decl.Name.var T.kind T.Typing_env.add_equation
    T.unknown_with_subkind Simplify.decl.Alloc_mode.For_types.unknown
    (fun extra denv params =>
       Simplify.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params)
    (fun extra t params =>
       Simplify.env.Downwards_env.add_parameters_with_unknown_types
         extra None None t params)
    unknown_modes_map unknown_modes_map_text unknown_types_map2
    unknown_types_map2_text unknown_typed_fold unknown_typed_fold_text denv
    params' tenv params kinds s.

(* The premise is equivalent to its parts: [unknown_types_groups], [ok] at the
   state of the call, that this state holds the environment and the
   parameters, and [unknown_types_start]. *)
Definition port_unknown_types_premise_parts_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

(* At the states of record, for either value of [extra], from a state at which
   [port_unknown_types_premise] holds, at every fuel: if the function returns,
   the typing environment of the text of the environment returned has, at the
   state after, a reading [tenv'] with [params_typed]. The proof is
   [unknown_types_machine] (SimplifyJoinUnknownTypesStatesProofs.v). *)
Definition unknown_types_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (extra : bool) (denv : denv_t) (params' : bps_t) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (n : nat) (s : ocaml_state),
    port_unknown_types_premise (record_states starts) Rs X Xs J tv vr tnm
      nmr Vs denv params' tenv params kinds s ->
    (* CR-someday mshinwell: The statement is about calls with neither
       optional argument. It leaves out calls with allocation modes or a name
       mode, such as the one in Simplify_set_of_closures.v, line 78. *)
    wp
      (Simplify.decl.Downwards_env.add_parameters_with_unknown_types
         extra None None denv params')
      (fun denv' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (port_de_te Xs s' denv') tenv'
           /\ params_typed tenv params kinds tenv')
      any_exn n s.
