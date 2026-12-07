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

(* CR mshinwell: [gunknown_types_made_calls] and
   [gunknown_fold_asks_calls] ask the calls of
   [DE.add_parameters_with_unknown_types] for each parameter in the
   order of the compiler's text. It is a predicate of these proofs, and
   not a transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more
   credits owed? *)

(* [DE.add_parameters_with_unknown_types] adds the parameters of a continuation
   to an environment at the unknown types of their subkinds. This file defines
   [gunknown_types_premise], the whole premise of the statement about that
   function called with neither of its optional arguments, over a machine and
   over codes, whose values have the types that [El] gives. The statement, at
   the Rocq text of Simplify, is in SimplifyJoinUnknownTypesStatesSpec.v; it is
   proved with this premise in SimplifyJoinUnknownTypesStatesProofs.v. This file
   has no theorem and follows no file of the compiler. README.md explains the
   terms reading, contract, model and Rocq text of Simplify.

   The record of states [St] says which states satisfy [gok], what a state
   holds ([gheld]) and which states follow another ([gstays]). The premise of
   a call at the state [s] is made of:
   - [gunknown_types_groups]: laws of the readings and of the states, six
     groups of contracts of other files, and [gunknown_types_text_claims],
     whose four fields are unproved claims;
   - [gok] at [s], and that [s] holds the environment and the parameters;
   - [gunknown_types_start]: readings of the inputs at [s], premises on them
     in the model, and [gunknown_types_asks_calls], premises on the calls
     that the function makes, from the states that follow [s].
   Where readings of the inputs of an equation of the function satisfy
   [typing_env_fits] and [type_fits], the premise asks that every reading of
   the environment returned have the simples of the environment given at the
   normal name mode, and no other ([gequation_terms_calls]). The contract
   [gequation_sound_claims] is without that part. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyDefinitionsMachineSpec
  SimplifyNameKindMachineSpec SimplifyReturnsAsTextSpec
  SimplifyJoinDefineMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The three nests of what is asked of the calls                         *)
(* ======================================================================== *)

Section Unknown_types_nests.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables bvar_c var_c uid_c bname_c : code.
  Variables Dacc Smp Mode : Type.
  Variable Rs :
    m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp (El bvar_c).
  Variable normal : Mode.
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable mode_unknown : unit -> m_comp MC (El am_c).
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  Variable type_kind : El ty_c -> m_comp MC (El kd_c).
  Variable name_var : El var_c -> m_comp MC (El nm_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).

  (* Premises on the calls of [mode_unknown], one for each element of [l]:
     each call is asked from the states with [gok] that hold its input and
     follow the state in which the call before it ended, or [s0] for the
     first ([glater_ok]). Wherever they return, [asked] holds of the modes,
     in order, and of the state after the last. *)
  Fixpoint gunknown_modes_made_calls {A : Type} (l : list A)
      (asked : list (El am_c) -> m_state MC -> Prop) (s0 : m_state MC)
      {struct l} : Prop :=
    match l with
    | [] => asked [] s0
    | _ :: l' =>
      glater_ok St s0 tt (mode_unknown tt)
        (fun _ mode s1 =>
           gunknown_modes_made_calls l'
             (fun modes s => asked (mode :: modes) s) s1)
    end.

  (* The same for the calls that make the type of each parameter at its
     allocation mode and at [width]: [kind] gives its kind with a subkind,
     and [unknown_with_subkind] the unknown type of that kind. For two lists
     of different lengths it asks nothing. *)
  Fixpoint gunknown_types_made_calls (width : El mw_c)
      (params : list (El bp_c)) (modes : list (El am_c))
      (asked : list (El ty_c) -> m_state MC -> Prop) (s0 : m_state MC)
      {struct params} : Prop :=
    match params, modes with
    | [], [] => asked [] s0
    | param :: params, mode :: modes =>
      glater_ok St s0 param (kind param)
        (fun _ ks s1 =>
           glater_ok St s1 (Some mode, width, ks)
             (unknown_with_subkind (Some mode) width ks)
             (fun _ ty s2 =>
                gunknown_types_made_calls width params modes
                  (fun tys s => asked (ty :: tys) s) s2))
    | _, _ => True
    end.

  (* The same for the calls that define each parameter in the typing
     environment [te] and give it its type. Each equation of a type on the
     name of a parameter is asked to satisfy [gequation_keeps_calls],
     [gequation_terms_calls] and [gequation_adds_no_name_calls], and the
     fold goes on with the next pair from the environment that the equation
     returns. *)
  Fixpoint gunknown_fold_asks_calls (te : El te_c) (params : list (El bp_c))
      (tys : list (El ty_c)) (s0 : m_state MC) {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      glater_ok St s0 param (var_and_uid param)
        (fun _ vu s1 =>
           glater_ok St s1 (fst vu, snd vu)
             (bv_create (fst vu) (snd vu) normal)
             (fun _ bv s2 =>
                glater_ok St s2 ty (type_kind ty)
                  (fun _ k s3 =>
                     glater_ok St s3 bv (create_var bv)
                       (fun _ the_name s4 =>
                          glater_ok St s4 (te, the_name, k)
                            (add_definition te the_name k)
                            (fun _ te1 s5 =>
                               glater_ok St s5 bv (bv_var bv)
                                 (fun _ v s6 =>
                                    glater_ok St s6 v (name_var v)
                                      (fun _ nm s7 =>
                                         gequation_keeps_calls O El_o O1
                                           El_o1 MC St te_c nm_c ty_c Rs
                                           add_equation te1 nm ty s7
                                         /\ gequation_terms_calls O El_o O1
                                              El_o1 MC St te_c nm_c ty_c Rs
                                              add_equation te1 nm ty s7
                                         /\ gequation_adds_no_name_calls O
                                              El_o O1 El_o1 MC St te_c ty_c
                                              nm_c Dacc Smp (El bvar_c) Rs
                                              add_equation te1 nm ty s7
                                         /\ glater_ok St s7 (te1, nm, ty)
                                              (add_equation te1 nm ty)
                                              (fun _ te' s8 =>
                                                 gunknown_fold_asks_calls
                                                   te' params tys s8))))))))
    | _, _ => True
    end.

End Unknown_types_nests.

(* ======================================================================== *)
(* 2. The whole premise                                                     *)
(* ======================================================================== *)

Section Unknown_types_premise.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bps_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables dacc_c smp_c bvar_c : code.
  (* The codes of an environment and of the record of its text; of a
     variable, of a debugging identifier and of a bound name. *)
  Variables denv_c det_c var_c uid_c bname_c : code.
  Variables Dv Dn Mode : Type.
  Variable Rs :
    m_state MC ->
    greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c).
  Variable Jr : gparam_readings (El bps_c) (El bp_c) (El var_c) (El ks_c).
  Variable tv : gtable_view MC (El var_c) Dv.
  Variable vr : Dv -> variable -> Prop.
  Variable tn : gtable_view MC (El nm_c) Dn.
  Variable nr : Dn -> FlambdaTypeGrammar.name -> Prop.
  Variable Vs : m_state MC -> El var_c -> variable.
  Variable subkind_of : El ks_c -> option (flambda_kind * param_subkind).
  Variable kind_of : El kd_c -> flambda_kind.
  Variable normal : Mode.
  Variable mw64 : El mw_c.
  (* [de_text] gives, at a state, the record of the text of an
     environment; [det_te] and [det_mw] give the typing environment and the
     machine width of such a record. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  Variable det_mw : El det_c -> El mw_c.
  (* The calls of [gparameter_claims]. *)
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  (* The call of [gparam_variable_claims]. *)
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  (* The calls of [gdefinitions_claims]. *)
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  (* The calls of [gname_kind_claims]. *)
  Variable name_var : El var_c -> m_comp MC (El nm_c).
  Variable type_kind : El ty_c -> m_comp MC (El kd_c).
  (* The calls that add an equation, give the unknown type of a subkind and
     make an unknown allocation mode. *)
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable mode_unknown : unit -> m_comp MC (El am_c).
  (* The function and its text. *)
  Variable add_unknown :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  Variable add_unknown_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  (* The three functions of lists that the text calls, each at the function
     that the text gives it, and their texts, which go through the lists from
     the first element. *)
  Variable modes_map : list (El bp_c) -> m_comp MC (list (El am_c)).
  Variable modes_map_text : list (El bp_c) -> m_comp MC (list (El am_c)).
  Variable types_map2 :
    El mw_c -> list (El bp_c) -> list (El am_c) ->
    m_comp MC (list (El ty_c)).
  Variable types_map2_text :
    El mw_c -> list (El bp_c) -> list (El am_c) ->
    m_comp MC (list (El ty_c)).
  Variable typed_fold :
    bool -> El det_c -> list (El bp_c) -> list (El ty_c) ->
    m_comp MC (El det_c).
  Variable typed_fold_text :
    bool -> El det_c -> list (El bp_c) -> list (El ty_c) ->
    m_comp MC (El det_c).

  (* The claims of text. Each has the form [greturns_as_text]
     (SimplifyReturnsAsTextSpec.v): from a state with [gok] that holds the
     inputs, if the call returns an answer [a] at the state [s'], its text
     returns [read s' a] at [s'], with the same fuel. *)
  Record gunknown_types_text_claims : Prop := {
    (* [add_unknown] returns as [add_unknown_text] on the record of the text
       of the environment at the state of the call. At the Rocq text of
       Simplify the text is env/Downwards_env.v lines 1069 to 1099, with
       [add_parameters] (1034 to 1060), [add_variable0] (917 to 926) and
       [define_variable0] (439 to 487), which follow
       simplify/env/downwards_env.ml lines 506 to 524, 488 to 504, 422 to
       426 and 196 to 232. *)
    g_add_unknown_as_text :
      forall (extra : bool) (denv : El denv_c) (params' : El bps_c),
        greturns_as_text St (denv, params') (add_unknown extra denv params')
          (fun s' denv' => de_text s' denv')
          (fun s => add_unknown_text extra (de_text s denv) params');
    (* The map that makes the allocation modes returns as [modes_map_text].
       Evidence: stdlib/list.ml lines 86 to 94. *)
    g_modes_map_as_text :
      forall l : list (El bp_c),
        greturns_as_text St l (modes_map l) (fun _ r => r)
          (fun _ => modes_map_text l);
    (* The map of two lists that makes the types returns as
       [types_map2_text]. Evidence: stdlib/list.ml lines 136 to 146, which
       stdlib/listLabels.ml includes. *)
    g_types_map2_as_text :
      forall (width : El mw_c) (l : list (El bp_c)) (modes : list (El am_c)),
        greturns_as_text St (width, l, modes) (types_map2 width l modes)
          (fun _ r => r) (fun _ => types_map2_text width l modes);
    (* The fold of two lists that defines the parameters and gives them their
       types returns as [typed_fold_text]. Evidence: stdlib/list.ml lines 164
       to 168. *)
    g_typed_fold_as_text :
      forall (extra : bool) (t : El det_c) (l : list (El bp_c))
        (tys : list (El ty_c)),
        greturns_as_text St (t, l, tys) (typed_fold extra t l tys)
          (fun _ r => r) (fun _ => typed_fold_text extra t l tys)
  }.

  (* The laws and the groups of contracts that the premise takes. The
     readings of a type and of an environment held do not change at the
     states that follow ([gtype_env_follow]), and those states keep the
     entries of the table of variables ([gview_follows]). *)
  Definition gunknown_types_groups : Prop :=
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St denv_c det_c de_text
    /\ gview_follows St tv
    /\ gvariables_by_view O El_o O1 El_o1 MC St Vs tv vr
    /\ gdefinitions_claims O El_o O1 El_o1 MC St te_c bvar_c var_c uid_c
         bname_c kd_c Rs Vs kind_of normal bv_create bv_var bv_name_mode
         create_var add_definition
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c var_c kd_c Rs tn nr Vs
         kind_of name_var type_kind
    /\ gparameter_claims O El_o O1 El_o1 MC St bps_c bp_c ks_c kd_c Rs Jr tv
         vr tn nr subkind_of kind_of to_list name kind kind_of_subkind
         bottom
    /\ gparam_variable_claims O El_o O1 El_o1 MC St bps_c bp_c ks_c Jr
         var_and_uid
    /\ gequation_sound_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
         add_equation
    /\ gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of
         mw64 unknown_with_subkind
    /\ gunknown_types_text_claims.

  (* The premises on the calls, from the state [s] of the call: the modes,
     then the types at the machine width of the record of the text of [denv]
     at [s], then the definitions and the equations, from the typing
     environment of that record. *)
  Definition gunknown_types_asks_calls (denv : El denv_c)
      (params' : El bps_c) (s : m_state MC) : Prop :=
    gunknown_modes_made_calls O El_o O1 El_o1 MC St am_c mode_unknown
      (r_params Jr params')
      (fun modes s1 =>
         gunknown_types_made_calls O El_o O1 El_o1 MC St ty_c bp_c ks_c mw_c
           am_c kind unknown_with_subkind (det_mw (de_text s denv))
           (r_params Jr params') modes
           (fun tys s2 =>
              gunknown_fold_asks_calls O El_o O1 El_o1 MC St te_c ty_c bp_c
                nm_c kd_c bvar_c var_c uid_c bname_c (El dacc_c) (El smp_c)
                Mode Rs normal var_and_uid bv_create bv_var create_var
                add_definition type_kind name_var add_equation
                (det_te (de_text s denv)) (r_params Jr params') tys s2)
           s1)
      s.

  (* The start, at the state [s] of the call. [tenv] is a reading of the
     typing environment of the record of the text of [denv], and the
     parameters have the readings [params] and [kinds] ([gparams_read_at]).
     [tenv] satisfies [typing_env_fits] and does not bind the parameters,
     which are distinct. If there is a parameter, the machine width of the
     record is [mw64], the width of 64 bits. Last,
     [gunknown_types_asks_calls] holds. *)
  Definition gunknown_types_start (denv : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    r_env (Rs s) (det_te (de_text s denv)) tenv
    /\ gparams_read_at O El_o O1 El_o1 MC bps_c bp_c ks_c (El var_c) Dv Jr
         tv vr subkind_of s params' params kinds
    /\ typing_env_fits tenv
    /\ NoDup params
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         params
    (* CR-someday mshinwell: When there is a parameter, this premise leaves
       out runs whose machine width is not 64 bits. *)
    /\ (params <> [] -> det_mw (de_text s denv) = mw64)
    /\ gunknown_types_asks_calls denv params' s.

  (* The whole premise, of the inputs of a call and of its state [s]. *)
  Definition gunknown_types_premise (denv : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    gunknown_types_groups
    /\ gok St s
    /\ gheld St s (denv, params')
    /\ gunknown_types_start denv params' tenv params kinds s.

End Unknown_types_premise.
