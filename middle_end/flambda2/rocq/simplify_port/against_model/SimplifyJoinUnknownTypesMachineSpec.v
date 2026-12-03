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


(* THE PARAMETERS OF A
   CONTINUATION AT THE UNKNOWN TYPES OF THEIR SUBKINDS
   ([DE.add_parameters_with_unknown_types], called with neither of
   its optional arguments): THE WHOLE PREMISE OF ITS STATEMENT, AS ONE
   DEFINITION OVER A MACHINE AND OVER CODES
   ([gunknown_types_premise]), with what the unit adds: THE FOUR
   CLAIMS OF TEXT ([gunknown_types_text_claims]) and THE NEST OF WHAT
   IS ASKED OF THE CALLS ([gunknown_types_asks_calls]). NOTHING IS
   PROVED HERE, AND NO STATEMENT IS IN THIS FILE: the statement is of
   Simplify's Rocq text (SimplifyJoinUnknownTypesStatesSpec.v),
   because its proof has to walk the text of the function; over a
   machine there is the premise only, so that an Example can show
   the whole of it at one toy machine. NO SUCH EXAMPLE IS BUILT.

   THE STATEMENT IS PROVED WITH THIS PREMISE
   (SimplifyJoinUnknownTypesStatesProofs.v: the walk of the text).
   NO PART OF THE PREMISE WAS CHANGED FOR THE FIRST PROOF: the
   definitions of this file were those of the first stop of this
   unit (unknown-types-codes-1), where no proof had walked the
   text. TWO DEFINITIONS WERE CHANGED AFTER THAT PROOF, and the
   statement is proved again with them: [gunknown_types_groups]
   takes the claim of an equation without its part on the simples
   at the normal name mode, and [gunknown_fold_asks_calls] asks
   that part of each of its equations (THE PREMISE OF THE SIMPLES,
   below).
   (The unit before the codes, unknown-types-states-3, is proved
   too. This premise is made of the parts of its premises, in the
   forms of this kit, AND ASKS LESS IN FOUR PLACES: the law that the
   view of the names follows the states is not here; the nest is
   asked from the states that follow the state of the call, not
   from every state of record; each of the three claims of text of
   a function of lists is of one family of functions, not of every
   function; the definition is one field of [gdefinitions_claims], with
   one witness, not several fields of every reading. The proof
   needed no more in any of the four. THE PREMISE OF THE SIMPLES IS
   NOT COMPARED WITH THAT UNIT HERE.) THE PROOF DOES NOT USE THREE
   OF THE FIVE CLAIMS OF THE PARAMETERS (the name of a parameter,
   the kind of a kind with a subkind, the bottom type of a kind):
   the group is taken whole.

   WHAT THE PREMISE IS MADE OF.
   - [gunknown_types_groups], the laws and the claims, ELEVEN PARTS:
     * THE LAW OF THE READINGS ([gtype_env_follow], of the kit): the
       reading of a type held and the readings of an environment
       held are the same at a later state;
     * ONE LAW OF THE TEXT: the record of the text of an environment
       held is held ([creading_held], of the kit, of [de_text]);
     * THE VIEW OF THE TABLE OF VARIABLES FOLLOWS THE STATES
       ([gview_follows], of the kit);
     * THE READING OF A VARIABLE AT A STATE IS THE READING THROUGH THE
       VIEW ([gvariables_by_view], SimplifyJoinDefineMachineSpec.v);
     * THE CLAIMS OF A DEFINITION ([gdefinitions_claims],
       SimplifyDefinitionsMachineSpec.v) and OF THE NAME OF A
       VARIABLE AND THE KIND OF A TYPE ([gname_kind_claims],
       SimplifyNameKindMachineSpec.v): THE TWO GROUPS OF THOSE FILES,
       those files by the bytes of the unit binding-codes-7;
     * THE CLAIMS OF THE PARAMETERS ([gparameter_claims],
       SimplifyJoinParametersMachineSpec.v) and OF THE VARIABLE OF A
       PARAMETER ([gparam_variable_claims],
       SimplifyJoinDefineMachineSpec.v);
     * THE CLAIM OF AN EQUATION WITHOUT THE SIMPLES
       ([gequation_sound_claims], SimplifyTermsCallsSpec.v: there
       is a reading of the answer, at the state after, that loses
       no valuation in which the name has a value of the type; IT
       SAYS NOTHING OF WHAT MAY OCCUR IN TERMS) and THE CLAIMS OF
       THE UNKNOWN TYPE OF A SUBKIND ([gsubkind_claims],
       SimplifyEnvironmentsMachineSpec.v);
     * THE FOUR CLAIMS OF TEXT.
     ASSUMED, each of the eleven. No group is defined in this file
     but the last.
   - Of the state [s] of the call: [gok]; that it holds the
     environment and the parameters; and THE START
     ([gunknown_types_start]): the typing environment of the text of
     the environment reads as [tenv]; the parameters read
     ([gparams_read_at], SimplifyJoinEquationsPremiseSpec.v: the
     variable of each through the view, at that state); of the
     model alone, [tenv] fits, the parameters are distinct, and
     [tenv] knows none of them; IF THERE IS A PARAMETER, THE WIDTH OF
     THE MACHINE OF THE RECORD OF THE TEXT IS THE 64-BIT ONE; and THE
     NEST.

   THE NEST ([gunknown_types_asks_calls]): WHAT IS ASKED OF THE CALLS,
   FROM THE STATES THAT FOLLOW THE STATE OF THE CALL. IT IS NO RECORD
   OF ONE RUN, and it does not say that a call returns. It is the
   landed [unknown_types_asks] (SimplifyJoinUnknownTypesSpec.v), each
   call asked from the states with [gok] that follow the state in
   which the call before it ended and that hold its input
   ([glater_ok]); the landed one asks each with every fuel and from
   every state. (The landed nest asks the modes of the declared map
   as one call; this one, as the unit before the codes, of the
   calls that make them, one for each parameter.)
   - Wherever the calls that make one unknown allocation mode for
     each parameter return ([gunknown_modes_made_calls]);
   - and wherever, for each parameter and its mode in turn, the two
     calls that make its type return ([gunknown_types_made_calls]:
     the kind with a subkind of the parameter; the unknown type of
     it at that mode and at the width of the record of the text,
     read at the state of the call);
   - for each parameter and its type in turn
     ([gunknown_fold_asks_calls]), wherever the seven calls on which
     its equation depends return (the variable of the parameter;
     the bound variable made of it at the normal mode; the kind of
     the type; the bound name of the bound variable; the definition
     in the typing environment reached; the variable of the bound
     variable; its name): THE EQUATION OF THE TYPE ON THAT NAME, in
     the environment that the definition answered, KEEPS
     ([gequation_keeps_calls], SimplifyEquationClaimsSpec.v), KEEPS
     THE SIMPLES AT THE NORMAL NAME MODE ([gequation_terms_calls],
     SimplifyTermsCallsSpec.v) AND ADDS NO NAME
     ([gequation_adds_no_name_calls],
     SimplifyJoinEquationsMachineSpec.v); and so on, from the
     environment that the equation answers, after the state after
     the equation.
   THE PREMISE OF THE SIMPLES, IN THE NEST. It was a part of the
   claim of an equation that the statement took, at every state
   with [gok], of one reading ([g_equation_ok],
   SimplifyEquationClaimsSpec.v, which has it still); the statement
   takes [gequation_sound_claims], which is without it, in its
   place. Here it is asked of the equations of this nest only: of
   every reading of the environment given at the state of the
   call, where it fits and the type read fits it, and of every
   reading of the answer at the state after. README.md (the section
   "Claims that do not hold of the compiler", the entry AN EQUATION
   OR A MEET AFTER THE CURRENT UNIT CHANGES) records an equation,
   at a state in which the current unit is not the unit of a
   variable, that returns with that variable at the name mode of
   types: under a reading of that entry's coverage, which gives
   the variable its modes, the premise is not met at such a call.
   NOTHING SHOWS IT OF THE EQUATIONS OF THIS FUNCTION IN A RUN OF THE
   COMPILER. Tested: by a count on runs, which found no call against
   it where it asked it and which is not the premise: the paragraph
   WHAT A COUNT ON RUNS FOUND AT THE EQUATION, below. REACH IS NOT
   GAINED BY THIS CHANGE: what was a part of a claim is a premise
   on calls.
   The nest follows the calls whose answers the equation is made of.
   The other calls of the text (those on the replay history, on the
   variables defined by scope and at the toplevel, the comparison of
   the lengths of the two lists) are not in the premise at all.
   WHAT A COUNT ON RUNS FOUND AT THE EQUATION, of the premise of the
   simples. A COUNT IS NOT THE PREMISE. It is the count that the
   head of SimplifyJoinEquationsMachineSpec.v describes at the words
   WHAT A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP (the eight
   sets of programs, the flags, what was compared and in which
   three ways, the sample of the slow test, what was not recorded),
   AT ONE CALL MORE: the equation of a parameter in [add_variable0]
   (middle_end/flambda2/simplify/env/downwards_env.ml 425), WHERE
   THE FUNCTION IS CALLED ON THE PATH OF NO JOIN (join_points.ml
   415). EACH ROW HAS THE FOUR N-WAY SETS FIRST AND, AFTER "||", THE
   FOUR DEFAULT SETS, each four in the order of that head: the
   tests with no level given, and at -O3; the standard library with
   no level given, and at -O3.
   Calls that answered an environment:
     518 | 0 | 286 | 0 || 518 | 0 | 286 | 0
   AT -O3 NO CALL IS ON THAT PATH: there the flag of the join at
   join points is set (driver/oxcaml_flags.ml: 283, in the record
   of -O2, from which the record of -O3 is made, 288 to 291; 207 by
   default), and the text takes the path with a join
   (join_points.ml 399 to 404).
   A NAME LOST OR ADDED: at no call, in every set, by the compiler's
   own membership, by the reading of the count and by its second
   form.
   WHERE THE TEST ASKED THE PREMISE (every guard tested and held,
   the test of [typing_env_fits] among them) and no name differed,
   by the reading and by its second form alike:
     362 | 0 | 8 | 0 || 362 | 0 | 8 | 0
   Outside the sample of the slow test, every guard that was tested
   held, the test of [typing_env_fits] was not made and no name
   differed, by either, at
     152 | 0 | 69 | 0 || 152 | 0 | 69 | 0
   calls. At the other calls, by the reading, a guard that is tested
   fails: the environment given or a type given does not read (it
   has a type of arrays, which the model has not):
     4 | 0 | 209 | 0 || 4 | 0 | 209 | 0
   THE CASE THAT README.md RECORDS WAS NOT MET IN THESE RUNS: at no
   call of this equation on that path does the environment given
   have a variable of another compilation unit, and neither the
   name of the equation nor a name in the type given is one. So the
   count says nothing of that case.
   THE FUNCTION HAS OTHER CALLERS, AND THERE NOTHING WAS ASKED: the
   equation returned at
     2134 | 2254 | 12461 | 13158 || 2134 | 2254 | 12461 | 13158
   calls of the function from another place than that path.
   WHAT THE COUNT DOES NOT SHOW: the premise. The premise is of
   every reading and of every state that follows the anchor; the
   count is of one reading and of its second form, at the calls of
   these runs on one path.

   THE READINGS OF THE TEXT. [de_text], of a state: an environment
   as the record of its text. [det_te] and [det_mw], of no state:
   the typing environment and the width of the machine of that
   record, two projections.

   THE FOUR CLAIMS OF TEXT, each in the form that reads the answer at
   the state after ([greturns_as_text],
   SimplifyReturnsAsTextSpec.v: A FORM LOCAL TO MY UNITS, not the
   kit's), asked only from the states with [gok] that hold the
   inputs, and only where the call returns:
   - the call returns as its text on the record of the text of the
     environment;
   - THREE FUNCTIONS OF LISTS, EACH GIVEN A FUNCTION BY THE TEXT, return
     as the function gone through from the first element on: the
     map that makes the allocation modes; the map of two lists that
     makes the types; the fold of two lists that defines the
     parameters and gives them their types. OVER A MACHINE THE EIGHT
     COMPUTATIONS ARE GIVEN: a machine has no [bind]. At Simplify's
     Rocq text each of the three is the declared function of lists
     AT THE ONE FAMILY OF FUNCTIONS THAT THE TEXT GIVES IT.
   WHAT CHANGED AGAINST THE FORM BEFORE THE CODES: the three claims
   were OF EVERY STATE, EVERY TYPE AND EVERY FUNCTION, with no guard.
   Each is now of that one family, from the states with [gok] that
   hold the inputs.

   NOT IN THIS FILE: the instances at Simplify's Rocq text and the
   statement (SimplifyJoinUnknownTypesStatesSpec.v); its proof
   (SimplifyJoinUnknownTypesStatesProofs.v); an Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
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

  (* WHAT IS ASKED OF THE ALLOCATION MODES MADE, one for each element of
     a list, from the states that follow [s0]: wherever the call that
     makes an unknown mode returns, the same is asked of the elements
     after it, from the state after; and [asked] is asked of the
     modes that the calls returned, in their order, and of the state
     after the last. *)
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

  (* WHAT IS ASKED OF THE TYPES MADE for the parameters and their
     allocation modes, pair by pair, at a width, from the states that
     follow [s0]: wherever the call that gives the kind with a
     subkind of a parameter returns, and wherever the call that then
     gives the unknown type of it, at the mode and the width,
     returns, the same is asked of the pairs after it; and [asked] is
     asked of the types that the calls returned, in the order of the
     parameters, and of the state after the last. For two lists of
     two lengths it asks nothing. *)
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

  (* WHAT IS ASKED OF THE CALLS FOR THE PARAMETERS, FROM THE TYPES ON,
     from the states that follow [s0]. The calls for one parameter
     and its type, from the typing environment [te]: the variable of
     the parameter; the bound variable made of it at the normal
     mode; the kind of the type; the bound name of the bound
     variable; the definition in [te]; the variable of the bound
     variable; its name. Then the equation of the type on that name,
     in the environment that the definition answered, is asked that
     it keeps, that it keeps the simples at the normal name mode
     ([gequation_terms_calls], SimplifyTermsCallsSpec.v) and that it
     adds no name; and the next pair is asked from the environment
     that the equation answers, after the state after the equation.
     For two lists of two lengths it asks nothing more. *)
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
  (* The readings of the text. *)
  Variable de_text : m_state MC -> El denv_c -> El det_c.
  Variable det_te : El det_c -> El te_c.
  Variable det_mw : El det_c -> El mw_c.
  (* The calls of the group of the parameters. *)
  Variable to_list : El bps_c -> m_comp MC (list (El bp_c)).
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  (* The call of the variable of a parameter. *)
  Variable var_and_uid : El bp_c -> m_comp MC (El var_c * El uid_c).
  (* The calls of the group of a definition. *)
  Variable bv_create :
    El var_c -> El uid_c -> Mode -> m_comp MC (El bvar_c).
  Variable bv_var : El bvar_c -> m_comp MC (El var_c).
  Variable bv_name_mode : El bvar_c -> m_comp MC Mode.
  Variable create_var : El bvar_c -> m_comp MC (El bname_c).
  Variable add_definition :
    El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c).
  (* The calls of the name of a variable and of the kind of a type. *)
  Variable name_var : El var_c -> m_comp MC (El nm_c).
  Variable type_kind : El ty_c -> m_comp MC (El kd_c).
  (* The calls of an equation, of the unknown type of a subkind and of
     an unknown allocation mode. *)
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable mode_unknown : unit -> m_comp MC (El am_c).
  (* The call and its text. *)
  Variable add_unknown :
    bool -> El denv_c -> El bps_c -> m_comp MC (El denv_c).
  Variable add_unknown_text :
    bool -> El det_c -> El bps_c -> m_comp MC (El det_c).
  (* The three functions of lists, each at the function that the text
     gives it, and each gone through from the first element. *)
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

  (* THE FOUR CLAIMS OF TEXT. *)
  Record gunknown_types_text_claims : Prop := {
    (* The call, where it returns from a state that holds the
       environment and the parameters, returns as its text: the text
       on the record of the text of the environment, read at the
       state of the call, returns the record of the text of the
       environment answered, read at the state after. *)
    (* ASSUMED. At Simplify's Rocq text: the text is
       env/Downwards_env.v 1069 to 1099, with 1034 to 1060
       ([add_parameters]), 917 to 926 ([add_variable0]) and 439 to
       487 ([define_variable0]), which it calls; the original:
       simplify/env/downwards_env.ml 506 to 524, with 488 to 504, 422
       to 426 and 196 to 232. Tested, of the claim
       [text_de_add_parameters_with_unknown_types] of every state,
       outside this tree (test 61, 27 November 2026, on inputs built
       by hand): the compiler's function against the text, the same
       outcome on 600 inputs (on 360 of them an exception is caught
       on both; the state after is not compared); a control differs
       on 192 of 192. EVERY TEST WAS OF ONE STATE AND ONE READING: none
       read the answer by a reading of the state after. *)
    g_add_unknown_as_text :
      forall (extra : bool) (denv : El denv_c) (params' : El bps_c),
        greturns_as_text St (denv, params') (add_unknown extra denv params')
          (fun s' denv' => de_text s' denv')
          (fun s => add_unknown_text extra (de_text s denv) params');
    (* The map that makes the allocation modes, where it returns from
       a state that holds the list, returns as the map from the first
       element, with the same fuel. *)
    (* ASSUMED. At Simplify's Rocq text: read, stdlib/list.ml 86 to
       94. Tested, of the claim [map_inv] of every state, outside
       this tree (the same test): it holds on 6 lists; a control
       differs on 4 of 4. Not tested: that the calls are made in the
       order of the list; the state after. THE WORDS OF THAT TEST DO
       NOT SAY THAT THE FUNCTION OF THE TEXT WAS AMONG THOSE TESTED. *)
    g_modes_map_as_text :
      forall l : list (El bp_c),
        greturns_as_text St l (modes_map l) (fun _ r => r)
          (fun _ => modes_map_text l);
    (* The map of two lists that makes the types, where it returns
       from a state that holds the width and the two lists, returns
       as the map from the first elements. *)
    (* ASSUMED. At Simplify's Rocq text: read, stdlib/list.ml 136 to
       146 (stdlib/listLabels.ml includes that file). Tested, of the
       claim [map2_inv] of every state, outside this tree (the same
       test): it holds on 36 pairs of lists (the function returns on
       the 6 pairs of one length and on no pair of two lengths); a
       control differs on 4 of 4. Not tested: the order of the calls;
       the state after. THE WORDS OF THAT TEST DO NOT SAY THAT THE
       FUNCTION OF THE TEXT WAS AMONG THOSE TESTED. *)
    g_types_map2_as_text :
      forall (width : El mw_c) (l : list (El bp_c)) (modes : list (El am_c)),
        greturns_as_text St (width, l, modes) (types_map2 width l modes)
          (fun _ r => r) (fun _ => types_map2_text width l modes);
    (* The fold of two lists that defines the parameters and gives
       them their types, where it returns from a state that holds the
       record of the text and the two lists, returns as the fold from
       the first elements. *)
    (* ASSUMED. At Simplify's Rocq text: read, stdlib/list.ml 164 to
       168. Tested, of the claim [fold_left2_inv] of every state,
       outside this tree (the same test): it holds on 36 pairs of
       lists; a control differs on 4 of 4. Not tested: the order of
       the calls; the state after. THE WORDS OF THAT TEST DO NOT SAY
       THAT THE FUNCTION OF THE TEXT WAS AMONG THOSE TESTED. *)
    g_typed_fold_as_text :
      forall (extra : bool) (t : El det_c) (l : list (El bp_c))
        (tys : list (El ty_c)),
        greturns_as_text St (t, l, tys) (typed_fold extra t l tys)
          (fun _ r => r) (fun _ => typed_fold_text extra t l tys)
  }.

  (* WHAT THE STATEMENT TAKES OF THE LAWS AND OF THE CLAIMS. *)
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

  (* THE NEST, of the state [s] of the call: the modes; then the
     types, at the width of the record of the text of the
     environment, read at [s]; then the fold over the parameters and
     those types, from the typing environment of that record. *)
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

  (* THE START, of the state [s] of the call: the typing environment
     of the text of the environment reads; the parameters read; of
     the model alone, the environment fits, the parameters are
     distinct, and the environment knows none of them; if there is a
     parameter, the width of the machine of the record of the text
     is the 64-bit one; and the nest. *)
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
    /\ (params <> [] -> det_mw (de_text s denv) = mw64)
    /\ gunknown_types_asks_calls denv params' s.

  (* THE WHOLE PREMISE, of the inputs of a call and of the state [s] of
     that call. *)
  Definition gunknown_types_premise (denv : El denv_c) (params' : El bps_c)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (s : m_state MC)
      : Prop :=
    gunknown_types_groups
    /\ gok St s
    /\ gheld St s (denv, params')
    /\ gunknown_types_start denv params' tenv params kinds s.

End Unknown_types_premise.
