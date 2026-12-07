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

(* This file defines [gneed_meet_binds_premise], the premise of the
   statement about [Unary_int_arith.simplify] in its branch where the
   prover answers [Need_meet]. It is one conjunction, over a machine and
   over codes, of conditions on the inputs of a call of the Rocq text and
   on the state [s] of that call; the statement over a machine takes it as
   its one premise. Its instance at the machine of the text, and the
   statement, are in SimplifyUnaryArithBindsFullStatesSpec.v; it holds on a
   toy machine in SimplifyUnaryArithBindsFullJointExample.v. README.md
   explains the terms reading, codes, over a machine, the form of the
   states, claim of text and nest of premises on calls.

   The conjunction takes from [gbinding_premise]
   (SimplifyBindingMachineSpec.v) its laws of the states, its claims of
   text and its claims about calls. It adds the four claims of
   [gneed_meet_binds_claims], which are unproved, and [gprover_keeps]:
   every call of the prover keeps the states. It asks
   [binding_model_premises] at the model's unknown type of the kind
   [kind_of_siof kind]. The state [s] has [gok] and holds the inputs. At
   every later state with [gok] that holds [dacc], [tenv] is a reading of
   the typing environment of [dacc]; at every later state with [gok] that
   holds [term], [d] is a reading of [term]. Last, the conjunction asks
   [gbound_variable_reads] of the bound variable and [x_m], at the normal
   name mode, and [gneed_meet_answered] of the calls of [typing_env] and
   [prover]. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec SimplifyUnaryMachineSpec
  SimplifyUnaryArithBindsMachineSpec.
Import ListNotations.

Section Need_meet_binds_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes of [gbinding_premise], then those of a term, of the kind of
     the module and of the prover's answer. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c named_c siof_c ans_c : code).
  Context (ND Mode Res : Type).
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  Context (normal : Mode).
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  Context (da_denv : El dacc_c -> m_comp MC (El denv_c))
    (de_typing_env : El denv_c -> m_comp MC (El te_c))
    (da_add_variable :
       El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
    (da_add_variable_text :
       El dat_c -> El bvar_c -> El ty_c -> m_comp MC (El dat_c))
    (de_add_variable :
       El denv_c -> El bvar_c -> El ty_c -> m_comp MC (El denv_c))
    (de_add_variable_text :
       El det_c -> El bvar_c -> El ty_c -> m_comp MC (El det_c)).
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).
  (* The readings of a kind, of the kind of the module, of a result and of
     a term, and the calls of the branch. *)
  Context (kind_reads : El kd_c -> flambda_kind)
    (kind_of_siof : El siof_c -> flambda_kind)
    (result_is : Res -> El named_c -> El dacc_c -> Prop)
    (flag_is : Res -> bool -> Prop)
    (term_reads : m_state MC -> El named_c -> named -> Prop)
    (to_kind : El siof_c -> m_comp MC (El kd_c))
    (unknown : El kd_c -> m_comp MC (El ty_c))
    (unknown_then_add :
       El dacc_c -> El bvar_c -> El kd_c -> m_comp MC (El dacc_c))
    (create_unknown :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC Res)
    (typing_env : El dacc_c -> m_comp MC (El te_c))
    (prover : El te_c -> El ty_c -> m_comp MC (El ans_c))
    (need_meet : El ans_c).

  (* Four claims about the calls of the branch, each about the calls from
     states with [gok] that hold the values that [gif_returns_ok] names.
     They are stated as fields of SimplifyUnaryBindersMachineSpec.v and
     SimplifyDefinitionsMachineSpec.v. *)
  Record gneed_meet_binds_claims : Prop := {
    (* If [to_kind k] returns, its kind has the reading [kind_of_siof k]. *)
    gnb_to_kind :
      forall k : El siof_c,
        gif_returns_ok St k (to_kind k)
          (fun _ kind _ => kind_reads kind = kind_of_siof k);
    (* If [unknown k] returns, its type has, at the state after, as its
       reading the model's unknown type of the kind [kind_reads k]. *)
    gnb_type_unknown :
      forall k : El kd_c,
        gif_returns_ok St k (unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    (* Every property of what [unknown_then_add] answers holds of the
       accumulator of the result that [create_unknown] makes of the term.
       At the machine of the text, [unknown_then_add] is
       [port_unknown_then_add]: [T.unknown], then [DA.add_variable]. *)
    gnb_create_unknown_adds :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c)
        (Q : m_state MC -> El dacc_c -> m_state MC -> Prop),
        gif_returns_ok St (dacc, x, k, term) (unknown_then_add dacc x k) Q ->
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun s r s' =>
             exists dacc' : El dacc_c, result_is r term dacc' /\ Q s dacc' s');
    (* The flag of the result of [create_unknown] is false. *)
    gnb_flag :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c),
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun _ r _ => flag_is r false)
  }.

  (* The premise of the statement, on the inputs of a call of the Rocq text
     and on the state [s] of that call. *)
  Definition gneed_meet_binds_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (term : El named_c) (arg_ty : El ty_c)
      (x : El bvar_c) (kind : El siof_c) (tenv : Typing_env.t)
      (x_m : variable) (d : named) (s : m_state MC) : Prop :=
    (* the laws *)
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St dacc_c dat_c da_text
    /\ creading_held St denv_c det_c de_text
    (* the claims of text *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ gbinding_text_claims MC da_text de_text da_add_variable
         da_add_variable_text de_add_variable de_add_variable_text
    (* the claims about calls *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    /\ gneed_meet_binds_claims
    /\ gprover_keeps O El_o O1 El_o1 MC St te_c ty_c ans_c prover
    (* the model's values, at the type that the variable gets *)
    /\ binding_model_premises good good' tenv x_m
         (FlambdaTypeGrammar.unknown (kind_of_siof kind)) d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, arg_ty, x, kind)
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' dacc ->
          r_env (Rs s')
            (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c
               da_text text_denv de_te s' dacc) tenv)
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' term ->
          term_reads s' term d)
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m
    (* CR-someday mshinwell: This premise leaves out the runs in which the
       prover, called on the typing environment of [dacc], answers something
       other than [Need_meet]. *)
    /\ gneed_meet_answered O El_o O1 El_o1 MC St dacc_c te_c ty_c typing_env
         prover need_meet dacc arg_ty s.

End Need_meet_binds_premise.
