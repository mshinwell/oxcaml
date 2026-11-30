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


(* THE GROUP OF LAWS OVER A MACHINE, OVER CODES: [state_laws]
   (SimplifyStateLawsSpec.v) stated over a machine and any names of its
   opaque types, with its readings, its views and its calls as
   parameters, and the types of its values as the types of CODES that it
   takes ([gstate_laws]), so that an Example can give a toy state that
   changes, its own codes and calls that return
   (SimplifyStatesJointExample.v); the readings of numbers over a
   machine ([gnum_readings]); two forms of a reading of a group, asked
   at codes ([creading_held]: a reading gives a value held;
   [creading_follows]: a reading of a value held is the same at a later
   state); the first five fields of the group as a group of their own
   ([greadings_follow]: [readings_follow] over a machine), and two of
   them apart ([gtype_env_follow]: the reading of a type and of an
   environment), with [gstate_laws] giving the first and the first the
   second ([gstate_laws_readings_follow], [greadings_follow_type_env],
   proved); its instance of Simplify's Rocq text, the declared types by
   their codes and the declared calls by definition ([port_state_laws]:
   [T.alias_type_of], [Num.Set_.elements], [Num.Pair.Set_.elements]);
   and that the instance is [state_laws] ([state_laws_iff], proved), and
   the same of the two groups of readings ([port_readings_follow],
   [port_type_env_follow]; [readings_follow_iff], [type_env_follow_iff],
   proved). Each law is a field, in the order of [state_laws]; its text
   is that of [state_laws], a type of the group being [El] of its code.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda2_types
  Flambda_kind Int_ids Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsSpec.

(* The readings of numbers and of their sets, over a machine. *)
Record gnum_readings (Num NSet PSet : Type) : Type := {
  n_value : Num -> Z;
  n_fits : Num -> Prop;
  n_contents : NSet -> list Num;
  n_pair_contents : PSet -> list (Num * Num)
}.

Arguments n_value {Num NSet PSet} _ _.
Arguments n_fits {Num NSet PSet} _ _.
Arguments n_contents {Num NSet PSet} _ _.
Arguments n_pair_contents {Num NSet PSet} _ _.

Section Laws.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).
  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).

  (* A READING GIVES A VALUE HELD: of a value held at a state with [ok],
     the reading at that state is held there. *)
  Definition creading_held (St : gstates) (a b : code)
      (R : m_state MC -> El a -> El b) : Prop :=
    forall (s : m_state MC) (x : El a),
      gok St s -> gheld St s x -> gheld St s (R s x).

  (* A READING FOLLOWS THE STATES: of a value held, the reading at a
     later state is the reading at the earlier one. *)
  Definition creading_follows (St : gstates) (a : code) {B : Type}
      (R : m_state MC -> El a -> B) : Prop :=
    forall (s s' : m_state MC) (x : El a),
      gstays St s s' -> gheld St s x -> R s' x = R s x.

  (* The codes of the types of the group. *)
  Variables dacc_c te_c ty_c smp_c bvar_c num_c nset_c pset_c k_c : code.

  #[local] Abbreviation Dacc := (El dacc_c).
  #[local] Abbreviation Te := (El te_c).
  #[local] Abbreviation Ty := (El ty_c).
  #[local] Abbreviation Smp := (El smp_c).
  #[local] Abbreviation BVar := (El bvar_c).
  #[local] Abbreviation Num := (El num_c).
  #[local] Abbreviation NSet := (El nset_c).
  #[local] Abbreviation PSet := (El pset_c).
  #[local] Abbreviation K := (El k_c).

  (* THE READINGS FOLLOW THE STATES, over a machine: the first five
     fields of [gstate_laws], as a group of their own ([readings_follow]
     of SimplifyStatesSpec.v, over a machine). *)
  Record greadings_follow (St : gstates)
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar) : Prop := {
    gr_simple_follows :
      forall (s s' : m_state MC) (v : Smp),
        gstays St s s' -> gheld St s v ->
        r_simple (Rs s') v = r_simple (Rs s) v;
    gr_type_follows :
      forall (s s' : m_state MC) (t : Ty),
        gstays St s s' -> gheld St s t -> r_type (Rs s') t = r_type (Rs s) t;
    gr_env_follows :
      forall (s s' : m_state MC) (te : Te)
        (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
        gstays St s s' -> gheld St s te ->
        (r_env (Rs s') te tenv <-> r_env (Rs s) te tenv);
    gr_variable_follows :
      forall (s s' : m_state MC) (dacc : Dacc) (x : BVar),
        gstays St s s' -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s') dacc x = r_type_of_variable (Rs s) dacc x;
    gr_variable_type_held :
      forall (s : m_state MC) (dacc : Dacc) (x : BVar) (ty : Ty),
        gok St s -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s) dacc x = Some ty -> gheld St s ty
  }.

  (* Its two fields of a type and of an environment, named apart
     ([type_env_follow] of SimplifyStatesSpec.v, over a machine). *)
  Record gtype_env_follow (St : gstates)
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar) : Prop := {
    gte_type_follows :
      forall (s s' : m_state MC) (t : Ty),
        gstays St s s' -> gheld St s t -> r_type (Rs s') t = r_type (Rs s) t;
    gte_env_follows :
      forall (s s' : m_state MC) (te : Te)
        (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
        gstays St s s' -> gheld St s te ->
        (r_env (Rs s') te tenv <-> r_env (Rs s) te tenv)
  }.

  Record gstate_laws (St : gstates) {CD VD : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (Ns : m_state MC -> gnum_readings Num NSet PSet)
      (tc : gtable_view MC Smp CD) (cr : CD -> FlambdaModel.const -> Prop)
      (tn : gtable_view MC Smp VD)
      (nr : VD -> FlambdaModel.variable -> Prop)
      (alias_of : K -> Smp -> m_comp MC Ty)
      (elements : NSet -> m_comp MC (list Num))
      (pair_elements : PSet -> m_comp MC (list (Num * Num))) : Prop := {
    g_simple_follows :
      forall (s s' : m_state MC) (v : Smp),
        gstays St s s' -> gheld St s v ->
        r_simple (Rs s') v = r_simple (Rs s) v;
    g_type_follows :
      forall (s s' : m_state MC) (t : Ty),
        gstays St s s' -> gheld St s t -> r_type (Rs s') t = r_type (Rs s) t;
    g_env_follows :
      forall (s s' : m_state MC) (te : Te)
        (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
        gstays St s s' -> gheld St s te ->
        (r_env (Rs s') te tenv <-> r_env (Rs s) te tenv);
    g_variable_follows :
      forall (s s' : m_state MC) (dacc : Dacc) (x : BVar),
        gstays St s s' -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s') dacc x = r_type_of_variable (Rs s) dacc x;
    g_variable_type_held :
      forall (s : m_state MC) (dacc : Dacc) (x : BVar) (ty : Ty),
        gok St s -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s) dacc x = Some ty -> gheld St s ty;
    g_numbers_fixed :
      forall s s' : m_state MC,
        gstays St s s' ->
        (forall i : Num, gheld St s i ->
           n_value (Ns s') i = n_value (Ns s) i
           /\ (n_fits (Ns s') i <-> n_fits (Ns s) i))
        /\ (forall nums : NSet, gheld St s nums ->
              n_contents (Ns s') nums = n_contents (Ns s) nums)
        /\ (forall ps : PSet, gheld St s ps ->
              n_pair_contents (Ns s') ps = n_pair_contents (Ns s) ps);
    g_accumulator_follows :
      forall (s s' : m_state MC) (dacc : Dacc)
        (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
        gstays St s s' -> gheld St s dacc ->
        (r_accumulator (Rs s') dacc tenv <-> r_accumulator (Rs s) dacc tenv);
    g_const_reads_by_table :
      forall (s : m_state MC) (v : Smp) (c : FlambdaModel.const),
        gok St s -> gheld St s v ->
        (r_simple (Rs s) v = Some (FlambdaModel.Const c)
         <-> greads_at tc cr s v c);
    g_consts_follow : gview_follows St tc;
    g_names_follow : gview_follows St tn;
    g_vars_by_table :
      forall (s : m_state MC) (v : Smp) (x : FlambdaModel.variable),
        gok St s -> gheld St s v ->
        (r_simple (Rs s) v = Some (FlambdaModel.Var x)
         <-> greads_at tn nr s v x);
    g_contents_by_elements :
      forall (s : m_state MC) (nums : NSet),
        gok St s -> gheld St s nums ->
        exists n : nat,
          m_run MC _ (elements nums) n s
          = GReturned (n_contents (Ns s) nums) s;
    g_pair_contents_by_elements :
      forall (s : m_state MC) (ps : PSet),
        gok St s -> gheld St s ps ->
        exists n : nat,
          m_run MC _ (pair_elements ps) n s
          = GReturned (n_pair_contents (Ns s) ps) s;
    g_names_one : gnames_one St tn nr;
    g_alias_by_simple :
      forall (k : K) (v : Smp),
        gif_returns_ok St (k, v) (alias_of k v)
          (fun _ ty s' =>
             forall (m : FlambdaModel.simple)
               (ty_m : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type),
               r_simple (Rs s') v = Some m -> r_type (Rs s') ty = Some ty_m ->
               OxCamlFlambda2Types.FlambdaTypeGrammar.get_alias_opt ty_m
               = Some m)
  }.

End Laws.

Arguments creading_held {O El_o O1 El_o1 MC} St a b R.
Arguments creading_follows {O El_o O1 El_o1 MC} St a {B} R.

(* [gstate_laws] gives [greadings_follow]; [greadings_follow] gives
   [gtype_env_follow]. *)
Definition gstate_laws_readings_follow_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (dacc_c te_c ty_c smp_c bvar_c num_c nset_c pset_c k_c : code O O1)
    (St : @gstates O El_o O1 El_o1 MC) (CD VD : Type)
    (Rs : m_state MC ->
          greadings (El El_o El_o1 dacc_c) (El El_o El_o1 te_c)
            (El El_o El_o1 ty_c) (El El_o El_o1 smp_c)
            (El El_o El_o1 bvar_c))
    (Ns : m_state MC ->
          gnum_readings (El El_o El_o1 num_c) (El El_o El_o1 nset_c)
            (El El_o El_o1 pset_c))
    (tc : gtable_view MC (El El_o El_o1 smp_c) CD)
    (cr : CD -> FlambdaModel.const -> Prop)
    (tn : gtable_view MC (El El_o El_o1 smp_c) VD)
    (nr : VD -> FlambdaModel.variable -> Prop)
    (alias_of : El El_o El_o1 k_c -> El El_o El_o1 smp_c ->
                m_comp MC (El El_o El_o1 ty_c))
    (elements : El El_o El_o1 nset_c ->
                m_comp MC (list (El El_o El_o1 num_c)))
    (pair_elements :
       El El_o El_o1 pset_c ->
       m_comp MC (list (El El_o El_o1 num_c * El El_o El_o1 num_c))),
    gstate_laws O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c num_c
      nset_c pset_c k_c St Rs Ns tc cr tn nr alias_of elements
      pair_elements ->
    greadings_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs.

Definition greadings_follow_type_env_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (dacc_c te_c ty_c smp_c bvar_c : code O O1)
    (St : @gstates O El_o O1 El_o1 MC)
    (Rs : m_state MC ->
          greadings (El El_o El_o1 dacc_c) (El El_o El_o1 te_c)
            (El El_o El_o1 ty_c) (El El_o El_o1 smp_c)
            (El El_o El_o1 bvar_c)),
    greadings_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs ->
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs.

(* THE INSTANCES OF SIMPLIFY'S ROCQ TEXT of the two groups, at the codes
   of the declared types, and that each is its group over [M]
   ([readings_follow_iff], [type_env_follow_iff], proved). *)
Definition port_readings_follow (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  greadings_follow opaque0 El_o0 opaque1 El_o1 port_machine
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    St (fun s => port_readings (Rs s)).

Definition port_type_env_follow (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gtype_env_follow opaque0 El_o0 opaque1 El_o1 port_machine
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t)
    St (fun s => port_readings (Rs s)).

Definition readings_follow_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    readings_follow St Rs <-> port_readings_follow St Rs.

Definition type_env_follow_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    type_env_follow St Rs <-> port_type_env_follow St Rs.

(* The readings of numbers of Simplify's Rocq text. *)
Definition port_num_readings (R : readings)
    : gnum_readings Num.t Num.Set_.t Num.Pair.Set_.t :=
  {| n_value := value_of R;
     n_fits := fits R;
     n_contents := contents_of R;
     n_pair_contents := pair_contents_of R |}.

(* THE INSTANCE OF SIMPLIFY'S ROCQ TEXT, at the codes of the declared
   types. *)
Definition port_state_laws (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    {N : Type} (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop) : Prop :=
  gstate_laws opaque0 El_o0 opaque1 El_o1 port_machine
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (dcode_of SimplifyPort.decl.Flambda2_types.t)
    (dcode_of SimplifyPort.decl.Simple.t)
    (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of Num.t)
    (dcode_of Num.Set_.t) (dcode_of Num.Pair.Set_.t)
    (dcode_of SimplifyPort.decl.Flambda_kind.t)
    St (fun s => port_readings (Rs s))
    (fun s => port_num_readings (Rs s)) tc cr tn nr
    T.alias_type_of Num.Set_.elements Num.Pair.Set_.elements.

(* The instance is [state_laws]. *)
Definition state_laws_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop),
    state_laws St Rs tc cr tn nr T.alias_type_of
    <-> port_state_laws St Rs tc cr tn nr.
