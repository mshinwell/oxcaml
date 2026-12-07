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

(* THE JOINT EXAMPLE OF [unary_arith_unknown_states_statement] and its
   companion [unary_arith_keeps_statement]
   (SimplifyUnaryArithBindsStatesSpec.v). A CLOSED EXAMPLE ON A TOY
   MACHINE, NOT A RESULT ABOUT THE COMPILER: it shows that the premises
   of the theorem and of its companion, each said over a machine, can
   hold together, on ONE machine, ONE record of states, ONE record of
   readings and ONE pair of views; Print Assumptions of the six
   theorems at the end: closed under the global context.

   WHAT IS SAID OVER A MACHINE, EXACTLY THE DEFINITIONS WHOSE
   INSTANCES AT THE MACHINE OF THE TEXT ARE PROVED EQUIVALENT TO THE
   PREMISES OF THE TWO: [gunary_arith_laws] ([port_unary_arith_laws_iff]),
   [gunary_arith_claims] ([port_unary_arith_claims_iff]),
   [gprover_keeps] ([port_prover_keeps_iff], the premise
   [prover_keeps]), and the start condition [gunary_arith_start] with
   THE NEST ([port_unary_arith_start_iff]). The toy has also the larger
   groups of which the law and the claims are fields: [gstate_laws]
   ([joint_state_laws]), [gkind_contracts] and [gunary_makers] (whose
   claim of [create_unknown] reads the accumulator by [r_accumulator],
   not through [acc_te]: [guc_unknown] is that claim restated).

   THE TOY. A state is a table: identifiers 0, 1, ... with their
   entries, a constant of the model or the mark of a typing
   environment ([jwf] is [ok]). WHAT IS HELD LOOKS INTO THE VALUE: an
   identifier where the table has its entry, an alias type where the
   table has the entry of its identifier. A state comes after another
   where its table keeps every entry. The reading of a simple, AT THE
   STATE, is the constant of its entry; that of an alias type is the
   model's alias type of that constant; that of a typing environment is
   the model's [create] where the table marks it. THE CALL OF THE
   TYPING ENVIRONMENT MAKES A NEW IDENTIFIER, MARKED IN THE TABLE; THE
   PROVER ANSWERS [Need_meet] EXACTLY WHERE THE TABLE MARKS ITS
   ENVIRONMENT: its answer depends on what the call before wrote. The
   maker of the type of a naked immediate adds the constant under a new
   identifier and answers its alias. The adding of a variable does not
   return where the type given has a reading for which
   [must_be_singleton] has no answer.

   ONE HISTORY FOR (a) AND (b) ([joint_new_identifiers]): from the
   empty table, THE CALL OF THE NEST, the typing environment, to the
   table [t1] = [(0, the mark)]; then, from [t1], THE CALL OF THE
   MAKER of the type of the naked 1 ([jthis], the maker of
   [g_this_bool_ok]), to the table [t2] = [(0, the mark); (1, the
   naked 1)]. (a) and (b) are of THAT CALL OF THE MAKER, from [t1], and
   of [t2], THE STATE AFTER IT.
   (a) A CALL ANSWERS THE ALIAS OF AN IDENTIFIER OF A TABLE OF THE
       COMPILER THAT HAD NO READING BEFORE AND HAS ONE AFTER: the maker
       answers the alias of the NEW identifier 1, which has no reading at
       [t1] and has the naked 1 as its reading at [t2]; the type answered
       is not held at [t1] and is held at [t2].
       THE TABLE: the compiler's [T.this_naked_immediate i] is the equation to
       [Simple.const] of [RWC.naked_immediate i]
       (types/grammar/type_grammar.ml 4392 to 4393), and that constant is an
       entry of the table of constants ([Table.add] of
       [grand_table_of_constants], identifiers/int_ids.ml 374 and 376). (The
       call of the nest before it makes the identifier 0, which has the
       reading [tenv0] at [t1] and at [t2] and no reading at the empty
       table; the prover answers [Need_meet] at [t1] and [Invalid] at the
       empty table.
       That identifier is the mark of an environment, NOT AN ENTRY OF A
       TABLE OF THE COMPILER in the sense above; it is not counted for (a).)
   (b) NATIVE FORM. A READING THAT THE STATEMENT TAKES ANSWERS A NATIVE
       VALUE THAT CARRIES THE NEW IDENTIFIER: at [t2], the type of the
       variable 0 of the accumulator that has that alias for it is the
       alias of 1. The reading is [r_type_of_variable], taken by the
       law [gua_variable_follows], the claim [guc_unknown] and the start
       ([gunary_arith_start]); its answer is an option of a type of the
       toy. The reading of the alias there is the model's type for the
       naked immediate 1 ([r_type]);
       that accumulator is held at [t2] and not at [t1].
   A FACT OF THE TOY, NOT COUNTED FOR (a) OR (b)
   ([joint_nest_maker_carrier]): after the call of the nest, at [t1],
   the accumulator [(0, the alias of 0)] is held (not at the empty
   table) and [r_type_of_variable] answers that alias. The identifier 0
   is the mark of an environment: the environment and the simple share
   one code of identifier in the toy, but 0 HAS NO READING AS A SIMPLE
   there and its alias HAS NO READING AS A TYPE of the model ([jsimple]
   and [r_type] answer nothing). Keep the two histories apart: the maker
   of (a) is [jthis], from [t1].
   (c) EVERY PREMISE THAT THE THEOREM AND THE COMPANION TAKE, in the
       form over a machine named above, HOLDS THERE, with the same
       record of readings ([joint_premises]): the law
       ([gunary_arith_laws]); the two claims ([gunary_arith_claims],
       the typing environment of an accumulator at a state being the
       identifier 0, [jacc_te_b]); the prover keeps ([gprover_keeps]);
       and at ONE instance of the arguments (the table [jb0] =
       [(0, the mark)], the empty accumulator, the variable 0, the term
       0, a type of the model, the kind of the tagged immediates) a
       state with [ok] that holds the inputs and has the start
       condition: at every later state that holds the accumulator, its
       typing environment has the reading [tenv0] (the mark of 0 is kept by
       every later table); not bottom; no type for the variable; and
       THE NEST.
   WHAT IT DOES NOT DO. The theorem itself is of the text of Simplify
   ([Unary_int_arith.simplify], a computation of [M]) and is stated at
   the machine of the text: it is not used at the toy, which has no
   such text; what is shown is that its premises, over a machine, are
   not contradictory together. THE STATES ARE MADE BY HAND, not a set
   reached by a list of calls. One table, one machine width (the
   boolean), no variable reads (the view of the names is empty).
   Nothing here is about the compiler.

   This file follows no file of the compiler. *)

From Stdlib Require Import List ZArith Bool Arith.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyUnaryBindersMachineSpec
  SimplifyUnaryMachineSpec SimplifyUnaryArithBindsMachineSpec
  SimplifyUnaryArithPremisesMachineSpec.
Import ListNotations.

Module FM := OxCamlFlambda2.FlambdaTermLanguage.
Module FMI := OxCamlFlambda2.FlambdaIdentifiers.
Module KM := OxCamlFlambda2.FlambdaKind.
Module TG := OxCamlFlambda2Types.FlambdaTypeGrammar.
Module TE := OxCamlFlambda2Types.FlambdaTypingEnv.

(* ======================================================================== *)
(* 1. The toy: its table, its values, its machine                          *)
(* ======================================================================== *)

(* AN ENTRY OF THE TABLE: a constant of the model, or the mark of a
   typing environment. *)
Inductive jtcell : Type :=
| EConst (c : FMI.const)
| EEnv.

(* THE STATE: the table, a list of identifiers with their entries. *)
Definition jstate : Type := list (nat * jtcell).

Fixpoint jlookup (s : jstate) (i : nat) : option jtcell :=
  match s with
  | [] => None
  | (j, e) :: s' => if Nat.eqb j i then Some e else jlookup s' i
  end.

(* A TABLE MADE BY THE CALLS: its identifiers are 0, 1, ... in order. *)
Definition jwf (s : jstate) : Prop := map fst s = List.seq 0 (length s).

(* A TYPE OF THE TOY: the alias of an identifier, or a type of the
   model. *)
Inductive jty : Type :=
| TAlias (i : nat)
| TModel (t : TG.flambda_type).

(* AN ANSWER OF THE PROVER. *)
Inductive jans : Type :=
| JKnown
| JNeed
| JInvalid.

(* THE NAMES OF THE OPAQUE TYPES, and the type of each. *)
Inductive jo : Type :=
| o_id
| o_ty
| o_mode
| o_siof
| o_kind
| o_ans.

Definition jEl_o (o : jo) : Type :=
  match o with
  | o_id => nat
  | o_ty => jty
  | o_mode => TG.Alloc_mode.t
  | o_siof => KM.standard_int
  | o_kind => KM.flambda_kind
  | o_ans => jans
  end.

Definition jEl_o1 (o : Empty_set) : Type -> Type := match o with end.

Abbreviation jcode := (code jo Empty_set).
Abbreviation jEl := (El jEl_o jEl_o1).

(* THE CODES OF THE TOY. *)
Definition c_id : jcode := c_opaque o_id.
Definition c_ty : jcode := c_opaque o_ty.
Definition c_mode : jcode := c_opaque o_mode.
Definition c_siof : jcode := c_opaque o_siof.
Definition c_kind : jcode := c_opaque o_kind.
Definition c_ans : jcode := c_opaque o_ans.
Definition c_dacc : jcode := c_list (c_pair c_nat c_ty).

(* THE MACHINE: a computation is a function of the fuel and the
   state. *)
Definition jm : machine :=
  {| m_state := jstate;
     m_comp := fun A => nat -> jstate -> gresult jstate A;
     m_run := fun A m n s => m n s |}.

(* WHAT IS HELD LOOKS INTO THE VALUE: an identifier where the table has
   its entry; an alias where the table has the entry of its
   identifier; every other opaque value everywhere. *)
Definition jbase (q : ocode jo Empty_set) (s : jstate)
    : El_oc jo jEl_o Empty_set jEl_o1 q -> Prop :=
  match q return El_oc jo jEl_o Empty_set jEl_o1 q -> Prop with
  | oc0 _ _ o =>
    match o return jEl_o o -> Prop with
    | o_id => fun i => jlookup s i <> None
    | o_ty => fun t => match t with
                       | TAlias i => jlookup s i <> None
                       | TModel _ => True
                       end
    | o_siof | o_mode | o_kind | o_ans => fun _ => True
    end
  | oc1 _ _ o _ => match o with end
  end.

(* A STATE COMES AFTER ANOTHER where its table keeps every entry. *)
Definition jstays (s s' : jstate) : Prop :=
  forall (i : nat) (e : jtcell), jlookup s i = Some e -> jlookup s' i = Some e.

(* THE ONE RECORD OF STATES. *)
Definition jSt : @gstates jo jEl_o Empty_set jEl_o1 jm :=
  @Build_cstates jo jEl_o Empty_set jEl_o1 jm jwf jbase jstays.

(* ======================================================================== *)
(* 2. Facts of the table                                                   *)
(* ======================================================================== *)

Lemma jlookup_app_l (s l : jstate) (i : nat) (e : jtcell) :
  jlookup s i = Some e -> jlookup (s ++ l) i = Some e.
Proof.
  induction s as [ | [j e'] s IH]; cbn; [discriminate | ].
  destruct (Nat.eqb j i); [exact (fun H => H) | exact IH].
Qed.

Lemma jlookup_app_none (s l : jstate) (i : nat) :
  jlookup s i = None -> jlookup (s ++ l) i = jlookup l i.
Proof.
  induction s as [ | [j e'] s IH]; cbn; [reflexivity | ].
  destruct (Nat.eqb j i); [discriminate | exact IH].
Qed.

Lemma jlookup_in (s : jstate) (i : nat) (e : jtcell) :
  jlookup s i = Some e -> In i (map fst s).
Proof.
  induction s as [ | [j e'] s IH]; cbn; [discriminate | ].
  destruct (Nat.eqb j i) eqn:E.
  - intros _. left. exact (proj1 (Nat.eqb_eq j i) E).
  - intro H. right. exact (IH H).
Qed.

Lemma jlookup_fresh (s : jstate) : jwf s -> jlookup s (length s) = None.
Proof.
  intro Hwf. destruct (jlookup s (length s)) as [e | ] eqn:E; [ | reflexivity].
  exfalso. pose proof (jlookup_in s _ e E) as Hin. unfold jwf in Hwf.
  rewrite Hwf in Hin. apply in_seq in Hin. destruct Hin as [_ Hlt].
  cbn in Hlt. exact (Nat.lt_irrefl _ Hlt).
Qed.

Lemma jwf_snoc (s : jstate) (e : jtcell) :
  jwf s -> jwf (s ++ [(length s, e)]).
Proof.
  unfold jwf. intro H. rewrite map_app, H, length_app. cbn.
  rewrite Nat.add_1_r, seq_S. reflexivity.
Qed.

Lemma jsnoc_new (s : jstate) (e : jtcell) :
  jwf s -> jlookup (s ++ [(length s, e)]) (length s) = Some e.
Proof.
  intro H. rewrite (jlookup_app_none s _ _ (jlookup_fresh s H)). cbn.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma jstays_snoc (s : jstate) (x : nat * jtcell) : jstays s (s ++ [x]).
Proof. intros i e H. exact (jlookup_app_l s [x] i e H). Qed.

Lemma jstays_refl (s : jstate) : jstays s s.
Proof. intros i e H. exact H. Qed.

(* What is held at a state is held at every state after. *)
Lemma jbase_later (q : ocode jo Empty_set) (s s' : jstate)
    (v : El_oc jo jEl_o Empty_set jEl_o1 q) :
  jstays s s' -> jbase q s v -> jbase q s' v.
Proof.
  intros Hst. destruct q as [o | o a]; [ | destruct o].
  destruct o; cbn; try (intros; exact I).
  - intros H E. destruct (jlookup s v) as [e | ] eqn:F; [ | exact (H eq_refl)].
    rewrite (Hst v e F) in E. discriminate.
  - destruct v as [i | t]; [ | intros; exact I].
    intros H E. destruct (jlookup s i) as [e | ] eqn:F; [ | exact (H eq_refl)].
    rewrite (Hst i e F) in E. discriminate.
Qed.

Lemma jheld_later (c : jcode) (s s' : jstate) (v : jEl c) :
  jstays s s' -> cheld jSt c s v -> cheld jSt c s' v.
Proof.
  intros Hst H. unfold cheld in *.
  apply (proj2 (held_c_parts (cheld_base jSt) c s' v)). intros q Hq.
  exact (jbase_later (projT1 q) s s' (projT2 q) Hst
           (proj1 (held_c_parts (cheld_base jSt) c s v) H q Hq)).
Qed.

Lemma jgrows (s s' : jstate) : jstays s s' -> ggrows jSt s s'.
Proof. intros Hst c v H. exact (jheld_later c s s' v Hst H). Qed.

(* ======================================================================== *)
(* 3. The readings, the views, the calls                                   *)
(* ======================================================================== *)

(* THE ONE ENVIRONMENT OF THE MODEL that is the reading of every
   accumulator and of every environment that has a reading: the
   model's [create], not bottom. *)
Definition tenv0 : TE.Typing_env.t := TE.Typing_env.create.

(* The reading of a simple of the toy, an identifier, is the model's
   constant of its entry, AT THE STATE: the simple has no reading where
   the table has none. *)
Definition jsimple (s : jstate) (i : nat) : option FMI.simple :=
  match jlookup s i with
  | Some (EConst c) => Some (FMI.Const c)
  | _ => None
  end.

(* The reading of an alias is the model's alias type of the constant of
   the entry of its identifier, at the state. *)
Definition jtype (s : jstate) (t : jty) : option TG.flambda_type :=
  match t with
  | TAlias i =>
    match jlookup s i with
    | Some (EConst c) =>
        Some (TG.alias_type_of (FMI.kind_of_const c) (FMI.Const c))
    | _ => None
    end
  | TModel u => Some u
  end.

(* The type that an accumulator, a list of variables with their types,
   has for a variable: the first. *)
Fixpoint jassoc (x : nat) (d : list (nat * jty)) : option jty :=
  match d with
  | [] => None
  | (y, t) :: d' => if Nat.eqb y x then Some t else jassoc x d'
  end.

(* THE ONE RECORD OF READINGS. A typing environment, an identifier,
   has the reading [tenv0] where the table marks it as an environment. *)
Definition jRs (s : jstate)
    : greadings (jEl c_dacc) (jEl c_id) (jEl c_ty) (jEl c_id) (jEl c_nat) :=
  {| r_simple := jsimple s;
     r_type := jtype s;
     r_env := fun te tenv => jlookup s te = Some EEnv /\ tenv = tenv0;
     r_type_of_variable := fun dacc x => jassoc x dacc;
     r_accumulator := fun _ tenv => tenv = tenv0 |}.

Definition jNs (s : jstate) : gnum_readings nat (list nat) (list (nat * nat)) :=
  {| n_value := Z.of_nat; n_fits := fun _ => True;
     n_contents := fun l => l; n_pair_contents := fun l => l |}.

(* THE VIEW OF THE CONSTANTS: the constant of an entry. The view of the
   names has nothing: no simple of the toy has a variable as its reading. *)
Definition jconst_of (s : jstate) (i : nat) : option FMI.const :=
  match jlookup s i with
  | Some (EConst c) => Some c
  | _ => None
  end.
Definition jtc : gtable_view jm (jEl c_id) FMI.const :=
  Build_gtable_view jm (jEl c_id) FMI.const jconst_of.
Definition jcr (d c : FMI.const) : Prop := d = c.
Definition jnone (_ : jstate) (_ : nat) : option unit := None.
Definition jtn : gtable_view jm (jEl c_id) unit :=
  Build_gtable_view jm (jEl c_id) unit jnone.
Definition jnr (_ : unit) (_ : FMI.variable) : Prop := False.

(* THE CALLS. *)
Definition jalias_of (k : jEl c_kind) (v : jEl c_id) : m_comp jm (jEl c_ty) :=
  fun _ s => GReturned (TAlias v) s.
Definition jelements (l : list nat) : m_comp jm (list nat) :=
  fun _ s => GReturned l s.
Definition jpair_elements (l : list (nat * nat))
    : m_comp jm (list (nat * nat)) :=
  fun _ s => GReturned l s.

(* The makers of types take the reading of the type given AT THE STATE. *)
Definition jtag (ty : jEl c_ty) : m_comp jm (jEl c_ty) :=
  fun _ s =>
    match jtype s ty with
    | Some t => GReturned (TModel (TG.tag_immediate t)) s
    | None => GOut_of_fuel
    end.
Definition jbox (k : KM.boxable_number) (ty : jEl c_ty) (mode : jEl c_mode)
    : m_comp jm (jEl c_ty) :=
  fun _ s =>
    match jtype s ty with
    | Some t => GReturned (TModel (TG.box_number k t mode)) s
    | None => GOut_of_fuel
    end.
Definition jbool (mw : bool) (b : bool) : m_comp jm Z :=
  fun _ s => GReturned (if b then 1 else 0)%Z s.
(* THE MAKER OF THE TYPE OF A NAKED IMMEDIATE ADDS THE CONSTANT TO THE
   TABLE, under a NEW identifier, and answers the alias of it. *)
Definition jthis (i : Z) : m_comp jm (jEl c_ty) :=
  fun _ s =>
    GReturned (TAlias (length s))
      (s ++ [(length s, EConst (FMI.Naked_immediate i))]).
(* THE ADDING OF A VARIABLE does not return where the type given reads,
   at the state, as one with no answer of [must_be_singleton]. *)
Definition jadd_variable (dacc : jEl c_dacc) (x : nat) (ty : jEl c_ty)
    : m_comp jm (jEl c_dacc) :=
  fun _ s =>
    match jtype s ty with
    | Some t =>
      match TG.must_be_singleton t with
      | None => GOut_of_fuel
      | Some _ => GReturned ((x, ty) :: dacc) s
      end
    | None => GReturned ((x, ty) :: dacc) s
    end.
Definition jres : Type := (nat * jEl c_dacc)%type.
Definition jresult_is (r : jres) (term : nat) (dacc' : jEl c_dacc) : Prop :=
  r = (term, dacc').
Definition jcreate_unknown (dacc : jEl c_dacc) (x : nat) (k : jEl c_kind)
    (term : nat) : m_comp jm jres :=
  fun _ s => GReturned (term, (x, TModel (TG.unknown k)) :: dacc) s.
Definition jnaked_immediate : jEl c_kind :=
  KM.Naked_number KM.Kind_naked_immediate.

(* The kinds. *)
Definition jkos (_ : KM.standard_int) : KM.flambda_kind := KM.Value.
Definition jto_kind (k : jEl c_siof) : m_comp jm (jEl c_kind) :=
  fun _ s => GReturned (jkos k) s.
Definition jany_naked_int64 : jEl c_ty :=
  TModel (TG.unknown (KM.Naked_number KM.Kind_naked_int64)).

(* THE CALLS OF THE NEST. THE TYPING ENVIRONMENT OF AN ACCUMULATOR IS
   A NEW IDENTIFIER, MARKED IN THE TABLE; THE PROVER ANSWERS [Need_meet]
   EXACTLY WHERE THE TABLE MARKS ITS ENVIRONMENT: what it answers
   depends on what the call before wrote. *)
Definition jtyping_env (dacc : jEl c_dacc) : m_comp jm (jEl c_id) :=
  fun _ s => GReturned (length s) (s ++ [(length s, EEnv)]).
Definition jprover (te : jEl c_id) (ty : jEl c_ty) : m_comp jm (jEl c_ans) :=
  fun _ s =>
    GReturned (match jlookup s te with
               | Some EEnv => JNeed
               | _ => JInvalid
               end) s.

(* ======================================================================== *)
(* 4. The laws of the states                                               *)
(* ======================================================================== *)

Lemma get_alias_alias (k : KM.flambda_kind) (v : FMI.simple) :
  TG.get_alias_opt (TG.alias_type_of k v) = Some v.
Proof. destruct k as [ | nk | | ]; try destruct nk; reflexivity. Qed.

Lemma jassoc_held (s : jstate) (dacc : jEl c_dacc) (x : nat) (ty : jty) :
  cheld jSt c_dacc s dacc -> jassoc x dacc = Some ty -> cheld jSt c_ty s ty.
Proof.
  induction dacc as [ | [y t] dacc IH]; cbn; [discriminate | ].
  intros [[_ Ht] Hrest]. destruct (Nat.eqb y x).
  - intro E. injection E as <-. exact Ht.
  - exact (IH Hrest).
Qed.

Theorem joint_state_laws :
  gstate_laws jo jEl_o Empty_set jEl_o1 jm c_dacc c_id c_ty c_id c_nat c_nat
    (c_list c_nat) (c_list (c_pair c_nat c_nat)) c_kind jSt jRs jNs jtc jcr
    jtn jnr jalias_of jelements jpair_elements.
Proof.
  constructor.
  - intros s s' v Hst Hh. change (jlookup s v <> None) in Hh.
    change (jsimple s' v = jsimple s v). unfold jsimple.
    destruct (jlookup s v) as [e | ] eqn:E; [ | contradiction].
    rewrite (Hst v e E). reflexivity.
  - intros s s' t Hst Hh. change (jtype s' t = jtype s t).
    destruct t as [i | u]; [ | reflexivity].
    change (jlookup s i <> None) in Hh. cbn.
    destruct (jlookup s i) as [e | ] eqn:E; [ | contradiction].
    rewrite (Hst i e E). reflexivity.
  - intros s s' te tenv Hst Hh. change (jlookup s te <> None) in Hh.
    change ((jlookup s' te = Some EEnv /\ tenv = tenv0)
            <-> (jlookup s te = Some EEnv /\ tenv = tenv0)).
    destruct (jlookup s te) as [e | ] eqn:E; [ | contradiction].
    rewrite (Hst te e E). reflexivity.
  - intros s s' dacc x _ _. reflexivity.
  - intros s dacc x ty _ Hh E. exact (jassoc_held s dacc x ty (proj1 Hh) E).
  - intros s s' _. split; [intros i _; split; reflexivity | split;
      [intros nums _; reflexivity | intros ps _; reflexivity]].
  - intros s s' dacc tenv _ _. reflexivity.
  - intros s v c _ _. change (jsimple s v = Some (FMI.Const c)
                              <-> exists d, jconst_of s v = Some d /\ d = c).
    unfold jsimple, jconst_of.
    destruct (jlookup s v) as [[c' | ] | ]; split.
    + intro H. injection H as ->. exists c. split; reflexivity.
    + intros (d & H & <-). injection H as ->. reflexivity.
    + discriminate.
    + intros (d & H & _). discriminate.
    + discriminate.
    + intros (d & H & _). discriminate.
  - intros s s' Hst i d.
    change (jconst_of s i = Some d -> jconst_of s' i = Some d).
    unfold jconst_of.
    destruct (jlookup s i) as [e | ] eqn:E; [ | discriminate].
    rewrite (Hst i e E). exact (fun H => H).
  - intros s s' _ i d H. discriminate H.
  - intros s v x _ _. change (jsimple s v = Some (FMI.Var x)
                              <-> exists d, jnone s v = Some d /\ jnr d x).
    unfold jsimple. split.
    + destruct (jlookup s v) as [[c | ] | ]; discriminate.
    + intros (d & H & _). discriminate H.
  - intros s nums _ _. exists 0. reflexivity.
  - intros s ps _ _. exists 0. reflexivity.
  - intros s i1 i2 x _ (d & H & _). discriminate H.
  - intros k v n s _ _. change (forall m ty_m,
      jsimple s v = Some m -> jtype s (TAlias v) = Some ty_m ->
      TG.get_alias_opt ty_m = Some m).
    intros m ty_m Hm Hty. unfold jsimple in Hm. cbn in Hty.
    destruct (jlookup s v) as [[c | ] | ]; try discriminate.
    injection Hm as <-. injection Hty as <-. apply get_alias_alias.
Qed.

(* ======================================================================== *)
(* 5. The group of the kinds and the group of the makers                   *)
(* ======================================================================== *)

Theorem joint_kind_contracts :
  gkind_contracts jo jEl_o Empty_set jEl_o1 jm jSt c_siof jRs
    (fun k : jEl c_kind => k) (fun k : jEl c_siof => Some k) jkos
    KM.Standard_naked_immediate KM.Standard_naked_int8
    KM.Standard_naked_int16 KM.Standard_naked_int32 KM.Standard_naked_int64
    KM.Standard_naked_nativeint jany_naked_int64 jto_kind.
Proof.
  constructor;
    [ intros k n s _ _; reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | reflexivity | intros s _; reflexivity ].
Qed.

Lemma joint_box (k : KM.boxable_number) :
  gbox_reads_ok jo jEl_o Empty_set jEl_o1 jm jSt c_ty c_mode jRs (jbox k) k.
Proof.
  intros ty ty_m mode n s _ _.
  change (match jbox k ty mode n s with
          | GReturned a s' =>
            jtype s ty = Some ty_m ->
            exists mode_m, jtype s' a = Some (TG.box_number k ty_m mode_m)
          | GRaised _ _ => True
          | GOut_of_fuel => True
          end).
  unfold jbox. destruct (jtype s ty) as [t | ] eqn:E; [ | exact I].
  intro H. injection H as ->. exists mode. reflexivity.
Qed.

Theorem joint_unary_makers :
  gunary_makers jo jEl_o Empty_set jEl_o1 jm jSt c_ty c_mode c_bool c_Z
    c_dacc c_nat c_nat jRs (fun k : jEl c_kind => k) jresult_is
    jnaked_immediate jtag (jbox KM.Boxable_naked_float32)
    (jbox KM.Boxable_naked_float) (jbox KM.Boxable_naked_int32)
    (jbox KM.Boxable_naked_int64) (jbox KM.Boxable_naked_nativeint)
    (jbox KM.Boxable_naked_vec128) (jbox KM.Boxable_naked_vec256)
    (jbox KM.Boxable_naked_vec512) (jbox KM.Boxable_naked_mask) jbool jthis
    jadd_variable jcreate_unknown.
Proof.
  constructor; try apply joint_box.
  - intros ty ty_m n s _ _.
    change (match jtag ty n s with
            | GReturned a s' =>
              jtype s ty = Some ty_m ->
              jtype s' a = Some (TG.tag_immediate ty_m)
            | GRaised _ _ => True
            | GOut_of_fuel => True
            end).
    unfold jtag. destruct (jtype s ty) as [t | ] eqn:E; [ | exact I].
    intro H. injection H as ->. reflexivity.
  - intros mw b n s _ _. cbn.
    intros n' s' Hok' _ _.
    change (jtype (s' ++ [(length s', EConst (FMI.Naked_immediate
                                                 (if b then 1 else 0)%Z))])
              (TAlias (length s'))
            = Some (TG.this_naked_immediate (if b then 1 else 0)%Z)).
    change (jwf s') in Hok'. cbn [jtype].
    rewrite (jsnoc_new s' _ Hok'). reflexivity.
  - intros dacc tenv x ty ty_m n s _ _.
    change (match jadd_variable dacc x ty n s with
            | GReturned _ _ =>
              tenv = tenv0 -> TE.Typing_env.is_bottom tenv = false ->
              jassoc x dacc = None -> jtype s ty = Some ty_m ->
              TG.must_be_singleton ty_m = None -> False
            | GRaised _ _ => True
            | GOut_of_fuel => True
            end).
    unfold jadd_variable. destruct (jtype s ty) as [t | ] eqn:E.
    + destruct (TG.must_be_singleton t) as [o | ] eqn:F; [ | exact I].
      intros _ _ _ H1 H2. injection H1 as <-. rewrite F in H2. discriminate.
    + intros _ _ _ H1. discriminate H1.
  - intros dacc tenv x ty i n s _ _.
    change (match jadd_variable dacc x ty n s with
            | GReturned dacc' s' =>
              tenv = tenv0 -> TE.Typing_env.is_bottom tenv = false ->
              jassoc x dacc = None ->
              jtype s ty = Some (TG.this_naked_immediate i) ->
              exists ty', jassoc x dacc' = Some ty'
                          /\ jtype s' ty' = Some (TG.this_naked_immediate i)
            | GRaised _ _ => True
            | GOut_of_fuel => True
            end).
    assert (Hx : jassoc x ((x, ty) :: dacc) = Some ty)
      by (cbn; rewrite Nat.eqb_refl; reflexivity).
    unfold jadd_variable. destruct (jtype s ty) as [t | ] eqn:E.
    + destruct (TG.must_be_singleton t); [ | exact I].
      intros _ _ _ H. exists ty. split; [exact Hx | ]. rewrite E. exact H.
    + intros _ _ _ H. discriminate H.
  - intros dacc tenv x k term n s _ _. intros _ _ _.
    exists ((x, TModel (TG.unknown k)) :: dacc), (TModel (TG.unknown k)).
    split; [reflexivity | split; [cbn; rewrite Nat.eqb_refl; reflexivity
                                 | reflexivity]].
  - reflexivity.
Qed.

(* ======================================================================== *)
(* 6. The prover keeps; the nest; a start                                  *)
(* ======================================================================== *)

Theorem joint_prover_keeps :
  gprover_keeps jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty c_ans jprover.
Proof.
  intros te ty n s Hok _. cbn.
  split; [exact Hok | split; [exact I | split;
    [exact (jgrows s s (jstays_refl s)) | exact (jstays_refl s)]]].
Qed.

(* THE NEST HOLDS FROM EVERY STATE: the typing environment is a new
   identifier marked in the table; at every state after, the prover
   finds the mark and answers [Need_meet]. *)
Theorem joint_nest (dacc : jEl c_dacc) (arg_ty : jEl c_ty) (s0 : jstate) :
  gneed_meet_answered jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
    jtyping_env jprover JNeed dacc arg_ty s0.
Proof.
  intros n s Hok _ _. change (jwf s) in Hok. cbn.
  intros n' s' _ Hst' _.
  change (jstays (s ++ [(length s, EEnv)]) s') in Hst'.
  change (match jlookup s' (length s) with
          | Some EEnv => JNeed
          | _ => JInvalid
          end = JNeed).
  rewrite (Hst' (length s) EEnv (jsnoc_new s EEnv Hok)). reflexivity.
Qed.

(* THE EMPTY TABLE (the start of section 7) and THE INSTANCE OF THE
   ARGUMENTS: the empty accumulator, the variable 0, the term 0, a type
   of the model; with the kind of the tagged immediates, at [jb0]. *)
Definition js0 : jstate := [].
Definition jdacc0 : jEl c_dacc := [].
Definition jarg_ty : jEl c_ty := TModel (TG.unknown KM.Value).

(* THE TYPING ENVIRONMENT OF AN ACCUMULATOR, at a state: the
   identifier 0. THE TABLE OF THE START: [(0, the mark)]. *)
Definition jacc_te_b (_ : jstate) (_ : jEl c_dacc) : jEl c_id := 0.
Definition jb0 : jstate := [(0, EEnv)].

Theorem joint_start :
  gok jSt jb0
  /\ cheld jSt
       (c_pair (c_pair (c_pair (c_pair c_dacc c_nat) c_ty) c_nat) c_siof)
       jb0 (jdacc0, 0, jarg_ty, 0, KM.Standard_tagged_immediate)
  /\ gunary_arith_start jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
       c_nat jRs jacc_te_b jtyping_env jprover JNeed jdacc0 jarg_ty 0 tenv0
       jb0.
Proof.
  split; [reflexivity | split; [cbn; tauto | ]].
  split; [ | split; [reflexivity | split; [reflexivity | ]]].
  - intros s' _ Hst _. change (jstays jb0 s') in Hst.
    split; [exact (Hst 0 EEnv eq_refl) | reflexivity].
  - apply joint_nest.
Qed.

(* ======================================================================== *)
(* 7. The identifiers made, and what reads them                           *)
(* ======================================================================== *)

(* ONE HISTORY: the call of the nest from the empty table to [t1]; the
   call of the maker from [t1] to [t2]. (a) of the maker's call: the
   NEW identifier 1, nothing at [t1], the naked 1 at [t2]; the alias
   answered not held at [t1], held at [t2]. (b) at [t2], the state
   after that call: the type of the variable 0 of the accumulator with
   that alias is the alias, carrying 1, reading as the model's naked 1;
   the accumulator held at [t2], not at [t1]. The identifier 0 of the
   nest has the reading [tenv0] at [t1] and [t2], not at the empty table. *)
Theorem joint_new_identifiers :
  let t1 := [(0, EEnv)] in
  let t2 := [(0, EEnv); (1, EConst (FMI.Naked_immediate 1))] in
  jtyping_env jdacc0 0 js0 = GReturned 0 t1
  /\ ~ r_env (jRs js0) 0 tenv0 /\ r_env (jRs t1) 0 tenv0
  /\ jprover 0 jarg_ty 0 t1 = GReturned JNeed t1
  /\ jprover 0 jarg_ty 0 js0 = GReturned JInvalid js0
  /\ jthis 1%Z 0 t1 = GReturned (TAlias 1) t2
  /\ jsimple t1 1 = None /\ ~ cheld jSt c_ty t1 (TAlias 1)
  /\ jsimple t2 1 = Some (FMI.Const (FMI.Naked_immediate 1))
  /\ cheld jSt c_ty t2 (TAlias 1)
  /\ r_type_of_variable (jRs t2) [(0, TAlias 1)] 0 = Some (TAlias 1)
  /\ r_type (jRs t2) (TAlias 1) = Some (TG.this_naked_immediate 1)
  /\ cheld jSt c_dacc t2 [(0, TAlias 1)]
  /\ ~ cheld jSt c_dacc t1 [(0, TAlias 1)]
  /\ r_env (jRs t2) 0 tenv0.
Proof.
  cbn. repeat split; try reflexivity; try discriminate;
    first [ intros [H _]; discriminate H
          | intros [[_ H] _]; apply H; reflexivity
          | intro H; apply H; reflexivity ].
Qed.

(* A FACT OF THE TOY, not counted for (a) or (b): the call of the
   typing environment from the empty table to [t1]; at [t1] the
   accumulator whose alias carries the identifier 0 that it made is held
   (not before), and the reading of the type of its variable answers
   that alias. The identifier is the mark of an environment, not an
   entry of a table of the compiler: it has no reading as a simple, and
   its alias has no reading as a type of the model. *)
Theorem joint_nest_maker_carrier :
  let t1 := [(0, EEnv)] in
  jtyping_env jdacc0 0 js0 = GReturned 0 t1
  /\ cheld jSt c_dacc t1 [(0, TAlias 0)]
  /\ ~ cheld jSt c_dacc js0 [(0, TAlias 0)]
  /\ r_type_of_variable (jRs t1) [(0, TAlias 0)] 0 = Some (TAlias 0)
  /\ jsimple t1 0 = None
  /\ r_type (jRs t1) (TAlias 0) = None.
Proof.
  cbn. repeat split; try reflexivity; try discriminate.
  intros [[_ H] _]. apply H. reflexivity.
Qed.

(* ======================================================================== *)
(* 8. All together                                                         *)
(* ======================================================================== *)

(* EVERY PREMISE OF THE THEOREM AND OF THE COMPANION, OVER A MACHINE, ON
   THE ONE TOY: the laws, the two groups, the prover keeps, and at the
   instance a state with [ok] that holds the inputs and has the start
   condition (with the nest). *)
(* THE LAW AND THE TWO CLAIMS THAT THE THEOREM TAKES, each a field of a
   larger group that the toy also has (joint_state_laws,
   joint_kind_contracts, joint_unary_makers); the claim of
   [create_unknown] here reads the accumulator through [jacc_te_b]. *)
Theorem joint_unary_arith_laws :
  gunary_arith_laws jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_id
    c_nat jRs.
Proof. constructor. intros s s' dacc x _ _. reflexivity. Qed.

Theorem joint_unary_arith_claims :
  gunary_arith_claims jo jEl_o Empty_set jEl_o1 jm jSt c_siof c_ty c_dacc
    c_nat c_nat jRs (fun k : jEl c_kind => k) jkos jacc_te_b jresult_is
    jto_kind jcreate_unknown.
Proof.
  constructor.
  - intros k n s _ _. reflexivity.
  - intros dacc tenv x k term n s _ _. intros _ _ _.
    exists ((x, TModel (TG.unknown k)) :: dacc), (TModel (TG.unknown k)).
    split; [reflexivity | split; [cbn; rewrite Nat.eqb_refl; reflexivity
                                 | reflexivity]].
Qed.

(* EVERY PREMISE OF THE THEOREM AND OF THE COMPANION, OVER A MACHINE, ON
   THE ONE TOY, IN THE FORMS THAT THE THEOREM TAKES: the law, the
   two claims, the prover keeps, and at the instance a state with [ok]
   that holds the inputs and has the start condition (with the nest). *)
Theorem joint_premises :
  gunary_arith_laws jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_id
    c_nat jRs
  /\ gunary_arith_claims jo jEl_o Empty_set jEl_o1 jm jSt c_siof c_ty c_dacc
       c_nat c_nat jRs (fun k : jEl c_kind => k) jkos jacc_te_b jresult_is
       jto_kind jcreate_unknown
  /\ gprover_keeps jo jEl_o Empty_set jEl_o1 jm jSt c_id c_ty c_ans jprover
  /\ gok jSt jb0
  /\ cheld jSt
       (c_pair (c_pair (c_pair (c_pair c_dacc c_nat) c_ty) c_nat) c_siof)
       jb0 (jdacc0, 0, jarg_ty, 0, KM.Standard_tagged_immediate)
  /\ gunary_arith_start jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty
       c_nat jRs jacc_te_b jtyping_env jprover JNeed jdacc0 jarg_ty 0 tenv0
       jb0.
Proof.
  split; [exact joint_unary_arith_laws | ].
  split; [exact joint_unary_arith_claims | ].
  split; [exact joint_prover_keeps | ].
  exact joint_start.
Qed.

Print Assumptions joint_premises.
Print Assumptions joint_state_laws.
Print Assumptions joint_kind_contracts.
Print Assumptions joint_unary_makers.
Print Assumptions joint_new_identifiers.
Print Assumptions joint_nest_maker_carrier.
