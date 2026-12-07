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

(* THE JOINT EXAMPLE OF PHYSICAL EQUALITY, at a toy machine whose maker
   writes its state. A CLOSED EXAMPLE, NOT A RESULT ABOUT THE COMPILER:
   its calls, readings and codes are its own; the toy runs no text of
   Simplify and the theorem is not applied to it.

   THE TOY. A state is a table of entries (a constant, tagged or
   naked, of a number; or a variable). Its codes: an identifier [pid]
   (an index of the table), a type [pty] (of the naked booleans, or the
   alias of an identifier), an accumulator [pdacc] that carries the
   type of one variable, an environment, a bound variable, a term
   [pnamed] (a simple, or the physical equality of two) and a result
   [pres] (a term and an accumulator); the unit for the machine width,
   lists of numbers for the set of booleans, an option of a boolean for
   the answer of the prover. Its list of seventeen calls
   ([pcalls]): the interning of a tagged constant, of the naked
   constant of a boolean (THE MAKER, the toy's [untagged_const_bool]:
   it answers the index where the table has the entry, and else adds
   it), and of a variable; the alias of an identifier; the empty
   accumulator, the adding of the variable's type, the type carried;
   the environment of an accumulator; the prover (Proved true of two
   aliases of one identifier of a constant, and nothing known else);
   the set of the booleans and its type; the term of a simple and of a
   physical equality; the result made; the bound variable; the
   elements of the sets of numbers. ITS STATES are the set reached by
   the list from the empty table; ITS READINGS read the table.

   WHAT IT SHOWS, ON THIS ONE MACHINE, STATES AND READINGS:
   (c) THE WHOLE PREMISE OF THE THEOREM holds together
       ([pe_premise_holds]: [gphys_equal_premise], the laws of the
       states [gstate_laws] with its fifteen fields, the seven claims
       [gphys_equal_claims], the model's premises, [ok] and what is
       held at the state of the call, the start condition), at the
       instance: from the table of the tagged 0, the two arguments are
       its identifier, their types its alias, the term their physical
       equality, the accumulator empty;
   (a) THE MAKER ON THE PATH OF THE BRANCH Proved: along the path of
       the text at that instance, the prover answers Proved true, and
       the maker of the naked constant of [true] from that state, which
       holds its input, answers the identifier 1, NEW there, and read
       as the model's naked constant of [true] after ([pe_maker]). It
       is not a call of a nest of the group (the one nest,
       [g_all_bools_ok], is the set of booleans and then its type, and
       makes no constant), nor of the start (which makes no calls);
   (b) THE CHECK OF NAMES: the premises of the theorem (the seven
       claims, the start condition, the fifteen laws) name the five
       readings of [greadings]. Four answer MODEL values: [r_simple] (a
       model simple), [r_type] (a model type), [r_env] and
       [r_accumulator] (a proposition of a model environment). ONE
       ANSWERS A NATIVE VALUE THAT CAN CARRY AN
       IDENTIFIER: [r_type_of_variable] answers an option of a type of
       the machine (at the text, Flambda2_types.t), and it is named by
       [g_make_variable_ok] and by the start condition. The fifteen laws
       name besides the readings of numbers and the two views of the
       tables, which by the ruling of ADDENDUM-5 do not count (a number
       carries no identifier; a view answers a description, the new
       entry that (a) shows). The pieces of structure of the group are
       fixed functions and relations, not readings of a state.
       (b), NATIVE FORM, OWED, SHOWN ([pe_native_reading_of_the_new]):
       at the same state after the maker, the listed alias of the new
       identifier and the listed adding of the variable's type with
       that alias answer, the state unchanged, an alias and an
       accumulator held there; [r_type_of_variable] answers of that
       accumulator the alias, a native value that carries the
       identifier 1; neither is held at the state before. A WITNESS BY
       AUXILIARY LISTED CALLS: not the result of the branch Proved, and
       not through [g_make_variable_ok], whose premises exclude an
       alias type; the laws of the states, which take the reading,
       cover this held value.
       NOT (b): the conditions of the model-image form (point 2 of
       ADDENDUM-4 does not apply to this unit), kept as checks: (i)
       and (ii) by [pe_maker], through [r_simple]; (iii) by
       [pe_old_reads_the_same]. [pe_answers_of_the_new] shows only the
       answers of two calls.
   (i) the laws of what is held are those of the set reached, on the
       same machine;
   (ii) the identifier made is NOT held at the state before the maker
       ran ([pe_new_not_held_before]), by an invariant of the set.
   The nest of the group ([g_all_bools_ok]: the type of the set of
   booleans asked after the end of the call that made it) holds; the
   same second call asked from every state after the start holds too
   at this toy (its type reads the same at every state), so the toy
   does not show that the nest needs its scoping.

   WHAT IT DOES NOT SHOW. The theorem is proved of the text's machine;
   that the premise holds at the compiler is what it assumes. The
   readings of an environment and of an accumulator are constant. No
   call raises. The branch of the prover's answer Unknown is not
   walked at the toy. Each code of the toy names one type.

   This file follows no file of the compiler. *)

From Stdlib Require Import List Arith ZArith PArith Lia.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaCompareProofs.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPassSpec FlambdaTypeWellFormedSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyPhysEqualContractsSpec
  SimplifyPhysEqualMachineSpec.
Import ListNotations.

#[local] Set Elimination Schemes.

(* ======================================================================== *)
(* 1. The machine and its codes                                             *)
(* ======================================================================== *)

Inductive descr : Type := PTag (n : nat) | PNak (n : nat).
Inductive centry : Type := ECst (d : descr) | EVar (x : nat).

Definition centry_eq_dec (a b : centry) : {a = b} + {a <> b}.
Proof.
  decide equality; [ | apply Nat.eq_dec]. decide equality; apply Nat.eq_dec.
Defined.

Definition pstate : Type := list centry.

Definition pmachine : machine :=
  {| m_state := pstate;
     m_comp := fun A => nat -> pstate -> gresult pstate A;
     m_run := fun A m n s => m n s |}.

Inductive pid : Type := Pid (i : nat).
Definition idx (v : pid) : nat := match v with Pid i => i end.

Inductive pty : Type := PBools | PAlias (v : pid).
Inductive pdacc : Type := PDacc (t : option pty).
Inductive penv : Type := PEnv.
Inductive pbvar : Type := PBvar.
Inductive pnamed : Type := PSimple (v : pid) | PPrim (v1 v2 : pid).
Inductive pres : Type := PRes (t : pnamed) (d : pdacc).

Inductive po : Type := o_sid | o_ty | o_env | o_dacc | o_bvar | o_named | o_res.

Definition pEl (o : po) : Type :=
  match o with
  | o_sid => pid
  | o_ty => pty
  | o_env => penv
  | o_dacc => pdacc
  | o_bvar => pbvar
  | o_named => pnamed
  | o_res => pres
  end.

Definition pEl1 (e : Empty_set) : Type -> Type := match e with end.

Abbreviation pcode := (code po Empty_set).
Abbreviation pocode := (ocode po Empty_set).
Abbreviation pElq := (El_oc po pEl Empty_set pEl1).

Definition c_sid : pcode := c_opaque o_sid.
Definition c_ty : pcode := c_opaque o_ty.
Definition c_env : pcode := c_opaque o_env.
Definition c_dacc : pcode := c_opaque o_dacc.
Definition c_bvar : pcode := c_opaque o_bvar.
Definition c_named : pcode := c_opaque o_named.
Definition c_res : pcode := c_opaque o_res.

Ltac toy_leaf A :=
  lazymatch A with
  | pid => constr:(c_sid)
  | pty => constr:(c_ty)
  | penv => constr:(c_env)
  | pdacc => constr:(c_dacc)
  | pbvar => constr:(c_bvar)
  | pnamed => constr:(c_named)
  | pres => constr:(c_res)
  end.

#[local] Hint Extern 0 (Coded po pEl Empty_set pEl1 ?A) =>
  let c := code_struct po Empty_set toy_leaf A in
  exact (@Build_Coded po pEl Empty_set pEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 2. The calls                                                             *)
(* ======================================================================== *)

Fixpoint find_index (e : centry) (l : list centry) : option nat :=
  match l with
  | [] => None
  | x :: l' =>
    if centry_eq_dec e x then Some 0 else option_map Nat.succ (find_index e l')
  end.

Definition pret {A : Type} (a : A) : m_comp pmachine A :=
  fun _ s => GReturned a s.

Definition p_intern (e : centry) : m_comp pmachine pid :=
  fun _ s =>
    match find_index e s with
    | Some i => GReturned (Pid i) s
    | None => GReturned (Pid (length s)) (s ++ [e])
    end.

Definition bool_entry (b : bool) : centry := ECst (PNak (if b then 1 else 0)).

(* THE MAKER. *)
Definition p_untagged_const_bool (_ : unit) (b : bool) : m_comp pmachine pid :=
  p_intern (bool_entry b).

Definition dacc_type (d : pdacc) : option pty := match d with PDacc t => t end.

Definition p_prove (_ : penv) (t1 t2 : pty) : m_comp pmachine (option bool) :=
  fun _ s =>
    match t1, t2 with
    | PAlias v1, PAlias v2 =>
      if Nat.eqb (idx v1) (idx v2) then
        match nth_error s (idx v1) with
        | Some (ECst _) => GReturned (Some true) s
        | _ => GReturned None s
        end
      else GReturned None s
    | _, _ => GReturned None s
    end.

Definition p_typing_env (_ : pdacc) : m_comp pmachine penv := pret PEnv.
Definition p_all_bools (_ : unit) : m_comp pmachine (list nat) := pret [0; 1].
Definition p_these_naked_immediates (_ : list nat) : m_comp pmachine pty :=
  pret PBools.
Definition p_create_simple (v : pid) : m_comp pmachine pnamed :=
  pret (PSimple v).
Definition p_spr_create (t : pnamed) (_ : bool) (d : pdacc)
    : m_comp pmachine pres :=
  pret (PRes t d).
Definition p_add_variable (_ : pdacc) (_ : pbvar) (ty : pty)
    : m_comp pmachine pdacc :=
  pret (PDacc (Some ty)).
Definition p_alias (_ : unit) (v : pid) : m_comp pmachine pty :=
  pret (PAlias v).
Definition p_elements (l : list Z) : m_comp pmachine (list Z) := pret l.
Definition p_pair_elements (l : list (Z * Z))
    : m_comp pmachine (list (Z * Z)) :=
  pret l.

Abbreviation pcall := (ccall po pEl Empty_set pEl1 pmachine).
Abbreviation pmk := (@mk_ccall po pEl Empty_set pEl1 pmachine).

(* THE LIST. *)
Definition pcalls (c : pcall) : Prop :=
  c = pmk c_nat c_sid (fun n => p_intern (ECst (PTag n)))
  \/ c = pmk (c_pair c_unit c_bool) c_sid
           (fun p => p_untagged_const_bool (fst p) (snd p))
  \/ c = pmk c_nat c_sid (fun x => p_intern (EVar x))
  \/ c = pmk (c_pair c_unit c_sid) c_ty (fun p => p_alias (fst p) (snd p))
  \/ c = pmk c_unit c_dacc (fun _ => pret (PDacc None))
  \/ c = pmk (c_pair (c_pair c_dacc c_bvar) c_ty) c_dacc
           (fun p => p_add_variable (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = pmk c_dacc (c_option c_ty) (fun d => pret (dacc_type d))
  \/ c = pmk c_dacc c_env p_typing_env
  \/ c = pmk (c_pair (c_pair c_env c_ty) c_ty) (c_option c_bool)
           (fun p => p_prove (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = pmk c_unit (c_list c_nat) p_all_bools
  \/ c = pmk (c_list c_nat) c_ty p_these_naked_immediates
  \/ c = pmk c_sid c_named p_create_simple
  \/ c = pmk (c_pair c_sid c_sid) c_named
           (fun p => pret (PPrim (fst p) (snd p)))
  \/ c = pmk (c_pair (c_pair c_named c_bool) c_dacc) c_res
           (fun p => p_spr_create (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = pmk c_unit c_bvar (fun _ => pret PBvar)
  \/ c = pmk (c_list c_Z) (c_list c_Z) p_elements
  \/ c = pmk (c_list (c_pair c_Z c_Z)) (c_list (c_pair c_Z c_Z))
           p_pair_elements.

Definition pstart (s : pstate) : Prop := s = [].
Definition pseed (o : pocode) (s : pstate) (v : pElq o) : Prop := False.

Definition pstates : cstates po pEl Empty_set pEl1 pmachine :=
  creached_states pcalls pstart pseed.

(* ======================================================================== *)
(* 3. The readings and the views                                            *)
(* ======================================================================== *)

Definition mkvar (x : nat) : FlambdaIdentifiers.variable := Pos.of_succ_nat x.

Definition const_of (d : descr) : FlambdaIdentifiers.const :=
  match d with
  | PTag n => FlambdaIdentifiers.Tagged_immediate (Z.of_nat n)
  | PNak n => FlambdaIdentifiers.Naked_immediate (Z.of_nat n)
  end.

Definition read_entry (e : centry) : FlambdaIdentifiers.simple :=
  match e with
  | ECst d => FlambdaIdentifiers.Const (const_of d)
  | EVar x => FlambdaIdentifiers.Var (mkvar x)
  end.

Definition entry_kind (e : centry) : FlambdaKind.flambda_kind :=
  match e with
  | ECst d => FlambdaIdentifiers.kind_of_const (const_of d)
  | EVar _ => FlambdaIdentifiers.kind_of_const (FlambdaIdentifiers.Tagged_immediate 0)
  end.

Definition entry_alias (e : centry)
    : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type :=
  OxCamlFlambda2Types.FlambdaTypeGrammar.alias_type_of (entry_kind e)
    (read_entry e).

Definition tenv0 : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t :=
  OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.create.

Definition preadings (s : pstate) : greadings pdacc penv pty pid pbvar :=
  {| r_simple := fun v => option_map read_entry (nth_error s (idx v));
     r_type := fun t =>
       match t with
       | PBools => Some OxCamlFlambda2Types.FlambdaTypeGrammar.any_naked_bool
       | PAlias v => option_map entry_alias (nth_error s (idx v))
       end;
     r_env := fun _ tenv => tenv = tenv0;
     r_type_of_variable := fun d _ => dacc_type d;
     r_accumulator := fun _ tenv => tenv = tenv0 |}.

Definition pnum (s : pstate) : gnum_readings Z (list Z) (list (Z * Z)) :=
  {| n_value := fun z => z;
     n_fits := fun _ => True;
     n_contents := fun l => l;
     n_pair_contents := fun l => l |}.

Definition ptc : gtable_view pmachine pid descr :=
  Build_gtable_view pmachine pid descr
    (fun (s : pstate) (v : pid) =>
       match nth_error s (idx v) with
       | Some (ECst d) => Some d
       | _ => None
       end).

Definition ptn : gtable_view pmachine pid nat :=
  Build_gtable_view pmachine pid nat
    (fun (s : pstate) (v : pid) =>
       match nth_error s (idx v) with
       | Some (EVar x) => Some x
       | _ => None
       end).

Definition pcr (d : descr) (c : FlambdaIdentifiers.const) : Prop := c = const_of d.
Definition pnr (x : nat) (v : FlambdaIdentifiers.variable) : Prop := v = mkvar x.

(* The pieces of structure of the group and of the start. *)
Definition p_proved (b : bool) : option bool := Some b.
Definition p_named_simple (v : pid) : pnamed := PSimple v.
Definition p_result_is (r : pres) (t : pnamed) (d : pdacc) : Prop :=
  r = PRes t d.
Definition p_prim_args (t : pnamed) (a1 a2 : pid) : Prop := t = PPrim a1 a2.

(* ======================================================================== *)
(* 4. The invariant of the set reached                                      *)
(* ======================================================================== *)

Definition ty_ok (s : pstate) (t : pty) : Prop :=
  match t with
  | PBools => True
  | PAlias v => idx v < length s
  end.

Definition dacc_ok (s : pstate) (d : pdacc) : Prop :=
  match dacc_type d with Some t => ty_ok s t | None => True end.

Definition named_ok (s : pstate) (t : pnamed) : Prop :=
  match t with
  | PSimple v => idx v < length s
  | PPrim v1 v2 => idx v1 < length s /\ idx v2 < length s
  end.

Definition inv_I (q : pocode) (s : pstate) : pElq q -> Prop :=
  match q return pElq q -> Prop with
  | oc0 _ _ o =>
    match o return pEl o -> Prop with
    | o_sid => fun v => idx v < length s
    | o_ty => fun t => ty_ok s t
    | o_dacc => fun d => dacc_ok s d
    | o_named => fun t => named_ok s t
    | o_res => fun r => match r with PRes t d => named_ok s t /\ dacc_ok s d end
    | o_env => fun _ => True
    | o_bvar => fun _ => True
    end
  | oc1 _ _ e _ => match e with end
  end.

Definition inv_J (s : pstate) : Prop := NoDup s.
Definition inv_K (s s' : pstate) : Prop := exists r, s' = s ++ r.

Lemma find_index_some (e : centry) (l : list centry) (i : nat) :
  find_index e l = Some i -> nth_error l i = Some e.
Proof.
  revert i. induction l as [ | x l IH]; intros i H; cbn in H;
    [discriminate | ].
  destruct (centry_eq_dec e x) as [-> | _].
  - injection H as <-. reflexivity.
  - destruct (find_index e l) as [j | ] eqn:E; cbn in H; [ | discriminate].
    injection H as <-. exact (IH j eq_refl).
Qed.

Lemma find_index_none (e : centry) (l : list centry) :
  find_index e l = None -> ~ In e l.
Proof.
  induction l as [ | x l IH]; intros H Hin; [exact Hin | ]. cbn in H.
  destruct (centry_eq_dec e x) as [-> | Hne]; [discriminate | ].
  destruct (find_index e l) eqn:E; cbn in H; [discriminate | ].
  destruct Hin as [-> | Hin]; [exact (Hne eq_refl) | exact (IH eq_refl Hin)].
Qed.

Lemma nodup_snoc (l : list centry) (e : centry) :
  NoDup l -> ~ In e l -> NoDup (l ++ [e]).
Proof.
  induction l as [ | x l IH]; intros Hl He; cbn.
  - constructor; [intros [] | constructor].
  - inversion Hl as [ | x' l' Hx Hl' ]; subst. constructor.
    + intro H. apply in_app_or in H. destruct H as [H | [H | []]].
      * exact (Hx H).
      * subst. exact (He (or_introl eq_refl)).
    + apply IH; [exact Hl' | intro H; exact (He (or_intror H))].
Qed.

Lemma nth_app_keep {A : Type} (l r : list A) (n : nat) (a : A) :
  nth_error l n = Some a -> nth_error (l ++ r) n = Some a.
Proof.
  intro H. rewrite nth_error_app1; [exact H | ].
  apply nth_error_Some. rewrite H. discriminate.
Qed.

(* The invariant is kept by a growth of the table. *)
Lemma ty_ok_app (s r : pstate) (t : pty) : ty_ok s t -> ty_ok (s ++ r) t.
Proof. destruct t; cbn; [trivial | rewrite length_app; lia]. Qed.

Lemma dacc_ok_app (s r : pstate) (d : pdacc) :
  dacc_ok s d -> dacc_ok (s ++ r) d.
Proof.
  unfold dacc_ok. destruct (dacc_type d); [apply ty_ok_app | trivial].
Qed.

Lemma named_ok_app (s r : pstate) (t : pnamed) :
  named_ok s t -> named_ok (s ++ r) t.
Proof. destruct t; cbn; rewrite length_app; lia. Qed.

(* An interning keeps the invariant and answers an index. *)
Lemma intern_inv (e : centry) (n : nat) (s : pstate) :
  NoDup s ->
  match p_intern e n s with
  | GReturned r s' => NoDup s' /\ inv_K s s' /\ idx r < length s'
  | GRaised _ s' => NoDup s' /\ inv_K s s'
  | GOut_of_fuel => True
  end.
Proof.
  intro HJ. unfold p_intern.
  destruct (find_index e s) as [i | ] eqn:E; cbn.
  - split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity | ]].
    apply nth_error_Some. rewrite (find_index_some _ _ _ E). discriminate.
  - split; [exact (nodup_snoc s _ HJ (find_index_none _ _ E)) | ].
    split; [exists [e]; reflexivity | ].
    rewrite length_app. cbn. lia.
Qed.

Lemma same_inv (s : pstate) (P : Prop) :
  NoDup s -> P -> NoDup s /\ inv_K s s /\ P.
Proof.
  intros HJ HP. split; [exact HJ | split; [ | exact HP]].
  exists []. rewrite app_nil_r. reflexivity.
Qed.

Lemma joint_invariant :
  (forall (q : pocode) (s : pstate) (v : pElq q),
     creached pcalls pstart pseed q s v -> inv_I q s v)
  /\ (forall s : pstate, cstate pcalls pstart pseed s -> inv_J s)
  /\ (forall s s' : pstate, cafter pcalls pstart pseed s s' -> inv_K s s').
Proof.
  apply (creached_invariant _ _ _ _ _ pcalls pstart pseed inv_I inv_J inv_K).
  - intro s. exists []. rewrite app_nil_r. reflexivity.
  - intros s1 s2 s3 [r1 ->] [r2 ->]. exists (r1 ++ r2).
    rewrite app_assoc. reflexivity.
  - intros [o | e a] s s' v Hv [r ->]; [ | destruct e].
    destruct o; cbn in *; try exact I.
    + rewrite length_app. lia.
    + exact (ty_ok_app s r v Hv).
    + exact (dacc_ok_app s r v Hv).
    + exact (named_ok_app s r v Hv).
    + destruct v as [t d]. destruct Hv as [H1 H2].
      exact (conj (named_ok_app s r t H1) (dacc_ok_app s r d H2)).
  - intros s ->. constructor.
  - intros q s v [].
  - intros c x n s Hc HJ Hx.
    destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> |
      [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]]]];
      cbn in *.
    + exact (intern_inv _ n s HJ).
    + exact (intern_inv _ n s HJ).
    + exact (intern_inv _ n s HJ).
    + exact (same_inv s _ HJ (proj2 Hx)).
    + exact (same_inv s _ HJ I).
    + exact (same_inv s _ HJ (proj2 Hx)).
    + apply (same_inv s _ HJ). destruct x as [[t | ]]; cbn in *;
        [exact Hx | exact I].
    + exact (same_inv s _ HJ I).
    + unfold p_prove. destruct x as [[te t1] t2].
      destruct t1, t2; cbn; try exact (same_inv s _ HJ I).
      destruct (Nat.eqb (idx v) (idx v0)); [ | exact (same_inv s _ HJ I)].
      destruct (nth_error s (idx v)) as [[ | ] | ];
        exact (same_inv s _ HJ I).
    + exact (same_inv s _ HJ (conj I (conj I I))).
    + exact (same_inv s _ HJ I).
    + exact (same_inv s _ HJ Hx).
    + exact (same_inv s _ HJ Hx).
    + apply (same_inv s _ HJ). destruct x as [[t b] d]. cbn in *.
      exact (conj (proj1 (proj1 Hx)) (proj2 Hx)).
    + exact (same_inv s _ HJ I).
    + exact (same_inv s _ HJ Hx).
    + exact (same_inv s _ HJ Hx).
Qed.

(* ======================================================================== *)
(* 5. What the invariant gives, in the forms of the class                   *)
(* ======================================================================== *)

Ltac in_pcalls := repeat (first [left; reflexivity | right]); reflexivity.

Lemma p_ok_start : gok pstates [].
Proof. exact (@cstate_start _ _ _ _ _ pcalls pstart pseed [] eq_refl). Qed.

Lemma p_ok_nodup (s : pstate) : gok pstates s -> NoDup s.
Proof. intro H. exact (proj1 (proj2 joint_invariant) s H). Qed.

Lemma p_stays_app (s s' : pstate) :
  gstays pstates s s' -> exists r, s' = s ++ r.
Proof. intro H. exact (proj2 (proj2 joint_invariant) s s' H). Qed.

Lemma p_same_or_ok (s s' : pstate) :
  gstays pstates s s' -> s' = s \/ gok pstates s.
Proof.
  intro H. exact (cafter_same_or_reached _ _ _ _ _ pcalls pstart pseed s s' H).
Qed.

Lemma p_held_sid (s : pstate) (v : pid) :
  gok pstates s -> gheld pstates s v -> idx v < length s.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_sid) s v (H Hs)).
Qed.

Lemma p_held_ty (s : pstate) (t : pty) :
  gok pstates s -> gheld pstates s t -> ty_ok s t.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_ty) s t (H Hs)).
Qed.

Lemma p_held_named (s : pstate) (t : pnamed) :
  gok pstates s -> gheld pstates s t -> named_ok s t.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_named) s t (H Hs)).
Qed.

Lemma p_idx_follows (s s' : pstate) (i : nat) :
  gstays pstates s s' -> (gok pstates s -> i < length s) ->
  nth_error s' i = nth_error s i.
Proof.
  intros Hst Hi. destruct (p_same_or_ok s s' Hst) as [-> | Hok];
    [reflexivity | ].
  destruct (p_stays_app s s' Hst) as [r ->].
  apply nth_error_app1. exact (Hi Hok).
Qed.

Lemma p_returns_held (c : pcall) (x : El pEl pEl1 (ccall_in c)) (n : nat)
    (s s' : pstate) (r : El pEl pEl1 (ccall_out c)) :
  pcalls c -> gok pstates s -> cheld pstates (ccall_in c) s x ->
  m_run pmachine _ (ccall_run c x) n s = GReturned r s' ->
  gok pstates s' /\ cheld pstates (ccall_out c) s' r
  /\ gstays pstates s s'.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps _ _ _ _ pmachine pcalls pstart pseed c x Hc n s
       Hok Hx) as H.
  unfold gwp in H. rewrite E in H. destruct H as (H1 & H2 & _ & H4).
  split; [exact H1 | split; [exact H2 | exact H4]].
Qed.

Lemma p_dacc_type_held (s : pstate) (d : pdacc) :
  gheld pstates s d -> gheld pstates s (dacc_type d).
Proof.
  intro Hd. destruct d as [[t | ]]; [ | exact I]. intro Hs.
  apply (@creached_returns po pEl Empty_set pEl1 pmachine pcalls pstart
           pseed (pmk c_dacc (c_option c_ty) (fun d => pret (dacc_type d)))
           (PDacc (Some t)) 0 s s (Some t) (existT pElq (oc0 _ _ o_ty) t)).
  - in_pcalls.
  - exact Hs.
  - intros q [Hq | []]. subst q. exact (Hd Hs).
  - reflexivity.
  - left. reflexivity.
Qed.

Lemma mkvar_inj (x y : nat) : mkvar x = mkvar y -> x = y.
Proof. apply SuccNat2Pos.inj. Qed.

(* The model's prover on two aliases of one constant answers Proved
   true. *)
Lemma model_prover_alias
    (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t) (d : descr) :
  OxCamlFlambda2Types.FlambdaProvers.Provers.prove_physical_equality tenv
    (entry_alias (ECst d)) (entry_alias (ECst d))
  = Some (OxCamlFlambda2Types.FlambdaProvers.Proof_of_property.Proved true).
Proof.
  destruct d; cbn; rewrite FlambdaCompareProofs.const_eqb_refl; reflexivity.
Qed.

(* ======================================================================== *)
(* 6. The laws of the states at the toy                                     *)
(* ======================================================================== *)

Definition pe_state_laws_statement : Prop :=
  gstate_laws po pEl Empty_set pEl1 pmachine c_dacc c_env c_ty c_sid c_bvar
    c_Z (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_unit pstates preadings pnum
    ptc pcr ptn pnr p_alias p_elements p_pair_elements.

Theorem pe_state_laws : pe_state_laws_statement.
Proof.
  constructor.
  - intros s s' v Hst Hv. cbn.
    rewrite (p_idx_follows s s' (idx v) Hst
               (fun Hok => p_held_sid s v Hok Hv)).
    reflexivity.
  - intros s s' t Hst Ht. destruct t as [ | v]; [reflexivity | ]. cbn.
    rewrite (p_idx_follows s s' (idx v) Hst
               (fun Hok => p_held_ty s (PAlias v) Hok Ht)).
    reflexivity.
  - intros s s' te tenv _ _. split; intro H; exact H.
  - intros s s' dacc x _ _. reflexivity.
  - intros s dacc x ty _ Hh E.
    pose proof (p_dacc_type_held s dacc (proj1 Hh)) as H.
    change (dacc_type dacc = Some ty) in E. rewrite E in H. exact H.
  - intros s s' _. split; [intros i _; split; [reflexivity | tauto] | ].
    split; intros; reflexivity.
  - intros s s' dacc tenv _ _. split; intro H; exact H.
  - intros s v c _ _. unfold greads_at, pcr. cbn.
    destruct (nth_error s (idx v)) as [[d | x] | ]; cbn.
    + split.
      * intro H. injection H as <-. exists d. split; reflexivity.
      * intros [d' [H ->]]. injection H as <-. reflexivity.
    + split; [discriminate | intros [d [H _]]; discriminate].
    + split; [discriminate | intros [d [H _]]; discriminate].
  - intros s s' Hst i d H. destruct (p_stays_app s s' Hst) as [r ->].
    cbn in *. destruct (nth_error s (idx i)) as [e | ] eqn:E;
      [ | discriminate].
    rewrite (nth_app_keep _ r _ _ E). exact H.
  - intros s s' Hst i d H. destruct (p_stays_app s s' Hst) as [r ->].
    cbn in *. destruct (nth_error s (idx i)) as [e | ] eqn:E;
      [ | discriminate].
    rewrite (nth_app_keep _ r _ _ E). exact H.
  - intros s v x _ _. unfold greads_at, pnr. cbn.
    destruct (nth_error s (idx v)) as [[d | y] | ]; cbn.
    + split; [discriminate | intros [d' [H _]]; discriminate].
    + split.
      * intro H. injection H as <-. exists y. split; reflexivity.
      * intros [y' [H ->]]. injection H as <-. reflexivity.
    + split; [discriminate | intros [d [H _]]; discriminate].
  - intros s nums _ _. exists 0. reflexivity.
  - intros s ps _ _. exists 0. reflexivity.
  - intros s i1 i2 x Hok [y1 [H1 E1]] [y2 [H2 E2]]. cbn in *.
    unfold pnr in E1, E2. rewrite E1 in E2. apply mkvar_inj in E2.
    subst y2.
    destruct (nth_error s (idx i1)) as [[d | z1] | ] eqn:N1;
      try discriminate.
    destruct (nth_error s (idx i2)) as [[d | z2] | ] eqn:N2;
      try discriminate.
    injection H1 as ->. injection H2 as ->.
    destruct i1 as [k1], i2 as [k2]. f_equal. cbn in *.
    apply (proj1 (NoDup_nth_error s) (p_ok_nodup s Hok)).
    + apply nth_error_Some. rewrite N1. discriminate.
    + rewrite N1, N2. reflexivity.
  - intros k v n s _ _. unfold gwp. cbn. intros m ty_m H1 H2.
    destruct (nth_error s (idx v)) as [e | ]; cbn in *; [ | discriminate].
    injection H1 as <-. injection H2 as <-.
    destruct e as [[ ] | ]; reflexivity.
Qed.

(* ======================================================================== *)
(* 7. The seven claims at the toy                                           *)
(* ======================================================================== *)

Definition pe_claims_statement : Prop :=
  gphys_equal_claims po pEl Empty_set pEl1 pmachine c_dacc c_env c_ty c_sid
    c_bvar c_unit (c_list c_nat) (c_option c_bool) c_named c_res pstates
    preadings p_proved p_named_simple p_result_is p_typing_env p_prove
    p_untagged_const_bool p_all_bools p_these_naked_immediates
    p_create_simple p_spr_create p_add_variable.

Theorem pe_claims : pe_claims_statement.
Proof.
  constructor.
  - intros dacc tenv n s _ _. unfold gwp. cbn. intro H. exact H.
  - intros te t1 t2 tenv m1 m2 n s _ _. unfold gwp. cbn. unfold p_prove.
    destruct t1 as [ | v1], t2 as [ | v2]; cbn;
      try (intros _ _ _ _ _ _ b Hb; discriminate Hb).
    destruct (Nat.eqb (idx v1) (idx v2)) eqn:E; cbn;
      [ | intros _ _ _ _ _ _ b Hb; discriminate Hb].
    apply Nat.eqb_eq in E.
    destruct (nth_error s (idx v1)) as [[d | x] | ] eqn:N; cbn;
      try (intros _ _ _ _ _ _ b Hb; discriminate Hb).
    intros _ H1 H2 _ _ _ b Hb. unfold p_proved in Hb.
    injection Hb as Hb. subst b. rewrite <- E in H2. rewrite N in H2.
    cbn in H1, H2. injection H1 as <-. injection H2 as <-.
    apply model_prover_alias.
  - intros mw b n s _ _. unfold gwp. cbn.
    unfold p_untagged_const_bool, p_intern.
    destruct (find_index (bool_entry b) s) as [i | ] eqn:E; cbn.
    + rewrite (find_index_some _ _ _ E). destruct b; reflexivity.
    + rewrite nth_error_app2; [ | lia]. rewrite Nat.sub_diag.
      destruct b; reflexivity.
  - intros mw n s _ _. unfold gwp. cbn. intros n' s' _ _ _. unfold gwp.
    cbn. reflexivity.
  - intros v n s _ _. reflexivity.
  - intros t r d n s _ _. reflexivity.
  - intros d x ty tenv m n s _ _. unfold gwp. cbn.
    intros _ _ _ Hty _ _. exists ty. split; [reflexivity | exact Hty].
Qed.

(* ======================================================================== *)
(* 8. The instance: the whole premise, the maker in the nest                *)
(* ======================================================================== *)

(* THE STATE OF THE CALL: the table of the tagged 0, made from the empty
   table. Its arguments: the identifier 0 twice, its alias twice, the
   term of their physical equality, the empty accumulator, the bound
   variable. *)
Definition s1 : pstate := [ECst (PTag 0)].
Definition a0 : pid := Pid 0.
Definition ty_a : pty := PAlias a0.
Definition term0 : pnamed := PPrim a0 a0.
Definition d0 : pdacc := PDacc None.
Definition m0 : FlambdaIdentifiers.simple :=
  FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 0).
Definition ty0 : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type :=
  entry_alias (ECst (PTag 0)).

Lemma s1_returns :
  gok pstates s1 /\ gheld pstates s1 a0 /\ gstays pstates [] s1.
Proof.
  exact (p_returns_held (pmk c_nat c_sid (fun n => p_intern (ECst (PTag n))))
           0 0 [] s1 a0 ltac:(in_pcalls) p_ok_start I eq_refl).
Qed.

Lemma s1_holds :
  gheld pstates s1 ty_a /\ gheld pstates s1 term0 /\ gheld pstates s1 d0
  /\ gheld pstates s1 PBvar.
Proof.
  destruct s1_returns as (Hok & Ha & _).
  split; [ | split; [ | split]].
  - exact (proj1 (proj2
      (p_returns_held
         (pmk (c_pair c_unit c_sid) c_ty (fun p => p_alias (fst p) (snd p)))
         (tt, a0) 0 s1 s1 ty_a ltac:(in_pcalls) Hok (conj I Ha) eq_refl))).
  - exact (proj1 (proj2
      (p_returns_held
         (pmk (c_pair c_sid c_sid) c_named
            (fun p => pret (PPrim (fst p) (snd p))))
         (a0, a0) 0 s1 s1 term0 ltac:(in_pcalls) Hok (conj Ha Ha) eq_refl))).
  - exact (proj1 (proj2
      (p_returns_held (pmk c_unit c_dacc (fun _ => pret (PDacc None))) tt 0
         s1 s1 d0 ltac:(in_pcalls) Hok I eq_refl))).
  - exact (proj1 (proj2
      (p_returns_held (pmk c_unit c_bvar (fun _ => pret PBvar)) tt 0 s1 s1
         PBvar ltac:(in_pcalls) Hok I eq_refl))).
Qed.

(* (c) THE WHOLE PREMISE OF THE THEOREM AT THE TOY, at the state of the
   call [s1]. *)
Definition pe_premise_holds_statement : Prop :=
  gphys_equal_premise po pEl Empty_set pEl1 pmachine c_dacc c_env c_ty c_sid
    c_bvar c_unit (c_list c_nat) (c_option c_bool) c_named c_res c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_unit pstates preadings pnum ptc
    pcr ptn pnr p_alias p_elements p_pair_elements p_proved p_named_simple
    p_result_is p_prim_args p_typing_env p_prove p_untagged_const_bool
    p_all_bools p_these_naked_immediates p_create_simple p_spr_create
    p_add_variable d0 term0 a0 ty_a a0 ty_a PBvar tenv0 m0 ty0 m0 ty0 s1.

Lemma ty0_argument : FlambdaSimplifyPrimitivesSpec.argument_type tenv0 m0 ty0.
Proof. split; [reflexivity | eexists; reflexivity]. Qed.

Lemma ty0_well_formed : FlambdaProversSpec.well_formed_input tenv0 ty0.
Proof. split; [ | reflexivity]. intros n t b H. discriminate H. Qed.

Lemma ty0_no_poisons : ~ two_poisons_of_one_kind ty0 ty0.
Proof. intros [k [H _]]. discriminate H. Qed.

Theorem pe_premise_holds : pe_premise_holds_statement.
Proof.
  destruct s1_returns as (Hok & Ha & _).
  destruct s1_holds as (Ht & Htm & Hd & Hx).
  split; [exact pe_state_laws | split; [exact pe_claims | ]].
  split; [exact ty0_argument | split; [exact ty0_argument | ]].
  split; [exact ty0_well_formed | split; [exact ty0_well_formed | ]].
  split; [exact ty0_no_poisons | split; [reflexivity | ]].
  split; [exact Hok | split].
  - split; [split; [split; [split; [exact Hd | exact Htm] | exact Ht]
                   | exact Ht] | exact Hx].
  - split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
    split; [reflexivity | split; [reflexivity | split]].
    + exists a0, a0. split; [reflexivity | split; reflexivity].
    + reflexivity.
Qed.

(* (a) THE MAKER IN THE NEST, along the path of the text at that
   instance: the environment of the accumulator; the prover answers
   Proved true of the two types; the maker of the naked constant of
   [true] (the answer, the operation being an equality), from [s1],
   which holds its input, answers the identifier 1 at [s2]: new at [s1],
   read there as nothing and at [s2] as the model's naked constant of
   [true]. *)
Definition s2 : pstate := [ECst (PTag 0); ECst (PNak 1)].
Definition a1 : pid := Pid 1.

Definition pe_maker_statement : Prop :=
  m_run pmachine _ (p_typing_env d0) 0 s1 = GReturned PEnv s1
  /\ m_run pmachine _ (p_prove PEnv ty_a ty_a) 0 s1
     = GReturned (p_proved true) s1
  /\ gheld pstates s1 (tt, true)
  /\ m_run pmachine _ (p_untagged_const_bool tt true) 0 s1 = GReturned a1 s2
  /\ gok pstates s2 /\ gheld pstates s2 a1 /\ gstays pstates s1 s2
  /\ gnew_at ptc s1 a1
  /\ r_simple (preadings s1) a1 = None
  /\ r_simple (preadings s2) a1
     = Some (OxCamlFlambda2Types.FlambdaSimplifyPassSpec.naked_bool_const
               true).

Lemma s2_returns :
  gok pstates s2 /\ gheld pstates s2 a1 /\ gstays pstates s1 s2.
Proof.
  destruct s1_returns as (Hok & _ & _).
  exact (p_returns_held
           (pmk (c_pair c_unit c_bool) c_sid
              (fun p => p_untagged_const_bool (fst p) (snd p)))
           (tt, true) 0 s1 s2 a1 ltac:(in_pcalls) Hok (conj I I) eq_refl).
Qed.

Theorem pe_maker : pe_maker_statement.
Proof.
  destruct s2_returns as (Hok2 & Ha1 & Hst).
  split; [reflexivity | split; [reflexivity | split; [exact (conj I I) | ]]].
  split; [reflexivity | ].
  split; [exact Hok2 | split; [exact Ha1 | split; [exact Hst | ]]].
  split; [reflexivity | split; reflexivity].
Qed.

(* THE ANSWERS OF TWO CALLS AFTER THE MAKER: the term of the simple
   made, and the result made of it, carry the identifier 1 and are held
   at [s2]. Answers of calls, not a reading of a state. *)
Definition pe_answers_of_the_new_statement : Prop :=
  m_run pmachine _ (p_create_simple a1) 0 s2 = GReturned (PSimple a1) s2
  /\ gheld pstates s2 (PSimple a1)
  /\ m_run pmachine _ (p_spr_create (PSimple a1) false d0) 0 s2
     = GReturned (PRes (PSimple a1) d0) s2
  /\ gheld pstates s2 (PRes (PSimple a1) d0)
  /\ p_result_is (PRes (PSimple a1) d0) (p_named_simple a1) d0.

Theorem pe_answers_of_the_new : pe_answers_of_the_new_statement.
Proof.
  destruct s2_returns as (Hok2 & Ha1 & Hst).
  destruct s1_holds as (_ & _ & Hd & _).
  assert (Hd2 : gheld pstates s2 d0).
  { intro Hs. apply (creached_later _ _ _ _ _ pcalls pstart pseed _ s1 s2).
    - exact (Hd (proj1 s1_returns)).
    - exact Hst. }
  destruct (p_returns_held (pmk c_sid c_named p_create_simple) a1 0 s2 s2
              (PSimple a1) ltac:(in_pcalls) Hok2 Ha1 eq_refl)
    as (_ & Hs & _).
  destruct (p_returns_held
              (pmk (c_pair (c_pair c_named c_bool) c_dacc) c_res
                 (fun p => p_spr_create (fst (fst p)) (snd (fst p)) (snd p)))
              (PSimple a1, false, d0) 0 s2 s2 (PRes (PSimple a1) d0)
              ltac:(in_pcalls) Hok2 (conj (conj Hs I) Hd2) eq_refl)
    as (_ & Hr & _).
  split; [reflexivity | split; [exact Hs | split; [reflexivity | ]]].
  split; [exact Hr | reflexivity].
Qed.

(* (ii) THE IDENTIFIER MADE IS NOT HELD AT THE STATE BEFORE THE MAKER
   RAN, nor the term made of it. *)
Definition pe_new_not_held_before_statement : Prop :=
  ~ gheld pstates s1 a1 /\ ~ gheld pstates s1 (PSimple a1).

Theorem pe_new_not_held_before : pe_new_not_held_before_statement.
Proof.
  destruct s1_returns as (Hok & _ & _). split.
  - intro H. pose proof (p_held_sid s1 a1 Hok H) as L. cbn in L. lia.
  - intro H. pose proof (p_held_named s1 (PSimple a1) Hok H) as L.
    cbn in L. lia.
Qed.

(* (b), MODEL-IMAGE FORM, (iii): EVERY VALUE HELD BEFORE THE MAKER READS
   AFTER IT AS IT READ, by each of the five readings, and each view of
   the tables keeps its entries ([s1] to [s2], by the laws of the
   states at the toy). *)
Definition pe_old_reads_the_same_statement : Prop :=
  (forall v : pid, gheld pstates s1 v ->
     r_simple (preadings s2) v = r_simple (preadings s1) v)
  /\ (forall t : pty, gheld pstates s1 t ->
        r_type (preadings s2) t = r_type (preadings s1) t)
  /\ (forall (te : penv)
        (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
        gheld pstates s1 te ->
        (r_env (preadings s2) te tenv <-> r_env (preadings s1) te tenv))
  /\ (forall (d : pdacc) (x : pbvar), gheld pstates s1 (d, x) ->
        r_type_of_variable (preadings s2) d x
        = r_type_of_variable (preadings s1) d x)
  /\ (forall (d : pdacc)
        (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
        gheld pstates s1 d ->
        (r_accumulator (preadings s2) d tenv
         <-> r_accumulator (preadings s1) d tenv))
  /\ (forall (v : pid) (d : descr),
        glookup ptc s1 v = Some d -> glookup ptc s2 v = Some d)
  /\ (forall (v : pid) (x : nat),
        glookup ptn s1 v = Some x -> glookup ptn s2 v = Some x).

Theorem pe_old_reads_the_same : pe_old_reads_the_same_statement.
Proof.
  destruct s2_returns as (_ & _ & Hst).
  pose proof pe_state_laws as L. unfold pe_state_laws_statement in L.
  destruct L as [F1 F2 F3 F4 _ _ F7 _ F9 F10 _ _ _ _ _].
  split; [intros v Hv; exact (F1 s1 s2 v Hst Hv) | ].
  split; [intros t Ht; exact (F2 s1 s2 t Hst Ht) | ].
  split; [intros te tenv Hte; exact (F3 s1 s2 te tenv Hst Hte) | ].
  split; [intros d x Hd; exact (F4 s1 s2 d x Hst Hd) | ].
  split; [intros d tenv Hd; exact (F7 s1 s2 d tenv Hst Hd) | ].
  split; [exact (F9 s1 s2 Hst) | exact (F10 s1 s2 Hst)].
Qed.

(* (b), NATIVE FORM: AFTER THE MAKER, [r_type_of_variable] (a reading
   named by [g_make_variable_ok] and by the start condition) answers, of
   an accumulator held at [s2], the alias of the NEW identifier 1, a
   native value that carries it. The alias and the accumulator are
   answers of calls of the list from [s2] (the alias of an identifier;
   the adding of the variable's type), and neither is held at [s1]. *)
Definition d2 : pdacc := PDacc (Some (PAlias a1)).

Definition pe_native_reading_of_the_new_statement : Prop :=
  m_run pmachine _ (p_alias tt a1) 0 s2 = GReturned (PAlias a1) s2
  /\ gheld pstates s2 (PAlias a1)
  /\ m_run pmachine _ (p_add_variable d0 PBvar (PAlias a1)) 0 s2
     = GReturned d2 s2
  /\ gheld pstates s2 (d2, PBvar)
  /\ r_type_of_variable (preadings s2) d2 PBvar = Some (PAlias a1)
  /\ r_type (preadings s2) (PAlias a1) = Some (entry_alias (ECst (PNak 1)))
  /\ ~ gheld pstates s1 d2 /\ ~ gheld pstates s1 (PAlias a1).

Theorem pe_native_reading_of_the_new : pe_native_reading_of_the_new_statement.
Proof.
  destruct s2_returns as (Hok2 & Ha1 & Hst).
  destruct s1_returns as (Hok1 & _ & _).
  destruct s1_holds as (_ & _ & Hd & Hx).
  assert (Hd2 : gheld pstates s2 d0).
  { intro Hs. apply (creached_later _ _ _ _ _ pcalls pstart pseed _ s1 s2).
    - exact (Hd Hok1).
    - exact Hst. }
  assert (Hx2 : gheld pstates s2 PBvar).
  { intro Hs. apply (creached_later _ _ _ _ _ pcalls pstart pseed _ s1 s2).
    - exact (Hx Hok1).
    - exact Hst. }
  destruct (p_returns_held
              (pmk (c_pair c_unit c_sid) c_ty
                 (fun p => p_alias (fst p) (snd p)))
              (tt, a1) 0 s2 s2 (PAlias a1) ltac:(in_pcalls) Hok2 (conj I Ha1)
              eq_refl) as (_ & Hal & _).
  destruct (p_returns_held
              (pmk (c_pair (c_pair c_dacc c_bvar) c_ty) c_dacc
                 (fun p => p_add_variable (fst (fst p)) (snd (fst p)) (snd p)))
              (d0, PBvar, PAlias a1) 0 s2 s2 d2 ltac:(in_pcalls) Hok2
              (conj (conj Hd2 Hx2) Hal) eq_refl) as (_ & Hdd & _).
  split; [reflexivity | split; [exact Hal | split; [reflexivity | ]]].
  split; [exact (conj Hdd Hx2) | split; [reflexivity | ]].
  split; [reflexivity | split].
  - intro H. pose proof (proj1 joint_invariant (oc0 _ _ o_dacc) s1 d2
                           (H Hok1)) as L.
    cbn in L. lia.
  - intro H. pose proof (p_held_ty s1 (PAlias a1) Hok1 H) as L.
    cbn in L. lia.
Qed.
