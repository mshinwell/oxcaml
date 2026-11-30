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


(* THE READINGS OF EXPRESSIONS AND OF THE WAY UP AT A STATE,
   and the group of their laws. The landed readings [X]
   (expr_readings: continuations, the parts of an Apply_cont, of a
   simplified expression and of its terminator, maps of continuations,
   subkinds, the texts of the accumulators and environments, rebuilt
   terms), [U] (up_readings: the map of the specialised continuations,
   the variables of a set of name occurrences) and [W]
   (rewrite_readings: shortcuts, rewrites, parameters, maps of uses)
   are given here AT EACH STATE ([Xs], [Us], [Ws]).
   THE FORM OF A LAW: A READING FOLLOWS THE STATES ([greading_follows]
   over a machine, [reading_follows] over [M], the same by
   definition): where a state comes after another and holds a value,
   the reading of the value at the later state is its reading at the
   earlier one.
   A SECOND FORM: A READING GIVES A VALUE HELD ([greading_held],
   [reading_held]), and a group of it ([text_held_laws]): the record
   of the text of a declared value held is held, so its fields are
   held by the projections of the list. ASSUMED, each (see below).
   The group over a machine, the nine at codes ([gtext_held_laws]),
   its instance at the text ([port_text_held_laws]) and that the two
   are one ([text_held_laws_iff], proved).
   THE GROUP ([expr_state_laws]), beside [state_laws] in the group of
   laws: each of the twenty readings follows the states (a map read
   at a key, on the pair of the map and the key). ASSUMED, each. Meant:
   a continuation and a name are read through tables that only gain
   and keep each description (a count outside this tree, on the .fl units of
   the tests: a description is kept to the end of Simplify, a table only
   gains; another, of the compiler's driver on small .ml units, for the real
   front end); the other readings take apart a value that no call writes.
   A clause is refuted by states satisfying its guards for which its
   asserted reading or preservation relation fails. [state_laws] keeps
   its parameters; a theorem that reads
   expressions takes both groups. PROVED (SimplifyExprStateLawsProofs.v):
   readings of no state (one [X], [U], [W] at every state, as the landed
   theorems take them) give the group ([expr_state_laws_of_no_state]), so the
   landed form is a case of this one. The Example
   (SimplifyStatesJointExample.v): the nine of [gtext_held_laws] at a
   toy machine whose calls write its table, with the group of
   [gstate_laws]. Said of the states of the list as it is
   (SimplifyReachedSpec.v).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_callsite_map Flambda_kind Name_occurrences.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprUpReadingsSpec SimplifyExprRewriteReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStateLawsMachineSpec.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env SimplifyPort.Continuation_shortcut
  SimplifyPort.Apply_cont_rewrite.
From SimplifyPort.decl Require Downwards_acc Downwards_env
  Continuation_uses_env Continuation_uses One_continuation_use Upwards_acc
  Upwards_env Continuation_shortcut Apply_cont_rewrite.

(* A READING FOLLOWS THE STATES, over a machine. *)
Definition greading_follows {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) {A B : Type}
    {CA : Coded O El_o O1 El_o1 A} (R : m_state MC -> A -> B) : Prop :=
  forall (s s' : m_state MC) (a : A),
    gstays St s s' -> gheld St s a -> R s' a = R s a.

(* The same over [M]. *)
Definition reading_follows (St : states) {A B : Type} {CA : dcoded A}
    (R : ocaml_state -> A -> B) : Prop :=
  forall (s s' : ocaml_state) (a : A),
    stays St s s' -> held St s a -> R s' a = R s a.

(* THE GROUP OF THE LAWS OF THE READINGS OF EXPRESSIONS. *)
Record expr_state_laws (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    : Prop := {
  cont_follows : reading_follows St (fun s => cont_of (Xs s));
  ac_parts_follows : reading_follows St (fun s => ac_parts (Xs s));
  cmap_find_follows :
    forall a : dcode,
      reading_follows St
        (fun s (p : SimplifyPort.decl.Continuation.Map.t (dEl a)
                    * SimplifyPort.decl.Continuation.t) =>
           cmap_find (Xs s) (dEl a) (fst p) (snd p));
  subkind_follows : reading_follows St (fun s => subkind_of (Xs s));
  da_text_follows : reading_follows St (fun s => da_text (Xs s));
  de_text_follows : reading_follows St (fun s => de_text (Xs s));
  cue_text_follows : reading_follows St (fun s => cue_text (Xs s));
  cu_text_follows : reading_follows St (fun s => cu_text (Xs s));
  ocu_text_follows : reading_follows St (fun s => ocu_text (Xs s));
  ua_text_follows : reading_follows St (fun s => ua_text (Xs s));
  ue_text_follows : reading_follows St (fun s => ue_text (Xs s));
  se_parts_follows : reading_follows St (fun s => se_parts (Xs s));
  sac_parts_follows : reading_follows St (fun s => sac_parts (Xs s));
  rebuilt_follows : reading_follows St (fun s => rebuilt_of (Xs s));
  callsite_find_follows :
    reading_follows St
      (fun s (p : SimplifyPort.decl.Continuation_callsite_map.t
                    SimplifyPort.decl.Continuation.t
                  * SimplifyPort.decl.Continuation.t
                  * SimplifyPort.decl.Apply_cont_rewrite_id.t) =>
         callsite_find (Us s) (fst (fst p)) (snd (fst p)) (snd p));
  names_of_follows : reading_follows St (fun s => names_of (Us s));
  cs_text_follows : reading_follows St (fun s => cs_text (Ws s));
  acr_text_follows : reading_follows St (fun s => acr_text (Ws s));
  params_follows : reading_follows St (fun s => params_of (Ws s));
  rid_find_follows :
    forall a : dcode,
      reading_follows St
        (fun s (p : SimplifyPort.decl.Apply_cont_rewrite_id.Map.t (dEl a)
                    * SimplifyPort.decl.Apply_cont_rewrite_id.t) =>
           rid_find (Ws s) (dEl a) (fst p) (snd p))
}.

(* A READING GIVES A VALUE HELD: where a state with [ok] holds a
   value, it holds what the reading gives of it there. Over a machine
   and over [M]. *)
Definition greading_held {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) {A B : Type}
    {CA : Coded O El_o O1 El_o1 A} {CB : Coded O El_o O1 El_o1 B}
    (R : m_state MC -> A -> B) : Prop :=
  forall (s : m_state MC) (a : A),
    gok St s -> gheld St s a -> gheld St s (R s a).

Definition reading_held (St : states) {A B : Type} {CA : dcoded A}
    {CB : dcoded B} (R : ocaml_state -> A -> B) : Prop :=
  forall (s : ocaml_state) (a : A),
    ok St s -> held St s a -> held St s (R s a).

(* THE TEXT OF A VALUE HELD IS HELD ([text_held_laws]): the record of
   the text that a reading gives of a declared accumulator, an
   environment, a record of uses, a shortcut or a rewrite held, is
   held at that state; so are its fields, by the projections of
   [text_values] ([held_of_ret_call]). ASSUMED, each. Meant: the
   declared type and the text's record are one value of the compiler
   (decl/ makes the type opaque; the text defines the record), and
   [held] is of values, so a state that holds the one holds the
   other. *)
Record text_held_laws (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> rewrite_readings) : Prop := {
  da_text_held : reading_held St (fun s => da_text (Xs s));
  de_text_held : reading_held St (fun s => de_text (Xs s));
  cue_text_held : reading_held St (fun s => cue_text (Xs s));
  cu_text_held : reading_held St (fun s => cu_text (Xs s));
  ocu_text_held : reading_held St (fun s => ocu_text (Xs s));
  ua_text_held : reading_held St (fun s => ua_text (Xs s));
  ue_text_held : reading_held St (fun s => ue_text (Xs s));
  cs_text_held : reading_held St (fun s => cs_text (Ws s));
  acr_text_held : reading_held St (fun s => acr_text (Ws s))
}.

(* Over [M] and over the machine of Simplify's Rocq text, the form is the
  same. *)
Definition port_reading_follows_statement : Prop :=
  forall (St : states) (ca cb : dcode) (R : ocaml_state -> dEl ca -> dEl cb),
    (reading_follows St R <-> greading_follows St R)
    /\ (reading_held St R <-> greading_held St R).

(* Readings of no state give the group. *)
Definition expr_state_laws_of_no_state_statement : Prop :=
  forall (St : states) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    expr_state_laws St (fun _ => X) (fun _ => U) (fun _ => W).

(* THE GROUP OF THE NINE OVER A MACHINE ([gtext_held_laws]): each of the
   nine readings of [text_held_laws], a reading at each state from the
   values of one code to those of another, gives a value held
   ([creading_held], SimplifyStateLawsMachineSpec.v). A toy gives its
   own nine readings at its own codes. *)
Section Text_held.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).

  Record gtext_held_laws (St : @gstates O El_o O1 El_o1 MC)
      (da_c da_t de_c de_t cue_c cue_t cu_c cu_t ocu_c ocu_t ua_c ua_t
       ue_c ue_t cs_c cs_t acr_c acr_t : code)
      (da_text : m_state MC -> El da_c -> El da_t)
      (de_text : m_state MC -> El de_c -> El de_t)
      (cue_text : m_state MC -> El cue_c -> El cue_t)
      (cu_text : m_state MC -> El cu_c -> El cu_t)
      (ocu_text : m_state MC -> El ocu_c -> El ocu_t)
      (ua_text : m_state MC -> El ua_c -> El ua_t)
      (ue_text : m_state MC -> El ue_c -> El ue_t)
      (cs_text : m_state MC -> El cs_c -> El cs_t)
      (acr_text : m_state MC -> El acr_c -> El acr_t) : Prop := {
    g_da_text_held : creading_held St da_c da_t da_text;
    g_de_text_held : creading_held St de_c de_t de_text;
    g_cue_text_held : creading_held St cue_c cue_t cue_text;
    g_cu_text_held : creading_held St cu_c cu_t cu_text;
    g_ocu_text_held : creading_held St ocu_c ocu_t ocu_text;
    g_ua_text_held : creading_held St ua_c ua_t ua_text;
    g_ue_text_held : creading_held St ue_c ue_t ue_text;
    g_cs_text_held : creading_held St cs_c cs_t cs_text;
    g_acr_text_held : creading_held St acr_c acr_t acr_text
  }.

End Text_held.

(* ITS INSTANCE OF SIMPLIFY'S ROCQ TEXT, at the codes of the declared
   types and of the records of their texts, and that it is
   [text_held_laws] ([text_held_laws_iff], proved). *)
Definition port_text_held_laws (St : states)
    (Xs : ocaml_state -> expr_readings) (Ws : ocaml_state -> rewrite_readings)
    : Prop :=
  gtext_held_laws opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Continuation_uses_env.t)
    (dcode_of SimplifyPort.env.Continuation_uses_env.t)
    (dcode_of SimplifyPort.decl.Continuation_uses.t)
    (dcode_of SimplifyPort.env.Continuation_uses.t)
    (dcode_of SimplifyPort.decl.One_continuation_use.t)
    (dcode_of SimplifyPort.env.One_continuation_use.t)
    (dcode_of SimplifyPort.decl.Upwards_acc.t)
    (dcode_of SimplifyPort.env.Upwards_acc.t)
    (dcode_of SimplifyPort.decl.Upwards_env.t)
    (dcode_of SimplifyPort.env.Upwards_env.t)
    (dcode_of SimplifyPort.decl.Continuation_shortcut.t)
    (dcode_of SimplifyPort.Continuation_shortcut.t)
    (dcode_of SimplifyPort.decl.Apply_cont_rewrite.t)
    (dcode_of SimplifyPort.Apply_cont_rewrite.t)
    (fun s => da_text (Xs s)) (fun s => de_text (Xs s))
    (fun s => cue_text (Xs s)) (fun s => cu_text (Xs s))
    (fun s => ocu_text (Xs s)) (fun s => ua_text (Xs s))
    (fun s => ue_text (Xs s)) (fun s => cs_text (Ws s))
    (fun s => acr_text (Ws s)).

Definition text_held_laws_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> rewrite_readings),
    text_held_laws St Xs Ws <-> port_text_held_laws St Xs Ws.
