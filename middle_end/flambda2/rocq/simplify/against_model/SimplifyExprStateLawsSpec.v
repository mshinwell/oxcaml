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


(* This file states laws for readings of expressions, of the way up and of
   rewrites at each state.
   README.md explains the terms reading, held, stays, ok, state laws and the
   machine of the text.

   [Xs], [Us] and [Ws] give at each state an [expr_readings], an
   [up_readings] and a [rewrite_readings]. A reading follows the states
   ([reading_follows]) when the reading of a value held at a state is the
   same at every later state. A reading gives a value held ([reading_held])
   when, at a state with [ok], it takes a value held to a value held. Each
   form has a version over a machine.

   The fields of [expr_state_laws] and [text_held_laws] are unproved claims.

   SimplifyExprStateLawsProofs.v proves [port_reading_follows],
   [expr_state_laws_of_no_state] and [text_held_laws_iff], stated below.
   SimplifyStatesJointExample.v gives a toy machine, whose calls write its
   table, at which [gtext_held_laws] and [gstate_laws] hold together.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_callsite_map Flambda_kind Name_occurrences.
From SimplifyAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprUpReadingsSpec SimplifyExprRewriteReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStateLawsMachineSpec.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env Simplify.env.Continuation_uses
  Simplify.env.One_continuation_use Simplify.env.Upwards_acc
  Simplify.env.Upwards_env Simplify.Continuation_shortcut
  Simplify.Apply_cont_rewrite.
From Simplify.decl Require Downwards_acc Downwards_env
  Continuation_uses_env Continuation_uses One_continuation_use Upwards_acc
  Upwards_env Continuation_shortcut Apply_cont_rewrite.

(* [greading_follows] says that a reading follows the states, over a
   machine. *)
Definition greading_follows {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) {A B : Type}
    {CA : Coded O El_o O1 El_o1 A} (R : m_state MC -> A -> B) : Prop :=
  forall (s s' : m_state MC) (a : A),
    gstays St s s' -> gheld St s a -> R s' a = R s a.

(* [reading_follows] says the same over [M]. *)
Definition reading_follows (St : states) {A B : Type} {CA : dcoded A}
    (R : ocaml_state -> A -> B) : Prop :=
  forall (s s' : ocaml_state) (a : A),
    stays St s s' -> held St s a -> R s' a = R s a.

(* Each of the twenty readings of [Xs], [Us] and [Ws] follows the states; a
   reading of a map at its keys follows them on the tuple of the map and the
   keys.
   This is meant to hold because continuations and names are read through
   tables that only gain entries and keep each entry, and the other readings
   take apart a value that no call writes. *)
Record expr_state_laws (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    : Prop := {
  cont_follows : reading_follows St (fun s => cont_of (Xs s));
  ac_parts_follows : reading_follows St (fun s => ac_parts (Xs s));
  cmap_find_follows :
    forall a : dcode,
      reading_follows St
        (fun s (p : Simplify.decl.Continuation.Map.t (dEl a)
                    * Simplify.decl.Continuation.t) =>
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
      (fun s (p : Simplify.decl.Continuation_callsite_map.t
                    Simplify.decl.Continuation.t
                  * Simplify.decl.Continuation.t
                  * Simplify.decl.Apply_cont_rewrite_id.t) =>
         callsite_find (Us s) (fst (fst p)) (snd (fst p)) (snd p));
  names_of_follows : reading_follows St (fun s => names_of (Us s));
  cs_text_follows : reading_follows St (fun s => cs_text (Ws s));
  acr_text_follows : reading_follows St (fun s => acr_text (Ws s));
  params_follows : reading_follows St (fun s => params_of (Ws s));
  rid_find_follows :
    forall a : dcode,
      reading_follows St
        (fun s (p : Simplify.decl.Apply_cont_rewrite_id.Map.t (dEl a)
                    * Simplify.decl.Apply_cont_rewrite_id.t) =>
           rid_find (Ws s) (dEl a) (fst p) (snd p))
}.

(* A reading gives a value held: at a state with [ok], it takes a value held
   to a value held. The two definitions below say this over a machine and
   over [M]. *)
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

(* For each of the nine readings, a state with [ok] that holds the input
   holds the resulting record. At the states of record, [held_of_ret_call]
   then gives held results for the field projections listed in
   [text_values]. *)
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

(* Over [M] and over the machine of the text, the two forms are the
   same. *)
Definition port_reading_follows_statement : Prop :=
  forall (St : states) (ca cb : dcode) (R : ocaml_state -> dEl ca -> dEl cb),
    (reading_follows St R <-> greading_follows St R)
    /\ (reading_held St R <-> greading_held St R).

(* Readings that are the same at every state satisfy [expr_state_laws]. *)
Definition expr_state_laws_of_no_state_statement : Prop :=
  forall (St : states) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    expr_state_laws St (fun _ => X) (fun _ => U) (fun _ => W).

(* [gtext_held_laws] is [text_held_laws] over a machine. Each of its nine
   readings gives a value held ([creading_held],
   SimplifyStateLawsMachineSpec.v); at each state, a reading takes the values
   of one code to those of another. A toy machine gives its own nine readings
   at its own codes. *)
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

(* [port_text_held_laws] is the instance of [gtext_held_laws] at the machine
   of the text, at the codes of the declared types and of the records of
   their texts. [text_held_laws_iff] says that it is equivalent to
   [text_held_laws]. *)
Definition port_text_held_laws (St : states)
    (Xs : ocaml_state -> expr_readings) (Ws : ocaml_state -> rewrite_readings)
    : Prop :=
  gtext_held_laws opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Continuation_uses_env.t)
    (dcode_of Simplify.env.Continuation_uses_env.t)
    (dcode_of Simplify.decl.Continuation_uses.t)
    (dcode_of Simplify.env.Continuation_uses.t)
    (dcode_of Simplify.decl.One_continuation_use.t)
    (dcode_of Simplify.env.One_continuation_use.t)
    (dcode_of Simplify.decl.Upwards_acc.t)
    (dcode_of Simplify.env.Upwards_acc.t)
    (dcode_of Simplify.decl.Upwards_env.t)
    (dcode_of Simplify.env.Upwards_env.t)
    (dcode_of Simplify.decl.Continuation_shortcut.t)
    (dcode_of Simplify.Continuation_shortcut.t)
    (dcode_of Simplify.decl.Apply_cont_rewrite.t)
    (dcode_of Simplify.Apply_cont_rewrite.t)
    (fun s => da_text (Xs s)) (fun s => de_text (Xs s))
    (fun s => cue_text (Xs s)) (fun s => cu_text (Xs s))
    (fun s => ocu_text (Xs s)) (fun s => ua_text (Xs s))
    (fun s => ue_text (Xs s)) (fun s => cs_text (Ws s))
    (fun s => acr_text (Ws s)).

Definition text_held_laws_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> rewrite_readings),
    text_held_laws St Xs Ws <-> port_text_held_laws St Xs Ws.
