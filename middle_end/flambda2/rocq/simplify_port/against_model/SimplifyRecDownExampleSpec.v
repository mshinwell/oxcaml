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



(* THE WAY DOWN OF A RECURSIVE Let_cont AT THE SMALL MACHINE OF
   SimplifyExprCorrectExampleSpec.v, AGAINST TWO CONDITIONS THAT THE
   CLAUSE OF A RECURSIVE Let_cont ASKS OF THE TEXT OF SIMPLIFY
   (SimplifyLetContRecursiveClausesSpec.v, of the writer of the
   Let_cont cases: the environment of each handler; the entries of
   the group, [entries_admit] of FlambdaModelExitsSpec.v). Statements
   and definitions only; the proofs are in
   SimplifyRecDownExampleProofs.v.

   THE MACHINE IS MADE UP: nothing here is of the compiler, and no
   function of the Rocq text of Simplify is used. The typing
   environment of the machine is the one of the model. THE TERMS OF
   THE MACHINE HAVE NO RUN OF THEIR OWN: the exits of a term are
   those of a term of the model, and what ties the two is given, not
   shown (see WHAT IS TAKEN).

   WHAT THE LOOP OF THE MACHINE DOES ([ix_rec_loop]): the handler
   taken is the one that comes before the others, in the group, among
   those not yet taken whose continuation has a use in the
   accumulator; it goes down in the environment of the Let_cont with
   its parameter a variable of which nothing is known
   ([ix_add_unknown]); where no handler may be taken the loop ends.

   WHAT IS STATED.
   1. THE WAY DOWN KEEPS THE USES: where the run of the way down
      RETURNS, a run of the continuation returns the same on some
      accumulator that has the uses of the accumulator of the call,
      with new uses before them ([rx_grows]):
      [example_simplify_expr_keeps_uses_statement].
   2. THE END OF THE LOOP, for each function for a term that keeps the
      uses: where the run of the loop RETURNS [out] at the counter [c'],
      [out] and [c'] are what a run of the continuation of the Let_cont
      returns, at the same fuel of the run, from a counter that is not
      below the counter of the call, on an accumulator that has the uses
      of the accumulator of the loop with new uses before them (the
      statement does not say that the loop called the continuation, nor
      how often), and
      - A HANDLER THAT WAS NOT TAKEN HAS NO USE in that accumulator;
      - each handler taken in this run is the one that the group
        answers for its continuation ([rx_first]):
      [example_rec_loop_correct_statement].
   3. The same of a run of the way down on a recursive Let_cont, from
      the accumulator of the call:
      [example_let_cont_recursive_down_loop_correct_statement].
   4. THE ENVIRONMENT OF A HANDLER IS THE ONE THAT THE MODEL MAKES
      ([handler_env], FlambdaSimplifyHandlersSpec.v) for one parameter
      of the kind Value, where the environment of the Let_cont is
      well formed and does not know the parameter. So it holds where
      the handler is entered ([source_shown]), and each variable that
      may occur in terms under the environment of the Let_cont may
      under it:
      [example_rec_handler_environment_source_shown_statement].
   5. THE ENTRIES OF THE GROUP ([entries_admit]) with, for each
      continuation taken, the environment of 4, and none for another
      ([rx_target]):
      [example_rec_loop_entries_admit_statement].
      It is the rule of the model for the entries
      ([entries_admit_shown], FlambdaModelEntriesSpec.v) with two of
      its premises discharged by 2 and 4.
   6. Two runs of the way down on a group of one handler whose
      continuation is used by no term: from an accumulator with no
      use the handler is not taken; from an accumulator that has a
      use of that continuation, recorded before the Let_cont, it is
      taken:
      [example_rec_loop_outer_use_takes_handler_statement].

   WHAT IS TAKEN in 5, and not shown at the machine.
   - A group of the model that has, in the same order, the
     continuations of the group of the machine, each with the one
     parameter of the machine's handler at the kind Value
     ([rx_group_reads]). The terms of the model's handlers and the
     body of the model are not tied to the terms of the machine.
   - The environment of the Let_cont is well formed, and knows no
     parameter of a handler taken. The machine does not open the
     binder of a handler, so no run of it gives the second.
   - For the body and for each handler taken, under its environment,
     and for each continuation of the group, a list of uses of the
     model that covers the exits ([exits_shown]): what the way down
     of the text gives for a term.
   - Each such list is empty for a continuation that has no use in
     the accumulator of the end. The uses of the machine have no
     environment; nothing more ties a list to them.
   - [entry_good], for each list.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith String List.
Require SimplifyPort.Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyExprInductionSpec SimplifyExprCorrectExampleSpec.
(* The names of the model, last. *)
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaSimplifyHandlersSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelEntriesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The way down keeps the uses                                           *)
(* ======================================================================== *)

(* The second accumulator has the uses of the other, with new uses
   before them. *)
Definition rx_grows (dacc dacc' : ix_dacc) : Prop :=
  exists new : list (continuation * nat * ix_use_args),
    ix_da_uses dacc' = new ++ ix_da_uses dacc.

Definition rx_any (_ : unit) (_ : nat) (_ : ix_dacc) (_ : ix_expr) : Prop :=
  True.

Definition rx_grown (_ : unit) (_ : nat) (dacc : ix_dacc) (_ : ix_expr)
    (_ : nat) (dacc' : ix_dacc) (_ : ix_simplified) : Prop :=
  rx_grows dacc dacc'.

(* A FUNCTION FOR A TERM KEEPS THE USES ([gcalled]): where its run
   RETURNS an answer at a counter, that answer and that counter are what
   a run of the continuation returns, at the same fuel of the run, from
   a counter that is not below the counter of the call, on an
   accumulator that has the uses of the one given with new uses before
   them. It does not say that the function called the continuation, nor
   how often. *)
Definition rx_keeps_uses
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    : Prop :=
  @gcalled ix_machine ix_ok ix_stays unit ix_dacc ix_expr ix_dacc
    ix_simplified (ix_simplified * ix_dacc) rx_any rx_grown simplify_expr.

Definition example_simplify_expr_keeps_uses_statement : Prop :=
  forall f : Port_monad.fuel, rx_keeps_uses (ix_simp f).

(* ======================================================================== *)
(* 2. The end of the loop                                                   *)
(* ======================================================================== *)

(* The continuations of the handlers simplified. *)
Definition rx_conts
    (simplified : list (continuation * variable * ix_simplified))
    : list continuation :=
  map
    (fun entry : continuation * variable * ix_simplified => fst (fst entry))
    simplified.

(* The handler that a group answers for a continuation: the one that
   comes before the others among those of that continuation. *)
Definition rx_first (handlers : list (continuation * variable * ix_expr))
    (k : continuation) : option (continuation * variable * ix_expr) :=
  find
    (fun h : continuation * variable * ix_expr => Pos.eqb (fst (fst h)) k)
    handlers.

(* WHAT HOLDS AT THE END OF A RUN OF THE LOOP that started from the
   accumulator [dacc] with the handlers [simplified] done, of the
   accumulator [dacc_end] and the handlers [more] on which (with the
   environment of the Let_cont, and [more] before those) a run of the
   continuation of the Let_cont gives what the loop returns: the uses
   grew; a handler of the group that was not taken has no use in
   [dacc_end]; each handler of [more] is the one that the group answers
   for its continuation. *)
Definition rx_loop_end (handlers : list (continuation * variable * ix_expr))
    (simplified more : list (continuation * variable * ix_simplified))
    (dacc dacc_end : ix_dacc) : Prop :=
  rx_grows dacc dacc_end
  /\ (forall h : continuation * variable * ix_expr,
        In h handlers ->
        ~ In (fst (fst h)) (rx_conts (more ++ simplified)) ->
        ix_uses_of (fst (fst h)) (ix_da_uses dacc_end) = [])
  /\ forall entry : continuation * variable * ix_simplified,
       In entry more ->
       exists term : ix_expr,
         rx_first handlers (fst (fst entry)) = Some (fst entry, term).

Definition example_rec_loop_correct_statement : Prop :=
  forall
    (simplify_expr :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (tenv : IXE.t) (handlers : list (continuation * variable * ix_expr))
    (down_to_up : ix_d2u) (se_body : ix_simplified)
    (fuel : Port_monad.fuel)
    (simplified : list (continuation * variable * ix_simplified))
    (dacc : ix_dacc) (n c : nat) (out : ix_simplified * ix_dacc) (c' : nat),
    rx_keeps_uses simplify_expr ->
    ix_rec_loop simplify_expr tenv handlers down_to_up se_body fuel
      (rx_conts simplified) simplified dacc n c
    = GReturned out c' ->
    exists (c1 : nat) (dacc_end : ix_dacc)
      (more : list (continuation * variable * ix_simplified)),
      c <= c1
      /\ down_to_up (ix_with_tenv tenv dacc_end)
           (ix_add_let_cont_rec (rev (more ++ simplified)) se_body) n c1
         = GReturned out c'
      /\ rx_loop_end handlers simplified more dacc dacc_end.

(* The same of a run of the way down on a recursive Let_cont. *)
Definition example_let_cont_recursive_down_loop_correct_statement : Prop :=
  forall (f : Port_monad.fuel) (dacc : ix_dacc)
    (handlers : list (continuation * variable * ix_expr)) (body : ix_expr)
    (down_to_up : ix_d2u) (n c : nat) (out : ix_simplified * ix_dacc)
    (c' : nat),
    ix_simplify_expr f dacc (Ix_let_cont_rec handlers body) down_to_up n c
    = GReturned out c' ->
    exists (c1 : nat) (dacc_end : ix_dacc)
      (simplified : list (continuation * variable * ix_simplified))
      (se_body : ix_simplified),
      c <= c1
      /\ down_to_up (ix_with_tenv (ix_da_tenv dacc) dacc_end)
           (ix_add_let_cont_rec (rev simplified) se_body) n c1
         = GReturned out c'
      /\ rx_loop_end handlers [] simplified dacc dacc_end.

(* ======================================================================== *)
(* 3. The environment of a handler                                          *)
(* ======================================================================== *)

Definition example_rec_handler_environment_source_shown_statement : Prop :=
  forall (tenv : IXE.t) (p : variable) (metadata : handler_metadata),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var p) = false ->
    hm_params_kinds metadata = [FlambdaKindModel.Value] ->
    handler_env tenv [p] metadata = Some (ix_add_unknown tenv p)
    /\ source_shown tenv [p] metadata (ix_add_unknown tenv p)
    /\ forall x : variable,
         in_scope_in_terms tenv x ->
         in_scope_in_terms (ix_add_unknown tenv p) x.

(* ======================================================================== *)
(* 4. The entries of the group                                              *)
(* ======================================================================== *)

(* A handler of the model reads a handler of the machine: the same
   continuation, the one parameter of the machine's handler, and the
   kind Value for it. The term is not read. *)
Definition rx_handler_reads (h : continuation * variable * ix_expr)
    (h_m : continuation * continuation_handler) : Prop :=
  fst h_m = fst (fst h)
  /\ exists (metadata : handler_metadata) (term : expr),
       snd h_m = Handler [snd (fst h)] metadata term
       /\ hm_params_kinds metadata = [FlambdaKindModel.Value].

Definition rx_group_reads
    (handlers : list (continuation * variable * ix_expr))
    (handlers_m : list (continuation * continuation_handler)) : Prop :=
  Forall2 rx_handler_reads handlers handlers_m.

(* THE ENVIRONMENTS AFTER THE LOOP: a continuation taken has the
   environment of the Let_cont with the parameter of its handler a
   variable of which nothing is known; another has none. *)
Definition rx_target (tenv : IXE.t)
    (handlers : list (continuation * variable * ix_expr))
    (taken : list continuation) (k : continuation) : option Typing_env.t :=
  if existsb (Pos.eqb k) taken
  then
    match rx_first handlers k with
    | Some h => Some (ix_add_unknown tenv (snd (fst h)))
    | None => None
    end
  else None.

(* [uses] are the uses of the accumulator of the end of the loop;
   [taken] the continuations of the handlers taken. *)
Definition example_rec_loop_entries_admit_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (tenv : IXE.t)
    (handlers : list (continuation * variable * ix_expr))
    (handlers_m : list (continuation * continuation_handler)) (body_m : expr)
    (taken : list continuation)
    (uses : list (continuation * nat * ix_use_args))
    (uses_of_body : continuation -> list (Typing_env.t * list simple))
    (uses_of_handler :
       continuation -> continuation -> list (Typing_env.t * list simple)),
    rx_group_reads handlers handlers_m ->
    typing_env_well_formed tenv = true ->
    (* No parameter of a handler taken is known. *)
    (forall h : continuation * variable * ix_expr,
       In h handlers ->
       In (fst (fst h)) taken ->
       Typing_env.mem None tenv (Name_var (snd (fst h))) = false) ->
    (* The end of the loop: a handler not taken has no use. *)
    (forall h : continuation * variable * ix_expr,
       In h handlers ->
       ~ In (fst (fst h)) taken -> ix_uses_of (fst (fst h)) uses = []) ->
    (* A list of the model is empty where no use is recorded. *)
    (forall k : continuation,
       ix_uses_of k uses = [] ->
       uses_of_body k = []
       /\ forall k_from : continuation, uses_of_handler k_from k = []) ->
    (forall (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr)
       (target_env : Typing_env.t),
       lookup k handlers_m = Some (Handler params metadata handler) ->
       rx_target tenv handlers taken k = Some target_env ->
       entry_good good params (uses_of_body k) target_env
       /\ forall k_from : continuation,
            entry_good good params (uses_of_handler k_from k) target_env) ->
    (* The exits of the body, and of each handler taken. *)
    (forall (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr) (def_vars : env),
       lookup k handlers_m = Some (Handler params metadata handler) ->
       exits_shown (within good tenv def_vars) tenv body_m k metadata
         (uses_of_body k)) ->
    (forall (k_from : continuation) (params_from : list variable)
       (metadata_from : handler_metadata) (handler_from : expr)
       (target_from : Typing_env.t) (k : continuation)
       (params : list variable) (metadata : handler_metadata)
       (handler : expr) (def_vars : env),
       lookup k_from handlers_m
       = Some (Handler params_from metadata_from handler_from) ->
       rx_target tenv handlers taken k_from = Some target_from ->
       lookup k handlers_m = Some (Handler params metadata handler) ->
       exits_shown (within good tenv def_vars) target_from handler_from k
         metadata (uses_of_handler k_from k)) ->
    entries_admit good tenv (rx_target tenv handlers taken) handlers_m
      body_m.

(* ======================================================================== *)
(* 5. Two runs                                                              *)
(* ======================================================================== *)

(* A group of one handler; no term applies its continuation. *)
Definition rx_e_unused : ix_expr :=
  Ix_let_cont_rec [(ix_k3, ix_p, Ix_invalid ""%string)]
    (Ix_invalid ""%string).

(* An accumulator that has one use of that continuation. *)
Definition rx_dacc_outer : ix_dacc :=
  Ix_da IXI.call_env [(ix_k3, 0, Ix_use_simples [])] [].

Definition rx_returns : ix_d2u := fun dacc se => ix_ret (se, dacc).

Definition rx_se_invalid : ix_simplified :=
  Ix_se Ix_chain_end (Ix_term_invalid ""%string).

Definition example_rec_loop_outer_use_takes_handler_statement : Prop :=
  ix_simplify_expr (ix_fuel 2) ix_dacc0 rx_e_unused rx_returns 2 1
  = GReturned
      (Ix_se (Ix_chain_let_cont_rec [] Ix_chain_end)
         (Ix_term_invalid ""%string),
       ix_dacc0)
      1
  /\ ix_simplify_expr (ix_fuel 2) rx_dacc_outer rx_e_unused rx_returns 2 1
     = GReturned
         (Ix_se
            (Ix_chain_let_cont_rec [(ix_k3, ix_p, rx_se_invalid)]
               Ix_chain_end)
            (Ix_term_invalid ""%string),
          rx_dacc_outer)
         1.
