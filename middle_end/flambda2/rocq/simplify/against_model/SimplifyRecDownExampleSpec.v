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



(* The statements here, proved in SimplifyRecDownExampleProofs.v, are about the
   made-up machine of SimplifyExprCorrectExampleSpec.v, which uses no function
   of the Rocq text of Simplify. They check the way down of a recursive
   [Let_cont] against two conditions of its clause
   (SimplifyLetContRecursiveClausesSpec.v): the environment of each handler and
   the entries of the group. README.md explains the terms model, Rocq text of
   Simplify and the way down. The loop of the machine, [ix_rec_loop], takes the
   first handler whose continuation is not yet taken and has a use in the
   accumulator, and simplifies it with its parameter added to the environment
   of the [Let_cont] ([ix_add_unknown]).

   - [example_simplify_expr_keeps_uses_statement]: the way down keeps the uses.
   - [example_rec_loop_correct_statement]: if the function for a term keeps
     the uses, then where the loop returns, a run of the continuation of the
     [Let_cont] returns the same, on an accumulator with [rx_loop_end].
     [example_let_cont_recursive_down_loop_correct_statement]: the same for
     the way down on a recursive [Let_cont].
   - [example_rec_handler_environment_source_shown_statement]: for a well
     formed environment that does not bind the one parameter, of the kind
     [Value], [handler_env] is [ix_add_unknown] and [source_shown] holds of it.
   - [example_rec_loop_entries_admit_statement]: [entries_admit] holds with
     the environments [rx_target].
   - [example_rec_loop_outer_use_takes_handler_statement]: of two runs on a
     group of one handler, only the one whose accumulator has a use of the
     continuation takes the handler. *)

From Stdlib Require Import ZArith String List.
Require Simplify.Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyExprInductionSpec SimplifyExprCorrectExampleSpec.
(* The names of the model are imported last. *)
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaSimplifyHandlersSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinExitsSpec FlambdaModelEntriesSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The way down keeps the uses                                           *)
(* ======================================================================== *)

(* The uses of [dacc'] are those of [dacc] with new uses before them. *)
Definition rx_grows (dacc dacc' : ix_dacc) : Prop :=
  exists new : list (continuation * nat * ix_use_args),
    ix_da_uses dacc' = new ++ ix_da_uses dacc.

Definition rx_any (_ : unit) (_ : nat) (_ : ix_dacc) (_ : ix_expr) : Prop :=
  True.

Definition rx_grown (_ : unit) (_ : nat) (dacc : ix_dacc) (_ : ix_expr)
    (_ : nat) (dacc' : ix_dacc) (_ : ix_simplified) : Prop :=
  rx_grows dacc dacc'.

(* A function for a term keeps the uses ([gcalled]) if, wherever its run
   returns an answer and a counter, a run of the continuation at the same
   fuel returns them, from a counter not below that of the call, on an
   accumulator whose uses are those of the accumulator given, with new uses
   before them. *)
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

(* The continuations of the simplified handlers. *)
Definition rx_conts
    (simplified : list (continuation * variable * ix_simplified))
    : list continuation :=
  map
    (fun entry : continuation * variable * ix_simplified => fst (fst entry))
    simplified.

(* The handler that a group gives for a continuation: the first handler
   of the group for that continuation. *)
Definition rx_first (handlers : list (continuation * variable * ix_expr))
    (k : continuation) : option (continuation * variable * ix_expr) :=
  find
    (fun h : continuation * variable * ix_expr => Pos.eqb (fst (fst h)) k)
    handlers.

(* What holds at the end of a run of the loop from [dacc], with
   [simplified] already done and [more] simplified by the run: the uses of
   [dacc] grow to those of [dacc_end]; a continuation of the group outside
   [rx_conts (more ++ simplified)] has no use in [dacc_end]; and each entry
   of [more] has the continuation and parameter of [rx_first] of its
   continuation. *)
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

(* The same statement for a run of the way down on a recursive [Let_cont],
   from the accumulator of the call. *)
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
    hm_params_kinds metadata = [FlambdaKind.Value] ->
    handler_env tenv [p] metadata = Some (ix_add_unknown tenv p)
    /\ source_shown tenv [p] metadata (ix_add_unknown tenv p)
    /\ forall x : variable,
         in_scope_in_terms tenv x ->
         in_scope_in_terms (ix_add_unknown tenv p) x.

(* ======================================================================== *)
(* 4. The entries of the group                                              *)
(* ======================================================================== *)

(* The model's handler [h_m] matches the machine's handler [h]: the same
   continuation and the one parameter of [h], at the kind [Value]. *)
Definition rx_handler_reads (h : continuation * variable * ix_expr)
    (h_m : continuation * continuation_handler) : Prop :=
  fst h_m = fst (fst h)
  /\ exists (metadata : handler_metadata) (term : expr),
       snd h_m = Handler [snd (fst h)] metadata term
       /\ hm_params_kinds metadata = [FlambdaKind.Value].

Definition rx_group_reads
    (handlers : list (continuation * variable * ix_expr))
    (handlers_m : list (continuation * continuation_handler)) : Prop :=
  Forall2 rx_handler_reads handlers handlers_m.

(* The environments after the loop: a continuation in [taken] that has a
   handler in the group has [tenv] with the parameter of its first handler
   added ([ix_add_unknown]); any other continuation has none. *)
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

(* The caller supplies [taken], [uses] and the model's use lists. For each
   continuation in the group, those lists must cover exits to it from the
   body and from each group handler with a target environment. Only the
   premise that a continuation of the group outside [taken] has no use in
   [uses] follows from a run of the machine ([rx_loop_end]); no statement
   here gives the others. The loop uses the selected handler's parameter
   without opening its binder, so the run does not establish freshness. *)
(* CR-someday mshinwell: [example_rec_loop_entries_admit_statement] concerns
   exits of model terms. This file gives no execution of the machine's terms
   to compare with them. *)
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
    (* [tenv] does not bind the parameter of any handler of the group whose
       continuation is in [taken]. *)
    (forall h : continuation * variable * ix_expr,
       In h handlers ->
       In (fst (fst h)) taken ->
       Typing_env.mem None tenv (Name_var (snd (fst h))) = false) ->
    (* A continuation of the group outside [taken] has no use in [uses]. *)
    (forall h : continuation * variable * ix_expr,
       In h handlers ->
       ~ In (fst (fst h)) taken -> ix_uses_of (fst (fst h)) uses = []) ->
    (* The lists of the model are empty for a continuation that has no use
       in [uses]. *)
    (forall k : continuation,
       ix_uses_of k uses = [] ->
       uses_of_body k = []
       /\ forall k_from : continuation, uses_of_handler k_from k = []) ->
    (* [entry_good] holds of the lists of the model of each continuation of
       the group that has an environment by [rx_target]. *)
    (forall (k : continuation) (params : list variable)
       (metadata : handler_metadata) (handler : expr)
       (target_env : Typing_env.t),
       lookup k handlers_m = Some (Handler params metadata handler) ->
       rx_target tenv handlers taken k = Some target_env ->
       entry_good good params (uses_of_body k) target_env
       /\ forall k_from : continuation,
            entry_good good params (uses_of_handler k_from k) target_env) ->
    (* The lists of the model cover the exits of the model's body, and of
       each handler that has an environment by [rx_target] ([exits_shown]). *)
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

(* A group of one handler, whose continuation no term applies. *)
Definition rx_e_unused : ix_expr :=
  Ix_let_cont_rec [(ix_k3, ix_p, Ix_invalid ""%string)]
    (Ix_invalid ""%string).

(* An accumulator with one use of that continuation. *)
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
