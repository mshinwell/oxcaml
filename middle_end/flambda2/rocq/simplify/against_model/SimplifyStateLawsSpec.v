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


(* [state_laws] is one group of unproved claims about a record of states
   [St], the readings [Rs] at each state, and two views of the compiler's
   tables of identifiers, [tc] for constants and [tn] for names. A view gives
   the description, if any, that the table of a state holds for an
   identifier; [cr] and [nr] relate descriptions to constants and variables
   of the model. Each statement that takes the group as a premise assumes all
   of it. The group holds the claims that the states reached by the list of
   record do not give (SimplifyReachedSpec.v). README.md explains the terms
   reading, held, state laws and states of record.

   The group relates readings at later states, table entries to model
   constants and variables, set contents to the lists returned by the two
   elements calls, and the readings of an alias type to those of its simple.
   Each view keeps its entries. Nothing is assumed of the compilation unit of
   an entry.
   [alias_of] is meant to be [T.alias_type_of]. SimplifyStateLawsMachineSpec.v
   states the group over any machine.

   The intended reading of a typing environment is fixed for the whole run:
   besides what the environment holds, it holds the typing environment of
   every unit that the loader can give from the files of the run. Looking up
   a name from another unit can load that unit and add its entries to the
   tables (Flambda_cmx.load_cmx_file_contents, types/env/typing_env.ml line
   431).
   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Downwards_acc Flambda2_types Flambda_kind
  Int_ids Simple.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyStatesSpec SimplifyNameReadingsSpec.

Record state_laws (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    {N : Type} (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (alias_of : Simplify.decl.Flambda_kind.t ->
                Simplify.decl.Simple.t ->
                M Simplify.decl.Flambda2_types.t) : Prop := {
  (* [readings_follow] gives the laws for simples, types, typing environments
     and the types of variables in an accumulator. *)
  follows : readings_follow St Rs;
  (* The readings of a held number, set of numbers or set of pairs are the
     same at a later state. *)
  numbers_fixed :
    forall s s' : ocaml_state,
      stays St s s' ->
      (forall i : Num.t, held St s i ->
         value_of (Rs s') i = value_of (Rs s) i
         /\ (fits (Rs s') i <-> fits (Rs s) i))
      /\ (forall nums : Num.Set_.t, held St s nums ->
            contents_of (Rs s') nums = contents_of (Rs s) nums)
      /\ (forall ps : Num.Pair.Set_.t, held St s ps ->
            pair_contents_of (Rs s') ps = pair_contents_of (Rs s) ps);
  (* For each [tenv], [accumulator_reads] of a held accumulator holds at a
     later state if and only if it holds at the earlier one. *)
  accumulator_follows :
    forall (s s' : ocaml_state) (dacc : Simplify.decl.Downwards_acc.t)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
      stays St s s' -> held St s dacc ->
      (accumulator_reads (Rs s') dacc tenv <->
       accumulator_reads (Rs s) dacc tenv);
  (* At a state with [ok], a held simple has the model constant [c] as its
     reading if and only if [tc] gives it a description that [cr] relates to
     [c]. The table keeps its entries at later states ([consts_read]). *)
  consts : consts_read St Rs tc cr;
  (* The table of names keeps its entries at later states. *)
  names_follow : view_follows St tn;
  (* At a state with [ok], a held simple has the model variable [x] as its
     reading if and only if [tn] gives it a description that [nr] relates to
     [x]. [tn] is meant to be the table of variables of int_ids.ml line 474,
     seen from simples with the flags of a variable (lines 745 to 752). *)
  vars_by_table :
    forall (s : ocaml_state) (v : Simplify.decl.Simple.t)
      (x : FlambdaIdentifiers.variable),
      ok St s -> held St s v ->
      (simple_reads (Rs s) v (FlambdaIdentifiers.Var x) <-> reads_at tn nr s v x);
  (* At a state with [ok], [Num.Set_.elements] of a held set returns the
     contents that the reading gives, and leaves the state unchanged.
     Compiler source read: stdlib/set.ml, [elements] in [Make], in the
     order of [fold], as in [set_fold]. *)
  contents_by_elements :
    forall (s : ocaml_state) (nums : Num.Set_.t),
      ok St s -> held St s nums ->
      exists n : nat,
        run (Num.Set_.elements nums) n s
        = Returned (contents_of (Rs s) nums) s;
  (* [Num.Pair.Set_.elements] does the same for a held set of pairs. Compiler
     source read: the same lines, and numbers/target_ocaml_int.ml 621 to 626. *)
  pair_contents_by_elements :
    forall (s : ocaml_state) (ps : Num.Pair.Set_.t),
      ok St s -> held St s ps ->
      exists n : nat,
        run (Num.Pair.Set_.elements ps) n s
        = Returned (pair_contents_of (Rs s) ps) s;
  (* At a state with [ok], at most one identifier has a description in [tn]
     that [nr] relates to a given model variable ([names_one]). [nr] is meant
     to depend on the unit, stamp and coercion of a description. *)
  names_one_law : names_one St tn nr;
  (* If [alias_of k v] returns [ty] from a state with [ok] that holds [k] and
     [v], then at the state after, for any readings [m] of [v] and [ty_m] of
     [ty], [ty_m] is an alias type of [m]. This follows the converter of the
     tests, tests/semantics/types/type_converter.ml line 749. *)
  alias_by_simple :
    forall (k : Simplify.decl.Flambda_kind.t)
      (v : Simplify.decl.Simple.t),
      if_returns_ok St (k, v) (alias_of k v)
        (fun _ ty s' =>
           forall (m : FlambdaIdentifiers.simple)
             (ty_m : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type),
             simple_reads (Rs s') v m -> type_reads (Rs s') ty ty_m ->
             OxCamlFlambda2Types.FlambdaTypeGrammar.get_alias_opt ty_m
             = Some m)
}.
