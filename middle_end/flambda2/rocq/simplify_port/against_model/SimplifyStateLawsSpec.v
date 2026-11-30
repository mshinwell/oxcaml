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


(* THE LAWS OVER "AFTER", AS ONE GROUP: what is assumed of the compiler,
   once, by each statement that takes the group as a premise (not every
   statement in the form of the states does); the claims that the
   reached set does not give (SimplifyReachedSpec.v). A group of claims,
   of the readings at each state ([Rs]), the views of two tables ([tc],
   [tn]) and the calls that it speaks of: one that is an argument of the
   group ([alias_of], meant to be [T.alias_type_of]), and two declared
   calls named in it ([Num.Set_.elements], [Num.Pair.Set_.elements]).
   - WHAT IS READ AT A STATE IS READ THE SAME LATER, both ways, for a
     value held ([follows]: simples, types, environments, the types of
     variables; [accumulator_follows]); so are the readings of a
     number and of a set of numbers ([numbers_fixed]).
   - A TABLE KEEPS ITS ENTRIES ([consts_follow], [names_follow]: each
     view follows the states).
   - A CONSTANT IS READ THROUGH THE TABLE OF CONSTANTS ([consts], the
     [consts_read]); A VARIABLE THROUGH THE TABLE OF NAMES ([vars_by_table]:
     a simple held reads as the variable [x] of the model exactly where the
     view [tn] gives it a description that [nr] reads as [x]; MEANT: the
     table of variables of int_ids.ml 474, seen from the simples whose flags
     are those of a variable, 745 to 752).
   - AN ALIAS TYPE READS AS THE MODEL'S ALIAS OF WHAT ITS SIMPLE READS
     AS, at the same state ([alias_by_simple]; the tests' converter,
     tests/semantics/types/type_converter.ml 749, which Rocq does not
     have).
   - THE CONTENTS OF A SET ARE WHAT [Set_.elements] ANSWERS
     ([contents_by_elements], [pair_contents_by_elements]), so that the
     numbers of a set held are held (SimplifyHeldLawsRecordSpec.v);
     ONE IDENTIFIER FOR A NAME in the table of names ([names_one_law]),
     so that a new identifier reads as a name read by no value before
     (SimplifyNameReadingsSpec.v). Nothing is assumed of the unit of
     the entries: the tables hold entries of another unit from the
     start (two counts outside this tree: on the .fl units of the tests, and
     of the compiler's driver on small .ml units).
   A clause is refuted by states satisfying its guards for which its
   asserted reading or preservation relation fails. Nothing here is
   proved.
   Said of the states of the list as it is: when the list grows, the
   group is said again (SimplifyReachedSpec.v).
   THE GROUP OVER A MACHINE, its instance of Simplify's Rocq text proved to be
   this one, and its Example, on a table that changes: the whole named
   group is proved; selected returning witnesses are displayed
   (SimplifyStateLawsMachine*.v).

   THE READING OF AN ENVIRONMENT INTENDED, ACROSS A LOAD: of the whole run,
   fixed at the start: the model's environment that has, besides what the
   environment has, the typing environment of every unit that the loader of
   the start can give, as the files of the run give it. A load
   (Flambda_cmx.load_cmx_file_contents, inside a lookup of a name of
   another unit, types/env/typing_env.ml 431) puts entries of another
   unit in the table. THIS IS THE READING INTENDED; IT IS NOT SHOWN
   THAT THE LAWS FOLLOW FROM IT. OWED, for the instance intended: a
   coherent model environment for the imported names (their
   definitions, and the meanings of the types that name them);
   [env_follows] across a load; that a type which names an imported
   variable is well formed in the environment read and fits it; and
   that a variable of a unit that is not loaded is in no value held. Each
   is owed, not given. These table observations do not establish the
   owed reading, well-formedness or fits claims for a type naming an
   imported variable.

   WHAT IS COUNTED, AND WHAT IS NOT. Two counts outside this tree: one on the
   .fl units of the tests (1021 units, four configurations: a description is
   kept to the end of Simplify, 0 changed of about 130000 a run; a table only
   gains and is never initialised during a run; every identifier of a probed
   call is in its table) and one of the compiler's driver on the 79 units of
   the standard library, with their .cmx (the same, 0 failures; variables
   are imported in 60 units; an imported variable can have the stamp of a
   variable of the current unit). They bear on [consts_follow] and
   [names_follow] (a view keeps its entries) and, for the test of a table on
   the unit and the stamp, on [names_one_law]. NO RUN COUNTS: [follows] (a
   reading made at two states), [numbers_fixed], [accumulator_follows],
   [const_reads_by_table], [vars_by_table], [alias_by_simple],
   [contents_by_elements], [pair_contents_by_elements], nor [names_one_law]
   itself.

   THE FORM OF A GROUP OF THE STATES, so that an Example can give it:
   a call that it speaks of may be an ARGUMENT of the record (here
   [alias_of]; [Num.Set_.elements] and [Num.Pair.Set_.elements] are
   named in it, not arguments), as are the states, the readings and the
   views; a theorem gives the declared call, an Example gives a call of
   its own (SimplifyStatesJointExample.v, over a machine, with the group
   over a machine of SimplifyStateLawsMachineSpec.v, which has its own
   arguments).

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Downwards_acc Flambda2_types Flambda_kind
  Int_ids Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyStatesSpec SimplifyNameReadingsSpec.

Record state_laws (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    {N : Type} (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop)
    (alias_of : SimplifyPort.decl.Flambda_kind.t ->
                SimplifyPort.decl.Simple.t ->
                M SimplifyPort.decl.Flambda2_types.t) : Prop := {
  (* What is read at a state is read the same later. *)
  follows : readings_follow St Rs;
  (* The readings of a number and of a set of them held follow the
     states: the same at a later state. *)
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
  accumulator_follows :
    forall (s s' : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
      stays St s s' -> held St s dacc ->
      (accumulator_reads (Rs s') dacc tenv <->
       accumulator_reads (Rs s) dacc tenv);
  (* A constant is read through the table of constants, which keeps
     its entries. *)
  consts : consts_read St Rs tc cr;
  (* A variable is read through the table of names, which keeps its
     entries. *)
  names_follow : view_follows St tn;
  vars_by_table :
    forall (s : ocaml_state) (v : SimplifyPort.decl.Simple.t)
      (x : FlambdaModel.variable),
      ok St s -> held St s v ->
      (simple_reads (Rs s) v (FlambdaModel.Var x) <-> reads_at tn nr s v x);
  (* THE CONTENTS OF A SET OF NUMBERS ARE WHAT [Set_.elements]
     ANSWERS: on a set held, at a state with [ok], it returns at that
     state the list that the reading gives. With [held_parts_by_call]
     (SimplifyHeldLawsSpec.v) every number of the contents of a set
     held is held ([contents_held], proved). ASSUMED. Read:
     stdlib/set.ml [elements], in [Make]; the order of [fold], as the
     landed [set_fold]. *)
  contents_by_elements :
    forall (s : ocaml_state) (nums : Num.Set_.t),
      ok St s -> held St s nums ->
      exists n : nat,
        run (Num.Set_.elements nums) n s
        = Returned (contents_of (Rs s) nums) s;
  (* The same for a set of pairs. ASSUMED. Read: the same lines;
     numbers/target_ocaml_int.ml 621 to 626. *)
  pair_contents_by_elements :
    forall (s : ocaml_state) (ps : Num.Pair.Set_.t),
      ok St s -> held St s ps ->
      exists n : nat,
        run (Num.Pair.Set_.elements ps) n s
        = Returned (pair_contents_of (Rs s) ps) s;
  (* ONE IDENTIFIER FOR A NAME in the table of names
     ([names_one], SimplifyNameReadingsSpec.v): two identifiers that
     the view [tn] reads, at one state with [ok], as one variable of
     the model are one. With [names_follow], a new identifier reads as
     a variable that no value read before reads as ([name_new_unread],
     proved). ASSUMED. Meant: the table of int_ids.ml 474 finds a
     description by its contents (one description, one identifier);
     [nr] reads the unit, the stamp and the coercion of a description,
     so that the entries of another unit that the table holds from the
     start, and two coercions of one variable, read apart. Seen in counts
     outside this tree: on the .fl units of the tests (every identifier of a
     probed call is in its table; every fresh creation makes a new entry of
     the current unit) and of the compiler's driver on the 79 units of the
     standard library: an imported variable can have the stamp of a variable
     of the current unit, so the table's test, and the reading, is of the
     unit and the stamp). *)
  names_one_law : names_one St tn nr;
  (* An alias type made of a simple reads, at the state after, as the
     model's alias of what the simple reads as there. *)
  alias_by_simple :
    forall (k : SimplifyPort.decl.Flambda_kind.t)
      (v : SimplifyPort.decl.Simple.t),
      if_returns_ok St (k, v) (alias_of k v)
        (fun _ ty s' =>
           forall (m : FlambdaModel.simple)
             (ty_m : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type),
             simple_reads (Rs s') v m -> type_reads (Rs s') ty ty_m ->
             OxCamlFlambda2Types.FlambdaTypeGrammar.get_alias_opt ty_m
             = Some m)
}.
