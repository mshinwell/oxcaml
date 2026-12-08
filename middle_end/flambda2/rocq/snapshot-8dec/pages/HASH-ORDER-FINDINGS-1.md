# Hash order in Flambda 2: the findings so far

8 December 2026, for the owner. Each number below is copied from the
record named beside it. Commit numbers (2, 8, 56, ...) are the items of
`compiler-fixes/INDEX.for-the-human.md`; all are on the local branch
`flambda2-compiler-fixes` (stable tip d61b54f41d). Nothing is pushed
and nothing is upstream. Paths are under
`TEAM-FOLDER/`.

## 1. The root

- A name is an integer. Upstream, `Table_by_int_id.add` takes it from
  a hash of the datum, and on a collision the next free integer
  (`algorithms/table_by_int_id.ml`, line 75 at 07a23cd839).
- For a variable the hash is of the compilation unit and the stamp.
  The text of the name is not hashed (`identifiers/int_ids.ml`,
  276 to 278). For a symbol it is a hash of the linkage name. For a
  constant it is a hash of the payload.
- Every map and set of names is a Patricia tree keyed by that
  integer. So `fold`, `iter`, `min_elt` and `choose` go in hash order.
- That order moves when the file is renamed, and when one more name
  is made earlier (every later stamp shifts). On a collision it also
  depends on which datum was interned first.
- Collisions happen. The tester counted 5 in each of two runs of
  853,996 and 911,733 additions (its record t70).
- The seed is not the cause. Commit 2 (48b7cdd62d) makes the seed a
  constant, and the order still moves.

## 2. What the order can change

- A. Whether a fault of the compiler shows: wrong code under one file
  name, right code under another.
- B. The term: the order of parameters, which alias is canonical, how
  many variables are made.
- C. Stamps and the names of lifted symbols only: the object bytes
  differ, the term is the same up to renaming.
- D. Printed output only: dumps, and the bytes of the .cmx file.

## 3. Grade A: upstream #8191 and the file name (found 8 December)

- With #8191 on the upstream base, at `-O3` with the n-way join, the
  tester's q1u.ml prints 5 where 4 is right under 18 of 20 file names.
- Cause of the dependence (B3): `Meet_env.add_env_extension` adds the
  equations of an extension in `Name.Map.fold` order. One extension of
  three equations decides: of its 6 orders, 1 gives right code.
- With that fold put in stamp order, B3's program is wrong under 27
  of 27 names. So the order is not the fault. It hides the fault under
  some names.
- State: the guard on the advised head (cd4ff0e6dd) compiles these
  programs right. Recipe for upstream:
  `compiler-fixes/root/UPSTREAM-8191-ALONE-1.md`. B3's page:
  `overnight-8dec/stream-b/b3/NAME-ORDER-8191-1.md`.

## 4. Grade B: places fixed on the branch

Each place went in the order of the numbers of names. Each now goes in
an order that the term gives.

- 8 (e900508c5d). Parameters that continuation lifting adds, with
  match-in-match. Tests `name_order_lifted_cont_params_{1,2}.ml`.
- 10, 30 (86c6cad49d, 1cdbbb24b2). Mutable unboxing: the parameters
  for blocks, and the order in which continuations are rewritten.
  Tests `name_order_mutable_unboxing_{1,2}.ml`. Commit 10 reorders
  parameters in camlinternalFormat and camlinternalOO at `-O3`.
- 17 (df3353a8ff). CSE: which right-hand side is kept when two
  equations meet. It decided whether a `cse_param` was made, so the
  later stamps and the names of lifted symbols.
- 19 (c4c39cb23c). The lets for the projections of a lifted constant.
  Tests `name_order_lifted_projections_{1,2}.ml`.
- 24 (b6902476ce). Extra parameters for aliases: now in the order of
  definition. Three units of the standard library change.
- 32 (28beca9302). The equations of an extension are added in order
  (variables by unit then stamp, then symbols by linkage name). Each
  addition is a meet. In the n-way join the order can decide which
  existential variables are made.
- 33 (70e54f06fb). The reduction of inverse relations.
- 34 (2dad780805). `Alias_set.find_best`: the alias used by the
  binary join, by switch merging and by CSE.
- 31, 35, 36, 39, 57, 58. The variables that a level defines, and the
  variables that the n-way join makes and picks.
- 6, 7, 18. Recursive groups of continuations. No input builds a group
  of more than one handler today, so no output changes. Commit 7
  resolves and removes ncourant's review note (a someday note) that
  named this dependence on the name of the compilation unit.
- 9, 21. Code ids of a set of closures; the order in which `cse_param`
  variables are made. Grade C: stamps only.

How a test shows it: one function, compiled with and without an
unrelated definition before it, gives two orders at the base and one
order now.

## 5. The root change (commit 56, e63f9ec860)

- `Table_by_int_id.add` numbers a datum from a counter, in the order
  of creation. A second table keeps one number for a datum met twice.
- Maps and sets of names then go in the order of creation. No hash
  and no file name moves them. The .cmx format does not change.
- Measured by the writer (`compiler-fixes/root/ROOT-CHANGE-RESULT-1.md`):
  0 objects of the standard library differ; no change of compile time
  was seen; peak memory on camlinternalFormat goes from about
  161,000 kB to about 168,500 kB.
- Review: a Null imported after `Int_ids.reset` got a second number.
  Mended by commit 60 (fc528aaa49).
- After 56, most sorts of section 4 give the order of creation again.
  They still fix the order for variables of other units.
- The Rocq work stands on this commit: its text of the makers of
  names is a counter, and no theorem names a hash.

## 6. Grade D: printed output

- 23, 25, 71. Equations of a level, and sets and maps of names, print
  in the order of the text of the names.
- 38, 40, 42. Code ids of an indirect call.
- 44 (b3aa55f3d9). The .cmx list of symbols without equations is
  written in name order.

## 7. Related finds of 8 December: other orders that the term does not give

- A variant kind is compared and hashed by the shape of a balanced
  set and map (`kinds/flambda_kind.ml`, line 859: `Stdlib.compare`,
  `Hashtbl.hash`). One kind built in two orders is "not equal". A
  source with a GADT makes both orders; in 30 programs B3 found no
  comparison of two such kinds. Candidate 2bbaaa2d32, gate passed.
- Two aliased variables of one other unit have the same binding time,
  so the canonical one is the second given: it depends on the order
  of the calls. Upstream stops on it under
  `-dflambda-heavy-invariants`. Candidate f8aab720a4 orders them by
  stamp. Its gate passed (the keeper: 2798 tests passed, 0 failed).
  B4: with the fix, the canonical element is the same in both
  orders in 98 rows of 98.

## 8. Not fixed

- `Bindings_in_target_env.fold_existential_variables` (n-way join)
  still goes in map order.
- Symbols are ordered by linkage name. A stamp inside a name that
  gains a digit can move one. Left by your ruling (fixed names).
- `Downwards_env.add_lifted_constant_state` adds extensions by
  `Symbol.Map.fold`, which decides binding times of existentials. No
  change of a term was seen. Commit 56 settles it under a shift.
- CSE: two uses of one name under different coercions still tie.
- The reaper makes variables inside a fold over a table keyed by
  names (`reaper/unboxing_analysis.ml`, 742 to 769). `column.ml` is
  the one unit of the compiler whose object differs under commit 56.
- The reaper's `Variable.create_in_compilation_unit` with another
  unit can give back an imported variable of the same stamp. Found by
  reading; no program.
- The .cmx still holds the stamps of exported names, so its bytes
  move under a shift (`compiler-fixes/plans/PLAN-row28.md`).

## 9. How the places were found, and the records

- By reading: the lead's list of 28 rows, then row 29 from a run. It
  is in `simplify-port/lead/`, the file
  `COMPILER-PLACES-THAT-GO-BY-THE-ORDER-OF-NAMES.for-the-human.md`.
- By runs: the tester compiles a unit after K unrelated definitions,
  and under other seeds and file names, and compares the terms up to
  renaming.
- Every commit with its checks and reviews:
  `compiler-fixes/INDEX.for-the-human.md`.
- Candidates of section 7:
  `compiler-fixes/CANDIDATE-FORMS-KIND-COMPARE-ON-TIP-1.md` and
  `compiler-fixes/CANDIDATE-ALIAS-ORDER-ON-TIP-1.md`.
