# Bug fixes of the compiler on branch flambda2-compiler-fixes

NOT ADVISED AS IT IS (8 Dec, about 08:10 UTC): a program that the stable
tip compiles right (tmp/X5/rearr/mine/src1/found/z1/z22-clean.ml, the
tester's; right output "g 2 true false C0 = 30") is compiled to "Invalid
code" on 1d85064f9d and on 9b1698b80b with -O3 and the n-way join (also
with match-in-match), the unboxing at its default; a second program of the
same shape does the same (found/z2/z2-22.ml). The cause is THE PAIR OF
#8191 AND CANDIDATE (i); NEITHER ALONE (the compiler writer's runs: clean
upstream + #8191 is right on it, the tip + #8191 is right, candidate (i)
alone is right, the tip + #8191 + candidate (i) is wrong with or without
#8245). The writer's guard (branch flambda2-compiler-fixes-all-guarded-on-
tip, cd4ff0e6dd) mends it: both programs right there (09:10Z).
LATER (the writer, 09:57Z): "neither alone" is true of THAT program only.
#8191 ALONE compiles other programs wrong with no message, on our tip and
ON THE CLEAN UPSTREAM BASE (the tester's q1u.ml prints 5 where 4 is
right; the unpatched compiler built the same way is right; #8245 does not
mend it; the guard mends it): root/UPSTREAM-8191-ALONE-1.md has the
recipe for upstream.


WARNING (8 Dec, about 07:40 UTC): one known program is wrong on 1d85064f9d
and on 9b1698b80b in three settings that are not the default; candidate (i)
alone (7809934fbc) is right there. The file: tmp/X5/rearr/mine/src1/found/
z1/s0003.ml (the tester's). With -O3 -flambda2-join-algorithm n-way
-no-flambda2-unbox-along-intra-function-control-flow (also with
-flambda2-match-in-match, and with n-way and result types for all
functions, each with that -no-...-unbox flag) the program stops with
"[flambda2] Invalid code"; with candidate (i) alone its output is the
bytecode's. So one of upstream's #8191 and #8245, added to candidate (i),
makes it wrong there; which one, and why, is being found.


BRANCHES OF 8 DECEMBER (morning). The stable tip is d61b54f41d
(flambda2-compiler-fixes itself). Each candidate is a fast-forward of it;
nothing lands without your word:
- CANDIDATE flambda2-compiler-fixes-upstream-mends-on-tip 1d85064f9d:
  upstream #8191 and #8245 ported + the n-way meet fix and its tests;
  26 of 29 programs right; page CANDIDATE-UPSTREAM-MENDS-ON-TIP-1.md.
- CANDIDATE flambda2-compiler-fixes-carried-one-case-on-tip 7809934fbc:
  the n-way meet fix and its tests alone; 24 of 29; page
  CANDIDATE-ONE-CASE-ON-TIP-1.md.
- CANDIDATE flambda2-compiler-fixes-forms-on-tip 1358ef5d1d: two forms, no
  object changes; page FORMS-ON-TIP-1.md.
- CANDIDATE flambda2-compiler-fixes-upstream-mends-and-binary-on-tip
  9b1698b80b: EVERYTHING KNOWN TONIGHT ON ONE HEAD (upstream-mends + the
  binary join fix and its tests); 29 of 29 programs right; page
  CANDIDATE-UPSTREAM-MENDS-ON-TIP-1.md.
- CANDIDATE flambda2-compiler-fixes-all-guarded-on-tip cd4ff0e6dd (the
  writer's guard on 9b1698b80b, + 2 tests): my gate in ag-wt: build from
  nothing ok; whole testsuite 2812 passed, 1 failed: lib-dynlink-native/
  main.ml, a test of two threads timed by Thread.delay, at a load of
  about 25; alone it passed 3 of 3. SECOND whole run (09:26Z to
  09:36Z, load under 16): 2813 passed, 222 skipped, 0 failed (only the
  16 new tests differ from the tip; ag/check2.txt);
  the tester's lists on that install: 271 programs in eight lists, 271
  right in all nine settings (tmp/X5/rearr/mine/src1/RERUN/summaries/
  SUMMARY-ag-ALL.txt); the tester's corpus (1021 .fl units, one call of
  Simplify each, five flag sets) linked against ag-wt: same bytes as the
  stable tip (1020 + 1 up to names at -O3 alone and binary) and as the
  writer's build of the same commit; flambda dirs 275; 33 of 33
  programs right; s0003 6 of 6; IP YES; check compiler-fixes/ag/check.txt;
  page CANDIDATE-ALL-GUARDED-ON-TIP-1.md (the writer's).
- CANDIDATE flambda2-compiler-fixes-carried-and-binary-on-tip d8ebcad634:
  the n-way meet fix and the binary join fix with their tests, NO
  upstream commit; whole testsuite 2809 passed, 0 failed; 31 of 33
  programs right (only ox8104 wrong, with n-way and match-in-match: it
  needs #8191); z22-clean, z2-22 and s0003 right; page
  CANDIDATE-CARRIED-AND-BINARY-ON-TIP-1.md.
- CANDIDATE flambda2-compiler-fixes-binary-meet-on-tip 98abbfab05 (the
  writer's): the binary join fix and its tests alone; page
  CANDIDATE-BINARY-MEET-ON-TIP-1.md.
- CANDIDATE flambda2-compiler-fixes-forms-kind-compare-on-tip 2bbaaa2d32
  (the writer's; work tree kind-tree): three commits on the forms branch
  1358ef5d1d, the two places of T6-11; page
  CANDIDATE-FORMS-KIND-COMPARE-ON-TIP-1.md.
  bec9159a51 (THE FIRST PLACE; kinds/flambda_kind.ml): the compare and
  the hash of a variant subkind read the elements of its set and of its
  map, not the shapes of the two balanced trees. Before it one variant
  with its constructors added in two orders gave two unequal kinds.
  2bbaaa2d32: its test (tests/api_tests/variant_subkind_compare.ml).
  The writer's checks on these two (root/kc/subkind-branch.txt): build
  from nothing ok; dune tests ok; flambda and flambda2 259 passed, 0
  failed; 0 of the compiler's own 1154 objects differ from those of the
  tip's compiler. The keeper's gate OF 2bbaaa2d32 in kc2-wt (kc2/
  check.txt): build from nothing ok; whole testsuite 2797 passed, 222
  skipped, 0 failed, no test differs from the stable tip; flambda dirs
  259; dune tests ok (the new api test's output is its expected file);
  the compiler's own 1154 units by this build's boot compiler: 0 objects
  differ from 52ae839d52's or from the tip's (agrees with the writer's
  count); the programs give the same lines as the forms branch. Origins
  of the two: YES (ip-audit/compiler-fixes-forms-kind-compare-on-tip-
  2bbaaa2d32-word-opus-01/WORD.txt, sha256
  650f5047ef11d84877003559c3d2d9b82fc5a8cd1d2e0e8934e9b5ad7b4946e9).
  52ae839d52 (the second place; terms/flambda_primitive.ml, 3 lines):
  compare_ternary_primitive compares the kind of Write_offset with
  Flambda_kind.With_subkind.compare. Nothing differs for a user today:
  the compiler's own 1154 objects are the same bytes as the tip's
  compiler makes; build from nothing ok; flambda and flambda2 259 passed,
  0 failed; dune tests ok (root/z1/kind-branch.txt).
  The keeper's gate OF 52ae839d52 (not of 2bbaaa2d32) in kc-wt (kc/
  check.txt): build from nothing ok; whole
  testsuite 2797 passed, 222 skipped, 0 failed, no test differs from the
  stable tip; flambda dirs 259; dune tests ok; the programs give the same
  lines as the forms branch 1358ef5d1d (the tip's known wrong ones, as
  this branch has no n-way or binary fix). Origins: YES
  (ip-audit/compiler-fixes-forms-kind-compare-on-tip-52ae839d52-word-
  opus-01/WORD.txt, sha256 6718355e3c3c7d6b294bb706c34627e70a98ccbe945afd9fb7ad65a7990ab217;
  the same word covers the two picks of the forms branch below it).
- CANDIDATE flambda2-compiler-fixes-alias-order-on-tip f8aab720a4 (the
  writer's; work tree alias-tree): two commits on the stable tip
  d61b54f41d; page CANDIDATE-ALIAS-ORDER-ON-TIP-1.md. 28254c2eda
  (types/env/aliases.ml, one function): two variables of one other
  unit, which have one binding time, are ordered by their stamps. So
  the canonical element of an alias of the two does not depend on the
  order in which they are given, and the heavy invariant checks pass
  on B4's recipe, a match on a variant of another unit (before:
  "Canonical element ... is not earlier than all of its aliases").
  f8aab720a4: two tests. The writer's checks (root/al/
  alias-branch.txt): build from nothing ok; dune tests ok; flambda and
  flambda2 260 passed, 0 failed; 0 of the compiler's own 1154 objects
  differ from those of the tip's compiler; B3's 40 programs print what
  the bytecode prints, also with the heavy checks. The keeper's gate
  in al-wt (al/check.txt): build from nothing ok; whole testsuite 2798
  passed, 222 skipped, 0 failed, only the new imported_alias.ml differs
  from the tip (absent -> passed); flambda dirs 260; dune tests ok; 0 of
  the compiler's own 1154 objects differ from the tip's (by its boot
  compiler); B4's recipe: b.ml with -dflambda-heavy-invariants status 0
  (the tip: status 2, "Canonical element A.a/18UV is not earlier than
  all of its aliases"), without it status 0 and the main prints 1 at -O3
  and at -O3 n-way, on both; the programs give the tip's lines.
  Origins: YES (ip-audit/compiler-fixes-alias-order-on-tip-
  f8aab720a4-word-opus-01/WORD.txt, sha256
  3b5636d0db28033b47b590f08f21fa61c5962bc0b709ab6c410aad1bb9a69ea7).
- RECORD ONLY: flambda2-compiler-fixes-neat f917669b2c (the same tree as
  d61b54f41d in 49 commits by topic; NEAT-SERIES-1.md).
- RECORD ONLY (the writers' source branches; their commits are picked
  into d61b54f41d or into the candidates above): -carried-one-case,
  -counters, -forms, -noinline, -null, -nway, -physeq, -printers, -root,
  -terms, -types, -types-merged-trial(-2), -valid.
- NOT PICKED HERE (the writer's other n-way candidates, on their own
  bases): -carried (5442d451fd), -carried-forget (c21a05770e).

Not pushed. In the team's bare repository (in your checkout it shows as
ai/flambda2-compiler-fixes). Base 4280b7f2a0 (the compiler as the proofs
follow it); batch 1 is 15 commits ending at
70f3c67975add92239460867c70ffb8233f14889; later commits are listed after
them ("After batch 1"). One
commit per fix with its regression test where one can be written. Kept by the
compiler-fixes worker; its standing notes are NOTES.md beside this file.

"main" is 07a23cd839, OxCaml's main as the team has it (16 November 2026,
11:44 UTC); pull requests merged on GitHub after that are not in it.

STATE: batch 1 DONE (reported 2 Dec after 21:50:18 UTC, the time of the
testsuite's END row in the machine's JOBS.log). All 15 commits
checked as the table says; the whole testsuite at base and tip: no test
changed except the 15 new ones (last section). No commit is rewritten
from now on; any fix is a new commit.
STATE (8 Dec): commits 23 to 76 on top, tip d61b54f41d (76 commits) = the STABLE TIP of the night (whole testsuite: see the last section);
see "From 7 December". Commits 35 to 40 do not build (41 mends them).

Short words used below. "Numbers of names": a variable, continuation and so
on gets a number derived from a hash of its compilation unit and its name
stamp; maps and sets of names go in the order of those numbers, which moves
when one more name is made earlier or the file is renamed. "Reviewed": read
against the compiler's code by gpt-6-astra, told only the commit and the
repository (reports in reviews/); each finding was answered as said.

## What every commit was checked for

- It builds (make install) at that commit: all 15.
- Every regression test of the branch was run at every commit (results/,
  one table per commit): each test fails before its commit (at the parent,
  or at the base where the parent was built before the test had its
  reference) and passes from its commit to the tip. At the tip all 15 pass.
- The standard library (79 units, the tree's own flags) was compiled at every
  commit: Simplify's term (-dflambda, and the fexpr text with names put in
  order of first use by the tester's canon_fexpr.py) and the object files,
  compared with the parent's. Where nothing changes the outputs are byte for
  byte the same.
- Every commit cherry-picks cleanly onto main, alone and in sequence
  (cherry-check-final.txt); every changed line is still on main (read).
- The scan for sensitive text, version 5 (below).
- NOT checked: other machines than amd64 Linux; the dune tests under
  oxcaml/tests and middle_end/flambda2/tests; generated programs.

## The commits

1. 033d74dabb Simplify: bind both parts of eight matched tuples before the
   match. Eight `match e1, e2 with` in simplify/ where both parts compute
   something now bind them by `let`, first part first, the order used today.
   Nothing changes (stdlib: same bytes); no test possible. Writer: the
   typed-tree tool's writer (claude-fable-5-2), its patch unchanged. Review:
   no defect; two points on the message, fixed.

2. 48b7cdd62d Flambda 2: make the seed of the hash of names a constant.
   identifiers/int_ids.ml 17 and field.ml 31: `Random.bits ()` becomes the
   two values it gave (691769754, 1061553262). Stdlib: same bytes, which
   shows the values are right. One side effect: -afl-instrument draws its
   locations from Random, and now gets other ones (said in the message).
   Writer: this worker (claude-opus-5-5). Review: that side effect, and that
   only variables (and some fields) use this seed: message corrected.
   As the lead's list says (fourth text, row 15): making the seed a constant
   does NOT make the order of names stable, because the number of a variable
   is still a hash of its unit and stamp.

3. c1f17517d6 To_cmm: compute the extra arguments of a raising call before
   the call. to_cmm_expr.ml translate_apply. `r := q.m; f q` in a `try`,
   `f` changing q.m and raising: the handler saw the new value (wrong value;
   default, -O2, -O3). Test exception-extra-args/extra_arg_read_before_call.ml
   (105/107 before, 5/7 after). GitHub #8109 open. In the area of your meta
   issue #8339. Writer: a November writer (Claude). Review: no defect.
   Stdlib: same bytes.

4. 09b30aa5b2 To_cmm: flush delayed bindings before End_try_region as for
   End_region. to_cmm_expr.ml let_expr0. A read of a stack block inside a
   try done after the try's region ended (wrong value or crash). Test
   typing-local/try_region_read.ml (1020 before, 10 after). #8114 open.
   Area of #8339. Review: no defect. Stdlib: Simplify same; 8 objects
   differ; code +15 bytes of 716672.

5. 09657621cc To_cmm: substitute nothing delayed into a handler that is not
   inlined. to_cmm_expr.ml let_cont_not_inlined; to_cmm_env.ml/.mli. A field
   of a stack block read after its region ended, through a local function
   shared by two arms under `exclave_` (wrong value or crash). Test
   typing-local/exclave_shared_continuation_read.ml. #8080 open. Area of
   #8339. 70 lines of the compiler. A one-line alternative (flush everything
   there) exists and was not taken: it does more. Review: no defect found;
   line, an .mli comment and a comment corrected. Stdlib: Simplify same; 37
   objects differ; code +1311 bytes (0.18%). A plain doc comment changed
   (to_cmm_env.mli, flush_delayed_lets): it said "Wrap the given Cmm
   expression with all the delayed let bindings accumulated in the
   environment."; it now adds "The bindings of the variables in
   [used_by_handler] are flushed whatever the mode."

6. 8c4c5b9fd9 Simplify: rebuild a recursive group in the order of the
   original term. 7. 6cb051b06e Simplify: take the handlers of a recursive
   group in the term's order. The lead's rows 3 and 10. NO INPUT BUILDS A
   RECURSIVE LET_CONT WITH MORE THAN ONE HANDLER TODAY: closure conversion
   makes single handlers (from_lambda/closure_conversion.ml 1871,
   `Continuation.Map.singleton name`); the reader of .fl files makes single
   ones (parser/fexpr_to_flambda.ml 458) and refuses a second (463, `failwith
   "TODO andwhere"`); Simplify's groups are components of its input's. So no
   output changes and no test is possible; reviewed by reading. Kept so that
   these functions go by the term for every input, as the proofs need.
   Stdlib: same bytes. Review: no defect; costs (small) stated.
   ANOTHER PERSON'S NOTE REMOVED by 7 (6cb051b06e), in
   simplify_recursive_handlers (simplify_let_cont_expr.ml, base lines
   1533-1536), whole: "CR-someday ncourant: this makes the order in which
   continuations are processed dependant on things like the name of the
   compilation unit (because it affects the order on [Continuation.t], and
   thus the element returned by [min_elt_opt])." Resolved by the commit:
   the next handler is now the first reachable one in the let cont's own
   order, not the least by Continuation.compare. You may want it kept, or
   its author told. The plain comment before it (no name) gained one
   sentence: "First" is in the order in which the let cont binds the
   handlers.

8. e900508c5d Simplify: give the parameters of a lifted continuation in
   their order. Row 4. lifted_cont_params.ml. With -O3
   -flambda2-match-in-match the parameters that continuation lifting adds
   came in the order of numbers of names. Tests
   flambda2/name_order_lifted_cont_params_{1,2}.ml: one function, with and
   without one unrelated definition before it: at the base (z, b, a) and
   (z, a, b), now (z, a, b) in both. Stdlib: same bytes (no lifting at the
   tree's flags). Review: no defect; cost O(n log n) for n new parameters.
   A plain comment changed (lifted_cont_params.ml, the NOTE before args):
   its last paragraph said "The current implementations return the
   parameters/arguments in the reverse order of the bindings in the Map,
   but that's fine since it is the case for both functions."; it now says
   "Both return them in the order in which the parameters were added."

9. 7ff66727c7 Simplify: rename the code ids of a set of closures in its
   order. Row 7. For stable symbol names only (your ruling: code ids and
   slots are fixed names). Function slots are made in the order of the set,
   so today nothing changes (stdlib: same bytes); no test. Review: no defect.

10. 86c6cad49d Mutable unboxing: order the parameters for blocks by the term.
   Row 8. flow/mutable_unboxing.ml. Two local references updated in a loop:
   the parameters for their fields came in the order of numbers of names.
   Tests flambda2/name_order_mutable_unboxing_{1,2}.ml: at the base (b, a)
   and (a, b), now (b, a) in both (the reverse of the order in which the
   blocks are met, because EPA.add prepends: an order given by the term).
   Stdlib: camlinternalFormat only: one continuation's parameters and their
   arguments are reordered, nothing else. That comparison was at the
   tree's own flags only. AT -O3 (found by the tester, record
   tmp/X5/records/t68-...; checked by me): this commit changes TWO units,
   camlinternalFormat and camlinternalOO. In camlinternalOO the two
   references by_name and by_label (stdlib/camlinternalOO.ml 224-225)
   become parameters of one continuation, before in the order (by_name,
   by_label), now (by_label, by_name), the reverse of the source's, as
   for the tests. How it was found: the standard library at -O3 compiled
   by the base, by the tip, and by the tip with this commit reverted
   (dumps/O3-*); up to renaming (the tester's canon_fexpr.py), the tip
   differs from the base in those two units and the reverted tip in none. Review: no defect; message and test
   comments corrected (the reverse order; immutable blocks too).

11. 1b56567844 Simplify: a specialised copy of a handler is not at unit
   toplevel. simplify_let_cont_expr.ml compute_specialized_continuation.
   -O2/-O3 with -flambda2-match-in-match, toplevel code: a block lifted to a
   symbol was bound in one copy of a handler and used through another: wrong
   value, segmentation fault, or the compiler stops; it showed or not by the
   file's name. Tests flambda/match_in_match_lifted_constant{,_fault,_stop}.ml
   and flambda/autosave.ml: at the parent wrong output, signal 11, compiler
   exit 2, wrong output; here all pass. GitHub #7763 open (PR #7560, named
   as its fix, closed unmerged; merged #8140 turns it into a fatal error).
   Writer: a November writer. Review: no defect; a line and a cost (a block
   using a copy's variables is no longer lifted) added to the message.

12. 3ef5bb42b0 Simplify: define closure symbols before the constants lifted
   from them. simplify_set_of_closures.ml. With -dflambda-heavy-invariants
   the compiler stopped ("has unbound local names") on a recursive function
   with a closure inside. No wrong code known. Test (new, by this worker)
   flambda2/heavy_invariants_lifted_constant_closure_symbol.ml. #8089 open.
   Review: no defect; the function's name in the message corrected.

13. 554d4e9deb Runtime: test the length of an array of unboxed products
   before scaling. runtime/array.c. `%makearray_dynamic` at an unboxed
   product with a huge length: an array of length 0 or 1 or a segfault,
   where bytecode raises. Test typing-layouts-arrays/
   makearray_dynamic_length_overflow.ml (crashes before). #8100 open.
   Review: no defect; the test needed a guard (stack-allocation): added.

14. 089457e961 Simplif: end the region of a default wrapper at its call of
   the body. lambda/simplif.ml split_default_wrapper. A function calling
   itself through optional arguments whose defaults allocate locally was not
   a tail call (Stack_overflow). Test typing-local/
   tailcall_optional_default.ml. #8105 open. Review: no defect; comments of
   the code and test corrected.

15. 70f3c67975 Typecore: an instance of a local let poly_ function stays in
   its region. typing/typecore.ml. With -extension layout_poly_alpha an
   instance could leave its region (dangling closure). Now refused, or the
   function inferred global. Test layout_poly/instance_region.ml (expect
   test). #8093 open. Review: no defect; the inference effect added.

## After batch 1 (new commits on top; batch 1 is not rewritten)

16. 2a2941cd69 To_cmm: keep the End_try_region note out of a comment above
   it. A fix of commit 4: its paragraph had been put inside an existing
   CR comment of a developer; that comment is now byte for byte as at the
   base, the paragraph a comment of its own. Comments only (the file is the
   same as before with comments removed). Builds; the 15 regression tests
   pass. A search of all 15 commits found no other of our lines inside a
   CR or named comment. Commit 7 (6cb051b06e) removed a developer's
   someday-note that asked for what the commit does (the order of the
   handlers); not restored.

17. df3353a8ff CSE: keep one right-hand side by a stable order when two
   equations meet. Row 14 (found by the tester's run). cse_with_eligible_lhs:
   where two CSE equations of one use become the same primitive, the
   right-hand side kept was the last met in a fold in the order of numbers
   of names; now the first by TE.stable_compare_simples. It decides whether
   a cse_param is made, so how many variables, so later stamps and the
   names of lifted symbols. Shown on the tester's cse_count.ml (after one
   to 16 unrelated definitions, K = 0 to 16): the stamp of a later name
   minus 16K was 157 or 158 at the tip, is 157 for every K now. NO TEST:
   the term is the same up to renaming on the inputs tried (the standard
   library, cse_count.ml), so the suite's dumps cannot show it; that is
   observed, not a property of the change (the reviewer's point). Standard
   library (the tree's flags): the term after Simplify the same up to
   renaming in all 78 units, decided by the tester's canon_fexpr.py (names
   renamed by first appearance) on the -dfexpr-annot-after=simplify and
   -dfexpr-to dumps; 4 objects differ: camlinternalFormat, camlinternalQuote,
   format, scanf, only in the names of lifted symbols that hold stamps
   (instructions and sizes the same). Review (gpt-6-astra, told only the
   commit and the repository): no wrong-value defect; two points answered in
   reviews/ANSWERS-df3353a8ff.txt: two occurrences of one name under
   different coercions still tie (the one met first stays; no case known;
   not mended, a coercion order would itself go by names); and the no-test
   sentence of the message is too general (the message stays; this entry
   says what was observed). Scan v5 on base..df3353a8ff
   (scan-v5-df3353a8ff/): status 0, standard error empty, no hit in the
   1479 added lines or the messages; the file-at-tip counts as for batch 1.
   Builds (make install of df3353a8ff, one process, 22:43-23:04 UTC);
   the 15 regression tests of the branch pass at it; its standard library
   dumps are byte for byte those of the draft's build used above. At -O3
   (checked with commit 18, which changes nothing at either level): the
   term the same up to renaming as at 70f3c67975 in all 78 units; 4
   objects differ.

18. 59fd5a16ac Simplify: take the uses of a recursive group's handlers in
   its order. Row 11. simplify_handlers, the recursive case: the uses of
   the handlers found in the body were concatenated in Continuation.Set
   order; now in the let cont's own order. One line. No input builds a
   recursive let cont of more than one handler today (as for 6 and 7), so
   no output changes; no test through OCaml or .fl sources (the reviewer:
   an API-level test building such a group would be possible; none
   written). Checks: builds (-j4, 23:07-23:14 UTC); the 15 regression
   tests pass; standard library at the tree's flags byte for byte as at 17
   (objects, -dflambda and both fexpr dumps); at -O3 the same up to
   renaming as at 70f3c67975 (with 17's stamps); review (gpt-6-astra): no
   defect, the one point answered in reviews/ANSWERS-59fd5a16ac.txt; scan
   v5 on base..59fd5a16ac (scan-v5-59fd5a16ac/): status 0, empty standard
   error, no hit in added lines or messages.

19. c4c39cb23c Simplify: bind the projections of a lifted constant in their
   order. Row 6. create_let_symbols: the lets of the variables the lifted
   constant needs that are known projections of symbols (the message says
   "of the symbols just bound": too narrow, the reviewer's point) were made
   in Variable order; now in Symbol_projection.compare order (the symbol,
   then the field and shape or the slots, then the kind), built innermost
   first. The order no longer depends on the numbers of these variables;
   it still goes by symbols and slots (fixed names, your ruling), and
   equal projections keep Variable order. That no let depends on another
   was shown by reading (gpt-6-astra, reviews/READ-row6-independence.txt):
   apply_projection follows such a variable to its own projection. 13
   lines. Checks: builds (-j4, 23:16-23:24 UTC); 15 regression tests pass;
   standard library byte for byte as at 18 at the tree's flags and at -O3
   (no unit reaches a difference); review: no defect, points answered in
   reviews/ANSWERS-c4c39cb23c.txt.

20. 932997050a Testsuite: the order of the lets of a lifted closure's
   projections. The tests of 19 (the flip shows in a dump): flambda2/
   name_order_lifted_projections_{1,2}.ml, with and without three
   unrelated definitions. Base compiler: _1 fails ((a, b)), _2 passes;
   compiler of 19: both pass ((b, a)) (results/
   c4c39cb23c.projection-tests.txt). Review: no defect; answered in
   reviews/ANSWERS-932997050a.txt.

21. 3987dc33da CSE: create the join's cse_param variables in the order of
   their sort. The CSE place of row 13; row 2's own sort is unchanged and
   still ties on the stamp. LARGER THAN THE OTHERS:
   +59 -50 lines, of which 31 old lines (28 after the formatter) are moved
   unchanged into the new make_extra_binding (the same tokens, by a script
   ignoring spaces and line breaks, and read line by line by the reviewer);
   its returned expression is new; 31 other lines added, 19 removed. The
   variables are created after the sort, in its order, so their stamps no
   longer follow EP.Map. Checks: builds (-j4, 23:27-23:35 UTC); the 17
   regression tests pass; standard library at the tree's flags and at -O3:
   objects and both fexpr dumps byte for byte as at 19; -dflambda differs
   in 3 units (array, bytes, float) only in the stamps of cse_param
   variables. Review (gpt-6-astra, asked to compare the moved body line by
   line and to look for a changed evaluation order or change of the names
   allowed or defined in the typing environment): no defect; the work
   around each creation now follows the sort; after the round every
   accumulator and the typing environment are the same up to the renaming
   of the new variables; answered in reviews/ANSWERS-3987dc33da.txt.

22. 57a8694ce2 Flambda 2: rewrap two comments as the formatter does. The
   new comments of 17 and 19 wrapped as ocamlformat 0.29.0 (the tree's
   .ocamlformat) wraps them; 8 lines out, 8 in, the same words; each file
   the same code with comments removed. After it all 22 .ml/.mli compiler
   files the branch changes are formatter-clean at the tip (each checked
   against ocamlformat's output). Scan v5 on base..57a8694ce2: status 0,
   empty standard error, no hit in added lines or messages. Builds (-j1,
   23:40-23:41 UTC); the 17 regression tests pass.

TIP OF 3 DECEMBER: 57a8694ce2ea0afb81876929a4ea8ad738c28ba8 (22 commits on
the base).

## From 7 December (your words: fixes for the places that go by the order
## of names; a flag to turn off CSE). New commits on top of 57a8694ce2.

23. 9037c9ac10 Flambda 2 types: print the equations of a level in an order
   of names. Row 16 (debug output only). print_env_extension
   (type_grammar.ml) and print_equations and print_symbol_projections
   (typing_env_level.ml) printed in map order (numbers from a hash: of
   unit and stamp for variables, of the linkage name for symbols); now
   variables by compilation unit then stamp, before symbols by linkage
   name (new Type_grammar.compare_names_for_printing). Other maps and sets
   in dumps (defined_vars) still print in their order. Checks: builds;
   17 regression tests pass; standard library at the tree's flags and -O3:
   objects and fexpr dumps byte for byte as before; -dflambda differs in 5
   | 7 units, the same tokens in another order. No test in the suite
   (-dflambda prints stamps, so a reference would break with any
   renumbering). Review: two references of the dune tests of
   middle_end/flambda2/tests still had the old order: shown by running
   them, updated by 25. Answers: reviews/ANSWERS-9037c9ac10.txt.

24. b6902476ce Simplify: give the extra parameters for aliases in order of
   definition. Row 1. The flow accumulator numbers variables in the order
   in which the downward pass records their definitions (parameters with
   extra ones, let-bound variables, aliases); the extra parameters for
   aliases follow that order instead of the stamp; variables not numbered
   (new lets for extra arguments) come after them, by stamp. +64 -21 in
   five files (flow/ and simplify_let_cont_expr.ml; two record types of
   flow_types gain a field). Standard library, both flags: 3 units differ
   (array, bytes, iarray: the order of a continuation's parameters; one
   object, bytes). No test (a renaming cannot be made in the suite).
   Review: no semantic defect; the extra parameters of the handlers of one
   let cont are numbered in Continuation order, which matters only for a
   recursive group of more than one handler (none is built today); the
   order is that of recording, not of binding in the final term. Answers:
   reviews/ANSWERS-b6902476ce.txt.

25. 665d095915 Flambda 2 tests: the equations of a level in the new printed
   order. The references of tests/meet_test.ml and api_tests/
   extension_meet.ml, from running dune's runtest of middle_end/flambda2/
   tests at 24: the same tokens in another order. All other dune tests of
   that directory pass there (the dune tests of other directories: not
   run).

26. ad4da08d34 Flambda 2: a flag to turn off the CSE of Simplify.
   -no-flambda2-cse (-flambda2-cse is the default at every level; OCAMLPARAM
   flambda2-cse=0|1). With it off: Common_subexpression_elimination.add
   records nothing and find finds nothing (this covers Downwards_env
   add_cse/find_cse and all their callers, the unboxing environments and the
   local CSE of switches); Downwards_env.add_cse also records no comparison
   result; Join_points does not call the CSE join, so no cse_param is made.
   Type-based simplification (the types' own equations, the n-way join's
   join_param, Is_int/Get_tag relations of unboxed parameters) is not
   affected. No caller needs an equation to be found (the one caller of
   find_cse_simple passes ~required:false). 9 files, +66 -19. Checks:
   builds; with the flag at its default the standard library's objects and
   dumps are byte for byte those of 24 (tree's flags and -O3); with it off
   the standard library compiles (0 failures, no cse_param in any dump;
   .text +0.76% at the tree's flags, +0.82% at -O3). Applies cleanly to
   flambda2-rocq-semantics at 7b28bc2157 (a dry cherry-pick in a scratch
   tree; the branch not touched). Review: no defect in the disabling;
   Merlin's list of ignored flags lacked the two (27). Answers:
   reviews/ANSWERS-ad4da08d34.txt.

27. 7dc14e9fb6 Merlin: ignore -flambda2-cse and -no-flambda2-cse.

28. ecb2f543bd Testsuite: a repeated product with and without the CSE of
   Simplify. flambda2/cse_flag_{on,off}.ml: x * y twice; one multiplication
   with the default, two with the flag off. Both pass at 28.

29. fe4818b533 Testsuite: exn_extra_args after the order of the alias
   parameters. Found by running testsuite/tests/flambda and flambda2 at 28:
   24 (row 1) changed this one reference (the continuation k3 takes
   path_unboxed0 before the exception; the old order was by stamp). My
   per-commit checks had run only the branch's own tests; from now on the
   flambda and flambda2 directories are run at each commit.

WITH -no-flambda2-cse, testsuite/tests/flambda and flambda2 (246 tests) at
28: 20 fail, every one at check-fexpr-dump (the dump after Simplify differs
from a reference made with CSE: the tests of CSE itself, switches, unboxing
of variants); no compiler error and no wrong result. With the default: 245
pass and 1 failed there before 29 (exn_extra_args).

Checks of 30 to 34 and 41, unless said: builds; the 19 regression tests of the
branch pass; the standard library at the tree's flags and at -O3, objects
and dumps (fexpr, fexpr after Simplify, -dflambda) against the commit
before, byte for byte and up to renaming; testsuite/tests/flambda and
flambda2 (246 tests); dune's runtest of middle_end/flambda2/tests. For
the n-way join (35, 36, 39; checked at 41) also the standard library with
-flambda2-join-algorithm n-way, at the tree's flags and -O3.

30. 1cdbbb24b2 Mutable unboxing: rewrite the continuations in the order of
   the term. The mutable unboxing place of row 13 (the rest of row 13).
   Fold_prims.compute_rewrites made the new parameters and variables
   continuation by continuation in Continuation.Map order (numbers from a
   hash); the flow accumulator now numbers continuations in the order the
   downward pass enters them, and they are rewritten in that order. +83
   -49 in five files of flow/. Checks: standard library: no object or dump
   differs, both flags; 246/246; dune tests pass. Review: no defect (the
   line count of the moved body: 40 and 39 in the message, 41 and 40
   counting the closing line). Answers: reviews/ANSWERS-1cdbbb24b2.txt.

31. 24cfde525a Flambda 2 types: define a level's variables of one binding
   time by stamp. Row 21. Typing_env_level.fold_on_defined_vars took the
   variables of one binding time in Variable.Set order; now by stamp (a
   level only defines variables of the current unit). join_levels_old.ml
   calls it instead of its own copy. Checks: standard library: nothing
   differs, both flags; 246/246; dune tests pass.

32. 28beca9302 Flambda 2 types: add the equations of an extension in an
   order of names. Row 23. TEE.fold, With_extra_variables.fold and
   Meet_env.add_env_extension_from_level went in Name.Map order; each
   equation is a meet with what the environment holds; now variables by
   unit then stamp, before symbols by linkage name. Checks: standard
   library: nothing differs, both flags; 246/246; dune tests pass. The
   message names only the meets; TEE.fold is also used by the n-way join
   (n_way_join_env_extension), where the order can decide which
   existential variables are made (review, 2.4).

33. 70e54f06fb Flambda 2 types: reduce inverse relations in an order of
   names. Row 24. reduce_inverse_relations (meet_and_join.ml and
   meet_and_n_way_join.ml): the names of an Is_int, Is_null or Get_tag
   relation in that order instead of Name.Set's. Checks: standard
   library: nothing differs, both flags; 246/246; dune tests pass.

34. 2dad780805 Flambda 2 types: choose the best alias by an order of
   names. Row 17. Alias_set.find_best: with no constant, the least symbol
   by linkage name, else the least variable by unit then stamp (was: the
   least number). Callers: the binary join of alias types and
   simplify_switch_expr.ml (merging of arms, and also the alias used for
   CSE and for a lookup table: the message names only the first).
   Checks: standard library: nothing differs, both flags; 246/246;
   dune tests pass.

   Review of 31 to 34 (one report): no implementation defect; the order
   can change results (binding times, canonical aliases, sequential
   meets): that is the purpose. The comparator of 32 and 33 is the one
   of the printers of 23 (compare_names_for_printing): right, but its name
   now hides that inference uses it (left as is). aliases.mli still gave
   the old order of find_best: 37. Answers: reviews/ANSWERS-24cfde525a-
   28beca9302-70e54f06fb-2dad780805.txt.

35. c5331a65da Flambda 2 types: give the n-way join's new variables in
   stamp order. Row 9 and the join place of row 13. Join_analysis.fold_
   variables_created_at_join went in Variable_in_target_env.Map order;
   Join_points makes the join's extra parameters in that order; now by
   stamp (by unit then stamp since 39). The n-way join only: the
   message's "-flambda2-join-algorithm=n-way" is the OCAMLPARAM form; on
   the command line it is "-flambda2-join-algorithm n-way"; the checked
   join algorithm runs it too. DOES NOT BUILD (see 41).

36. 61d563180f Flambda 2 types: n-way join picks variables by stamp. Row
   25. meet_row_like (meet_and_n_way_join.ml) defined the variables
   lifted from the cases' extensions in Variable.Map order, now by stamp
   (they are defined at a level: current unit); define_or_eliminate_
   variables_and_add_equations (join_env.ml) chose an existential's
   canonical alias with Set.choose_opt, now the least by stamp (by unit
   then stamp since 39). Left: Bindings_in_target_env.fold_existential_
   variables still goes in map order (it decides the order in which
   definitions are added there). Checks: see 41.

37. 17153631e1 Flambda 2 types: the comment of find_best gives its new
   order. Comment only (review of 34).

38. 1a261e3a71 Flambda 2: print the code ids of an indirect call in an
   order of names. ROW 29 (found by the tester; not in the lead's list):
   Call_kind.Function_call.print printed Indirect_known_arity's code ids
   in Code_id.Set order; now by unit, then name, then linkage name,
   shorter first (replaced by 42). Debug output only.

39. d4f14fea38 Flambda 2 types: the n-way join orders variables by unit,
   then stamp. The review of 35 and 36: variables of other units can be
   keys of the join's analysis and aliases of existentials, and two can
   share a stamp; both places of join_env.ml now compare the unit first.

40. be301c1069 Flambda 2: say when the order of printed code ids keeps
   their stamps. Comment only (review of 38: with structured mangling the
   scope path in the linkage name can decide first).

41. ba25e16a82 Flambda 2 types: build again after the n-way join's
   orders. 35 did not compile (a coercion to Variable.t without its
   source type in the functions given to List.sort and List.fold_left),
   so neither did 36 to 40: my mistake, I committed 35 to 40 before
   building them. The parameters now carry their type. From now on each
   commit is built before it is made. Checks of 35 to 41 together, at 41
   against 34: builds; 19 tests pass; 246/246; dune tests pass. Standard
   library at the default join: objects and fexpr dumps byte for byte as
   at 34, both flags; -dflambda differs in filename.ml only (the printed
   order of two code ids, 38). With the n-way join: objects and fexpr
   dumps byte for byte as at 34, both flags; -dflambda differs in
   filename.ml (38) and in camlinternalFormat.ml (both flags) and
   camlinternalQuote.ml (-O3): of two join_param variables made, the
   other one is kept; the same term up to renaming (results/ba25e16a82.
   check.txt and .nway.txt).

42. 2988115f47 Flambda 2: order printed code ids with their stamps as
   numbers. Row 29 again: the name of a code id can itself hold a
   number (is_dir_sep_8 and is_dir_sep_17 in filename.ml), and as
   strings "17" comes before "8"; 38's order could still move under a
   shift. Now by unit, then linkage name with each run of digits
   compared as a number. Seen in the check of 41 (filename.ml printed
   _17_ before _8_). Checks against 41: builds; 19 tests; 246/246; dune
   tests; standard library, default and n-way join, both flags: only
   filename.ml's -dflambda differs (the two code ids, now _8_ first).

   Review of 41 and 42 (one report): no blocking finding; a nit on the
   comment of 42 (left). Answers: reviews/ANSWERS-ba25e16a82-
   2988115f47.txt.

   Review of 35 to 38 (one report): the two stamp-only orders of
   join_env.ml (fixed by 39); the comment of 38 (fixed by 40); no other
   defect. Answers: reviews/ANSWERS-c5331a65da-61d563180f-17153631e1-
   1a261e3a71.txt.

Plans written today (no code): row 28 (the .cmx bytes),
plans/PLAN-row28.md; row 15, the root (numbers from a counter),
plans/PLAN-row15-root.md; the printers of sets and maps of names reached
by a dump, plans/PRINTERS-OF-NAMES-1.md (nothing of it fixed but row 29).

43. 9181b0afd2 Flambda 2: write out the signatures of Numeric_types.
   Int32 and Int64. At your word ("you can refactor numeric_types.mli to
   directly have the signature written out"): the two "include module
   type of struct include Int32/Int64 end" became each item as a val (37
   of Int32, 41 of Int64, in the standard library's order, its ordinary
   types; compare, equal and hash come from Container_types.S, included
   next, as before: written twice they are an unused-value error). Lost
   on purpose: the 19 and 23 primitives, @@ portable, [@local_opt] and
   the unboxed/noalloc/builtin attributes. The form was agreed with the
   lead of the tool first: its extracted Numeric_types is accepted under
   this interface (file sha256 ee173620245c...b134). numeric_types.ml
   unchanged. Checks: the whole compiler builds (so no user needed a
   primitive, a portable value or a local operand there); 19 tests;
   246/246; dune tests; standard library: objects and dumps byte for
   byte as at 42, both flags (the compiler's own code changes: calls
   through Numeric_types can be calls of values; its output does not).
   A dry cherry-pick onto flambda2-rocq-semantics at 7b28bc2157 is
   clean, the same hunks (scratch tree, removed; that branch not
   touched; not built there). Review: no defect; the message says "the
   same types" for the same ordinary types, and the calls are value
   calls before optimization. Answers: reviews/ANSWERS-9181b0afd2.txt.
   Not measured: the compiler's speed.
   IP review: YES (ip-audit/compiler-fixes-9181b0afd2-word-opus-01/
   WORD.txt, sha256 370a200af1ad...8f1b).

44. b3aa55f3d9 Flambda 2 types: write the symbols without equations in
   name order. Row 28 (a), at your word. Typing_env.Serializable: the
   list defined_symbols_without_equations (written into the .cmx by
   create and create_from_closure_conversion_approx; built in memory by
   predefined_exceptions) is sorted by stable_compare_symbols (unit,
   then linkage name) instead of the order of the symbols' numbers. Its
   readers test membership or build a set, so no behaviour changes; the
   .cmx bytes and the printed export info (ocamlobjinfo) change order.
   Checks: builds; 19 tests; 246/246; dune tests; standard library
   objects and dumps byte for byte as at 43, both flags. Not checked:
   the .cmx bytes. Review: correct; the message says less than that
   (above). Answers: reviews/ANSWERS-b3aa55f3d9.txt.
   IP review: YES (ip-audit/compiler-fixes-b3aa55f3d9-word-opus-01/
   WORD.txt, sha256 f1219ce41c81...99b5).

## Flags that switch parts of Simplify off (your word of 7 December)

Each is on by default at every level, so no user sees a change; with it
off the part is not run. Checks of each: built before the commit (but
48, help text only, built with the next trial); the branch's tests; the
standard library at the default byte for byte as before, both flags;
testsuite flambda and flambda2; dune runtest of middle_end/flambda2/
tests; a dry cherry-pick onto main 07a23cd839 (with the flag commits
before it, in sequence: clean); and with the flag OFF (also through
OCAMLPARAM): the standard library compiles (both flags) and the
testsuite flambda and flambda2 run.

45. 505b73c8f8 Flambda 2: read -flambda2-unbox-along-intra-function-
   control-flow. The flag existed (declared, default on, in OCAMLPARAM
   and Merlin) and nothing read it. Unbox_continuation_params.
   make_decisions answers make_do_not_unbox_decisions (the fallback
   already used for exception handlers and inlinable continuations)
   when it is off. Tests flambda2/unbox_cont_params_flag_{on,off}.ml.
   Flag off: standard library compiles; 47 of 79 objects and 57 of 78
   dumps after Simplify differ; testsuite 216 pass, 32 fail: 30 at
   check-fexpr-dump (references made with unboxing), flambda/alias_in_
   join.ml (it asserts that one float is allocated), flambda2/examples/
   invalid.ml (its expected output prints a stamp). No compiler error, no
   wrong result. Review (Astra): sound; the flag's help ("pass values
   within a function in their normal representation") is broader than
   what it governs: the flow analysis's unboxing of blocks (flag 2) and
   the reaper's own unboxing do not read it. Answers: reviews/ANSWERS-
   505b73c8f8.txt.

46. 0b61da491c Flambda 2: what -no-flambda2-unbox-along-... does not
   switch off. Comment only (review of 45).

47. 7f922c1f51 Flambda 2: a flag to turn off mutable unboxing.
   -no-flambda2-mutable-unboxing (OCAMLPARAM flambda2-mutable-
   unboxing=0): Flow_analysis.analyze does not run Mutable_unboxing and
   takes the empty result. Tests flambda2/mutable_unboxing_flag_
   {on,off}.ml (a record with mutable fields in a loop). At the default:
   23 tests, 250/250, dune ok, standard library byte for byte. Flag off:
   standard library compiles; 5 objects and 4 dumps differ; testsuite
   246 pass, 4 fail, all at check-fexpr-dump (mutable_unboxing_flag_on,
   name_order_mutable_unboxing_1 and _2, direct_app_parameter_kind_
   check_simplify). Review (Astra): no functional defect; the help spoke
   of mutable blocks and local references (48). Answers: reviews/
   ANSWERS-0b61da491c-7f922c1f51.txt.

48. 44c39e9a9e Flambda 2: the help of -flambda2-mutable-unboxing says
   what it governs: blocks that do not escape, in the flow analysis.
   Help text only; committed before its build (built with the trial of
   the next flag).

49. f67ba4aa2d Flambda 2: a flag to turn off switch merging and
   shortcuts. -no-flambda2-switch-merging-and-shortcuts (OCAMLPARAM
   flambda2-switch-merging-and-shortcuts=0): rebuild_switch does not
   merge the arms of a switch into one jump (switch_merged is None), and
   rebuild_single_non_recursive_handler records no shortcut (behaviour
   Unknown; Invalid stays Invalid). Tests flambda2/switch_merging_flag_
   {on,off}.ml (an affine match and a lookup table). At the default: 25
   tests, 252/252, dune ok, standard library byte for byte. Flag off:
   standard library compiles; 48 objects and 59 dumps differ; testsuite
   221 pass, 31 fail, all at check-fexpr-dump. Review (Astra): two more
   places merged or shortcut with the flag off (50); the merge guard also
   covers invariant, identity and boolean-not arguments; no test covers
   a kept forwarding handler, duplicate handlers or identical arms.
   Answers: reviews/ANSWERS-f67ba4aa2d.txt.

50. ac68639669 Flambda 2: -no-flambda2-switch-merging-and-shortcuts in
   two more places: Expr_builder.create_switch keeps a switch whose arms
   all do the same, and rebuild_arm keeps a jump to a non-inlinable
   continuation of no parameter whose handler is a jump. A continuation
   used once and inlinable is still absorbed (inlining).

   IP review of 45 to 50: YES for each (ip-audit/compiler-fixes-
   b3aa55f3d9-ac68639669-word-opus-01/WORD.txt, sha256 891ab0e9376f...
   e946). For the series: the message of 50 opens with "The review of
   f67ba4aa2d found"; better said as what the commit does.

51. 5560b936c3 Flambda 2: a flag to turn off reification.
   -no-flambda2-reification (OCAMLPARAM flambda2-reification=0): the one
   call of Reification.try_to_reify (simplify_named.ml) is not made; the
   binding is kept and the allocation not lifted by it. Constant folding,
   alias propagation and the lifting of closures stay. Tests flambda2/
   reification_flag_{on,off}.ml (a pair of two known integers). At the
   default: 27 tests, 254/254, dune ok, standard library byte for byte.
   Flag off: standard library compiles; 64 objects and 75 dumps differ;
   testsuite 222 pass, 32 fail, all at check-fexpr-dump. Review (Astra):
   no blocking issue; the help was broader than the flag (52). Answers:
   reviews/ANSWERS-5560b936c3.txt.

52. b8c6a1853d Flambda 2: the help of -flambda2-reification says what it
   governs. Help text only (built before the commit).

53. 0242bcdd88 Flambda 2: a flag to turn off loopify. -no-flambda2-
   loopify (OCAMLPARAM flambda2-loopify=0): simplify_function_body takes
   Loopify_state.do_not_loopify for every function (also one marked
   [@loop]), and the code of a function marked Default_loopify_and_
   tailrec keeps that mark (it was not loopified) instead of
   Already_loopified. Tests flambda2/loopify_flag_{on,off}.ml (a tail-
   recursive sum). At the default: 29 tests, 256/256, dune ok, standard
   library byte for byte (against 51; 52 is help text). Flag off:
   standard library compiles; 41 objects and 38 dumps differ; testsuite
   247 pass, 9 fail, all at check-fexpr-dump. Review (Astra): no
   blocking defect; Loopify_attribute.was_loopified (no caller) answers
   true for a function the flag kept from loopifying. Answers: reviews/
   ANSWERS-0242bcdd88.txt.
   IP review of 51 to 53: YES (ip-audit/compiler-fixes-ac68639669-
   0242bcdd88-word-opus-01/WORD.txt, sha256 bd5468df1f46...c09e).

## Join sharing structural (your word of 7 December: "Just use
## -flambda2-join-sharing structural for now, you can make that the
## default on your branch")

54. 7dcdef333d Add -flambda2-join-sharing, to make joins independent of
   sharing of types. A CHERRY-PICK, unchanged, of b2992dc388 (the team's
   commit of 11 November on flambda2-rocq-semantics, which that branch
   already has): a later merge of the two branches meets the same change
   twice (git merged it with no conflict in the trial). Its default is
   physical (no change). Checks: built before the commit; 29 tests;
   256/256; dune ok (its api test join_sharing passes); standard library
   byte for byte as at 53, both flags; n-way dumps made (for 55).

55. 437819a0bf Flambda 2: structural join sharing by default. The
   default of -flambda2-join-sharing becomes structural (no level sets
   it); help text and the documentation of Flambda_features.join_sharing
   say so; -flambda2-join-sharing physical gives the old behaviour.
   Checks: built before the commit; 29 tests; 256/256; dune ok (the api
   test sets every value itself). Standard library at the default join
   (binary): objects and all dumps byte for byte as at 54, at the tree's
   flags and -O3. With -flambda2-join-algorithm n-way: 8 objects and 11
   dumps differ at the tree's flags, 11 objects and 14 dumps at -O3; up
   to renaming only camlinternalFormat differs: in compute_int_conv and
   compute_float_conv a continuation gets one more parameter from the
   join (a join_param, given 0i, 1i or a variable by its uses); the
   others differ in stamps only. Compile time of the standard library
   (79 units, one process, 3 runs each; the writer's stdlib-time.py):
   CPU of the .cmx compiles 14.40-14.75 s before, 14.19-14.66 s after,
   peak 162 MB both: no change seen (under about 2 per cent cannot be
   seen); records compiler-fixes/measure-out/. Review (Astra) of 54 and
   55: no defect; the equality has no memoisation (two separately
   allocated equal DAGs can cost exponential work; no stress case run);
   the api test does not isolate the n-way product shortcut. Answers:
   reviews/ANSWERS-7dcdef333d-437819a0bf.txt.
   IP review of 54 and 55: YES (ip-audit/compiler-fixes-0242bcdd88-
   437819a0bf-word-opus-01/WORD.txt, sha256 335ed71f201e...).
   KNOWN RISK of the structural default (the orchestrator's word: kept
   here, no work tonight): Type_grammar.equal has no memoisation.

## Numbers of names by a counter (the root change; the orchestrator's
## word of 7 December; it is the option "not taken" further down)

56. e63f9ec860 Flambda 2: Table_by_int_id.add numbers elements by a
   counter. The writer's three commits (daef79fe91, eb382aaeb8,
   50e437ce19), squashed into one. A name now gets its number from a
   counter, in the order of creation, with a second table from the data
   to the number (a name met twice keeps one number); one counter for
   all the tables of a kind, so a number dropped by Int_ids.reset never
   stands for another name. Maps and sets of names then go in the order
   of creation: no hash, no file name moves them. The .cmx format does
   not change. Four expected outputs change in the order of names
   inside printed sets and maps only (up to the printer's layout:
   question.reference goes from 74 to 75 lines, the message says "the
   same lines", which is true only up to layout). Checks: built before
   the commit; 29 tests; 256/256; dune ok; standard library 0 of 79
   objects, 0 of 78 fexpr, 0 of 79 -dflambda differ from 55, at the
   tree's flags and -O3; reaper/unbox_noreturn and tool-ocamlobjinfo/
   question pass. The writer measured compile time and memory (root/
   ROOT-CHANGE-RESULT-1.md): no change seen. Review (Astra): MEDIUM,
   after Int_ids.reset a Null imported again gets another number than
   Const.const_null, so Reg_width_const.is_null says false for it (not
   reached today: no compile follows a reset in one process); see KNOWN
   below, fix asked of the writer. LOW: the two tables are not safe
   under exceptions or domains (as all these tables); a second table
   costs memory. Answers: reviews/ANSWERS-e63f9ec860.txt.
   IP review: YES (ip-audit/compiler-fixes-e63f9ec860-word-opus-01/
   WORD.txt, sha256 f9a99a93ee2a...).

## The n-way join's orders (writer's F; on top of the root change)

57. 3e342abcbe Flambda 2 types: n-way join defines its variables by
   unit, then stamp. 58. 67449562d1 Flambda 2 types: n-way join makes
   its variables in an order of names. Cherry-picks, unchanged, of the
   writer's 1b1d5b81ae and 15653c3442 (types/env/join_env.ml only).
   Only with the n-way join (-flambda2-join-algorithm n-way, or
   match-in-match): the variables the join defines and makes go by
   compilation unit, then stamp. They were written before 56; with 56
   most of these orders are already the order of creation, so part of
   the change is now redundant (the review's LOW; the messages still say
   "a hash"); the sorts still fix the order for variables of other
   units. Checks: each built before it was made; at 58: 29 tests;
   256/256; dune ok; standard library 0 differ from 56 at the tree's
   flags and -O3; with n-way, against 55: 2 objects differ in the
   stamps of symbol names only, fexpr 0 differ up to renaming. Review
   (Astra): no defect; LOW as said. Answers: reviews/ANSWERS-3e342abcbe-
   67449562d1.txt. IP review: YES (ip-audit/compiler-fixes-e63f9ec860-
   67449562d1-word-opus-01/WORD.txt, sha256 e4e131979476...).

## Physical equality where contents were meant (writer's H)

59. e112268671 Flambda 2: Coercion.change_depth compares depths by
   their contents. Cherry-pick, unchanged, of the writer's 6f0c0f50e9.
   change_depth gave the identity only when its two depths were the
   same value in memory; now when they are equal (Rec_info_expr.equal).
   What a user sees: dumps lose coercions "~ depth do_not_inline ->
   do_not_inline" on callees. Checks: built before the commit; 29 tests;
   256/256; dune ok; standard library objects 0 of 79 differ (tree's
   flags, -O3, n-way, n-way -O3); fexpr and -dflambda differ in 6 units
   by those coercions only. Four references (flambda2/examples tests8,
   11, 12, 13) lose such a coercion: they are its test. Review (Astra):
   no defect. Answers: reviews/ANSWERS-e112268671.txt. IP review: YES
   (ip-audit/compiler-fixes-67449562d1-e112268671-word-opus-01/WORD.txt,
   sha256 acd99e12ed11...).

60. fc528aaa49 Flambda 2: const_null stays the constant Null after a
   reset. Cherry-pick, unchanged, of the writer's 5cb5ffae04: the fix
   of 56's review finding. New Table_by_int_id.add_with_id (refuses an
   id not given out yet, or an element or id the table holds); after
   Int_ids.reset the new table of constants holds Null under
   const_null's number. Test: api_tests/reset_const_null (export
   const_null, reset, import, is_null: three "true"). CORRECTION to 56
   and to this message: a compile DOES follow a reset in one process
   with ocamlopt on one .ml and -instantiate (the review of 60); so the
   hazard of 56 was reachable there, and only between 56 and 60.
   Checks: built before the commit; 29 tests; 256/256; dune ok with the
   new test; standard library 0 differ from 59 (tree's flags, -O3).
   Review (Astra): no defect; LOW the message's "no compile follows a
   reset". Answers: reviews/ANSWERS-fc528aaa49.txt. IP review: YES
   (ip-audit/compiler-fixes-e112268671-fc528aaa49-word-opus-01/WORD.txt,
   sha256 b1c09bf6692c...).

61. 095602a4b6 Flambda 2: continuation arities are compared by their
   contents. Cherry-pick, unchanged, of the writer's bbbe7d272f.
   Continuation_uses_env.union accepted the two arities of a
   continuation only when they were the same value in memory; now when
   Flambda_arity.equal_exact; the error prints both arities. No program
   is known to reach it. Checks: built before the commit; 29 tests;
   256/256; dune ok; standard library 0 differ from 60 (tree's flags,
   -O3). Review (Astra): LOW, the old test also caught one continuation
   recorded apart in two environments (equal arities are now accepted);
   kept, told to the orchestrator. Answers: reviews/ANSWERS-
   095602a4b6.txt. IP review: YES (ip-audit/compiler-fixes-fc528aaa49-
   095602a4b6-word-opus-01/WORD.txt, sha256 32adcf9107db...).

62. 7d698aa1c0 Flambda 2: disjoint_union needs ~eq; add
   union_disjoint_domains. Cherry-pick, unchanged, of the writer's
   a8f6dae959. Without ~eq the Patricia tree's disjoint_union gave back
   the first map when the two were the same value in memory (a map
   disjoint from itself); ~eq is now required, and the calls that gave
   none (11, in cmx, reaper, CSE, flow, lifting, types) call the new
   union_disjoint_domains, for which any common key is an error. No
   compiler path known to change. Checks: built before the commit; 29
   tests; 256/256; dune ok; standard library 0 differ from 61 (tree's
   flags, -O3, n-way, n-way -O3). Review (Astra): no defect; LOW, the
   new error names disjoint_union; LOW, the message's argument per call
   is too broad. Answers: reviews/ANSWERS-7d698aa1c0.txt. IP review: YES
   (ip-audit/compiler-fixes-095602a4b6-7d698aa1c0-word-opus-01/WORD.txt,
   sha256 e18fcea8687f...).

63. 2caaa9d2e8 Flambda 2: union_sharing, union_shared of stdlib maps
   give the union. Cherry-pick, unchanged, of the writer's e8f6b4c4b2.
   Container_types.Make_map.union_sharing and union_shared lost every
   key bound only in the second map; now they give the union (and the
   first map itself when nothing changed). No code calls them today.
   Test: tests/algorithms/container_types_tests (fails before: shows
   {1 -> x} for the union with {2 -> y}). Checks: built before the
   commit; 29 tests; 256/256; dune ok with the new test; standard
   library 0 differ from 62 (tree's flags, -O3). Review (Astra): no
   defect; LOW, one more pass over the map per call. Answers: reviews/
   ANSWERS-2caaa9d2e8.txt. IP review: YES, with a point FOR YOU: the new
   test file has no licence header (and api_tests/reset_const_null.ml
   neither, like its neighbours): yours to say (ip-audit/compiler-fixes-
   7d698aa1c0-2caaa9d2e8-word-opus-01/WORD.txt, sha256 29fcdaec1a85...).
   The writer ran the whole testsuite with 59, 61, 62 and 63 on its
   tree: 2784 passed, 0 failed.

64. 0a8e45f5ee Flambda 2: the makers of names stop when their counter
   is at max_int. Cherry-pick, unchanged, of the writer's d47c4e9593.
   Six counters of identifiers/ (variables, continuations, slots,
   symbols, two kinds of rewrite ids) stop with a fatal error before
   they pass max_int, as the maker of code ids already did. Checks:
   built before the commit; 29 tests; 256/256; dune ok; standard
   library 0 differ from 63 (tree's flags, -O3). Review (Astra): no
   defect; it lists other counters outside identifiers/ without such a
   test (debug and datalog ids, not names of terms): recorded, not
   changed. Answers: reviews/ANSWERS-0a8e45f5ee.txt. IP review: YES
   (ip-audit/compiler-fixes-2caaa9d2e8-0a8e45f5ee-word-opus-01/WORD.txt,
   sha256 da6096a2164a...).

## The n-way meet (B3's branch; your word on seed 134374)

65. 1c509a399d Flambda 2 types: the n-way meet defined a variable of
   its join twice. 66. d5f0989455 Flambda 2 types: n-way meet_row_like
   lost the variables of its only case. 67. 7ee69b051b Flambda 2 types:
   an equation was stored on a name that its meet demoted. Cherry-picks
   of B3's ad7c633228, 2531112b60, 00405882d8 (65 with a conflict in
   tests/api_tests/dune resolved by keeping every stanza). 65 and 66
   only with the n-way join; 67 is on the path of every meet
   (types/env/meet_env.ml): an equation now goes to the canonical name
   when its name was demoted during the meet. New api tests n_way_meet
   and alias_during_meet. Checks: each built before it was made; 29
   tests; 256/256; dune ok; standard library 0 of 79 objects, 0 fexpr,
   0 -dflambda differ, at the tree's flags, -O3, n-way and n-way -O3.
   Review (Astra): the three bugs are real, the fixes keep what was
   right; 67 can change ordinary compiles (none seen in the standard
   library); LOW, 67's message says four functions where five form the
   group. Answers: reviews/ANSWERS-1c509a399d-7ee69b051b.txt. IP
   review: YES (ip-audit/compiler-fixes-0a8e45f5ee-1c509a399d-word-
   opus-01/WORD.txt, sha256 314ae949ecde...; ip-audit/compiler-fixes-
   1c509a399d-7ee69b051b-word-opus-01/WORD.txt, sha256 0377c022d410...).

68. aff9ef0b52 Flambda 2 types: the n-way join left relations of kept
   types unreduced. Cherry-pick of B3's f240ba7528 (for exactness only;
   marked droppable by its author). Review (Astra): HIGH, it can refine
   a name by a relation that holds in only some joined environments.
   REVERTED by 70. Checks: built; tests; standard library 0 differ.
69. 2ab6766f2e Flambda 2: a flag to turn off inlining. Cherry-pick of
   fab7d24728 (made at my order on a side branch, report noinline-check/
   REPORT.md). -no-flambda2-inlining: no call is inlined by Flambda 2
   (Simplify and closure conversion); default on, nothing changes
   without the flag (standard library byte for byte). Tests
   flambda2/inlining_flag_on, _off. Checks: built before the commit; 31
   tests; 258/258; dune ok; standard library 0 differ. Flag off (the
   author's run): standard library compiles; testsuite 178 pass, 80
   fail (78 check-fexpr-dump, 2 allocation counts that need inlining).
   Review (Astra): HIGH, with the flag off it also erases Never_inlined,
   which probes need; a later resimplification would stop the compiler:
   FIX asked of its author (to land before the stable tip). LOW: Lambda's
   own beta-reduction still runs; ".cmx keep the same code" too strong.
   Answers: reviews/ANSWERS-2ab6766f2e.txt. IP review: YES (ip-audit/
   compiler-fixes-aff9ef0b52-2ab6766f2e-word-opus-01/WORD.txt, sha256
   9a9bf177b1f8...).
70. 4c6649f2f5 Flambda 2 types: revert the replay of relations of kept
   types. git revert of 68 (exact inverse). Brings back the loss of
   precision of seed 134374 (n-way only; not a wrong answer). Checks:
   built before the commit; 31 tests; 258/258; dune ok; standard
   library 0 differ at all four settings. IP review: YES (ip-audit/
   compiler-fixes-2ab6766f2e-4c6649f2f5-word-opus-01/WORD.txt, sha256
   96c610c2df2d...). IP of 68: YES (ip-audit/compiler-fixes-7ee69b051b-
   aff9ef0b52-word-opus-01/WORD.txt, sha256 ac689a03aeb7...).

71. 1bb82384fe Flambda 2: print sets and maps of names in the order of
   their text. Cherry-pick, unchanged, of the writer's c5c990276e. The
   printers of the Patricia sets and maps print in the order of the
   key's text (runs of digits as numbers), so printed sets no longer
   follow the numbers of names. Debug output: fexpr dumps do not change.
   meet_test.expected changes in order; tool-ocamlobjinfo/question.
   reference is again its bytes of before 56. Checks: built before the
   commit; 31 tests; 258/258; dune ok; standard library 0 differ.
   Review (Astra): no defect. Answers: reviews/ANSWERS-1bb82384fe.txt.
   IP review: YES (ip-audit/compiler-fixes-4c6649f2f5-1bb82384fe-word-
   opus-01/WORD.txt, sha256 b41a2c8952da...).

72. ed45891ea1 Flambda 2: apply_renaming keeps no flag in a local
   reference. Cherry-pick, unchanged, of the writer's 49f6b23a56 (asked
   by the tool lead: the port's text of these functions follows this
   form). Four apply_renaming functions (simple.ml, exn_continuation.ml,
   flambda.ml, set_of_closures.ml) carry their "changed" flag in a fold
   or use List.map_sharing. Same results. Checks: built before the
   commit; 31 tests; 258/258; dune ok; standard library 0 differ at all
   four settings. Review (Astra): no defect; LOW, one map rebuild is now
   n log n. Answers: reviews/ANSWERS-ed45891ea1.txt. IP review: YES
   (ip-audit/compiler-fixes-1bb82384fe-ed45891ea1-word-opus-01/WORD.txt,
   sha256 edbb9e218271...).

73. 678b592a0c Flambda 2: -no-flambda2-inlining keeps [@inlined never].
   Cherry-pick of 4a55c906e5 (by the flag's author): the fix of 69's
   HIGH. With the flag off only [@inlined always] and [@unrolled] are
   erased (so warning 55 does not fire because of the flag); [@inlined
   never], which probes need, and the others are kept. The message
   gives the scope: the two Flambda 2 inliners (Lambda's own
   beta-reduction still runs). The -help text still says "any function
   call". Test flambda2/inlining_flag_off_probe (two units, needs probes:
   fails before, passes after). Checks: built before the commit; 32
   tests; 259/259; dune ok; standard library 0 differ. Review (Astra): no
   defect; LOW on wording. Answers: reviews/ANSWERS-678b592a0c.txt. IP
   review: YES (ip-audit/compiler-fixes-ed45891ea1-678b592a0c-word-opus-
   01/WORD.txt, sha256 75f29cbbf9c2...).

74. 6aca2d92ed Flambda 2: union_disjoint_domains names itself in its
   fatal error. Cherry-pick of the writer's c80a475b5d (the review's LOW
   on 62). Text of a fatal error only.
75. 2527afec0d Flambda 2: Patricia_tree's valid refuses two kinds of
   ill-formed tree. Cherry-pick of the writer's 23f857ce13. valid (used
   by tests only) accepted trees on which fold and find disagree (a leaf
   with another key in the place of the key 0; a branch with prefix and
   bit 0). The form was derived by the proof of the maps of names.
76. d61b54f41d Flambda 2 tests: valid refuses five ill-formed Patricia
   trees. Cherry-pick of the writer's f07e4d594b: a test that forges the
   five trees with Obj (the tests cannot reach the representation);
   droppable by the orchestrator's word.
   Checks of 74-76: each built before its commit; at 76: 32 tests;
   259/259; dune ok (the 33 properties that call valid pass; the new test
   says false for the five, true for the good map); standard library 0
   differ at all four settings. Review (Astra): no defect; LOW, the Obj
   test checks logical fields, not raw sizes. Answers: reviews/ANSWERS-
   6aca2d92ed-valid.txt. IP review: YES (ip-audit/compiler-fixes-
   678b592a0c-6aca2d92ed-word-opus-01/WORD.txt, sha256 4db049c0402c...;
   ip-audit/compiler-fixes-6aca2d92ed-d61b54f41d-word-opus-01/WORD.txt,
   sha256 ac62496f83ce..., FOR YOU: no licence header on the new test).

## The neat series (your words: "keeping changes neatly on a branch as
## a sequence of commits so they can be used later"), 8 December

Branch flambda2-compiler-fixes-neat: 49 commits on 4280b7f2a0, one for
each topic, tip f917669b2c, the SAME TREE as the stable tip d61b54f41d
(git diff empty). The fixes branch is not rewritten. Each fix is folded
into its topic (the flags with their help texts and extra places, the
join sharing with its structural default, the inlining flag with its
[@inlined never] fix, the n-way join's orders in one commit, valid with
its test, ...). LEFT OUT: aff9ef0b52 and its revert 4c6649f2f5 (together
no change; the first was unsound). Only the tip is built (in
compiler-fixes/neat-wt, from nothing: status 0; testsuite flambda and
flambda2 259 passed, 0 failed; dune tests of flambda2/tests ok); the 48
commits before it are not built alone. The table old -> new, with lines added and removed:
compiler-fixes/NEAT-SERIES-1.md. Scan v5 clean. IP review: YES for all 49 (ip-audit/compiler-fixes-
neat-f917669b2c-word-opus-01/WORD.txt, sha256 18f69a52e26e...).

## What the fixes cost (standard library, .text of the 79 objects)

- 3: none measured (0 bytes; objects identical); an extra argument that is
  not a variable or a constant is computed even when the call returns.
- 4: +15 bytes; every delayed binding is flushed before End_try_region.
- 5: +1311 bytes (0.18%); nothing nontrivial is substituted into a handler
  that is not inlined, exception handlers included.
- 14: 0 bytes in the standard library.
- The others: no change of the standard library's output, but 10 (one
  continuation of camlinternalFormat reordered). Compile time not measured.

## The scan for sensitive text (version 5), on base..tip

THE IP REVIEW of 57a8694ce2..2988115f47 (the 20 commits of 7 December):
YES for each (two readers on all new lines and the messages; a planted
line found by both). Its word: ip-audit/compiler-
fixes-57a8694ce2-2988115f47-word-opus-01/WORD.txt, sha256 6105a9e9b025
...cdeb.

Last run 7 Dec on base..0242bcdd88 (all 53 commits): tmp/orch/sensitive-
scan.py sha256 13c33764d128...e3c86 through sensitive-scan.sh; output
scan-v5-0242bcdd88/: status 0, 59 rows of STATUS.txt, last line "SCAN
COMPLETE: every command ended with an expected status and an empty
standard error"; binary files not searched: 0 at the tip, 0 at single
commits. Hits: none in the added lines or in the messages, for any of
the 16 patterns. Hits in whole files at the tip are old public compiler
text, as in the run of 2 Dec on base..70f3c67975 (scan-v5-70f3c67975/:
the licence headers, CR comments of the compiler's developers, two URLs
of github.com/ocaml in runtime/array.c, its mention of jane/doc/
extensions). This is the pattern search only; the reading by another
model is the IP reviewer's.

## Not fixed: the other places that go by the order of names (plans)

UPDATE OF 7 DECEMBER (the lead's list as it is now: sha256 69d3ded4c51d
...815ca, 28 rows; row 29 added by the orchestrator from the tester's
run). Fixed today: row 1 (24, 29), row 16 (23, 25), the rest of row 13
(30), row 21 (31), row 23 (32), row 24 (33), row 17 (34), row 9 with the
join place of row 13 (35, 39, 41), row 25 (36, 39, 41), row 29 (38, 42).
Row 2: no change needed (below). Planned, no code (your word first): row
28, plans/PLAN-row28.md; row 15, the root, plans/PLAN-row15-root.md (a
counter instead of a hash: 40 lines). Listed, nothing fixed (the
orchestrator answers first): the printers of sets and maps of names that
a dump reaches, plans/PRINTERS-OF-NAMES-1.md. Left in types/: Bindings_
in_target_env.fold_existential_variables (row 25's other place) still
goes in map order; symbols are still ordered by the plain linkage name
(rows 16, 17, 23, 24), which a stamp in a name that gains a digit can
move (fixed names, by your ruling). The text below is that of 2 and 3
December, but row 2's.

Row numbers are those of the lead's list in its FOURTH text (2 Dec, night;
28 rows; simplify-port/lead/COMPILER-PLACES-THAT-GO-BY-THE-ORDER-OF-NAMES
.for-the-human.md, sha256 94aa4fbca523...b493a2). Fixed above: rows 3, 4,
7, 8 (with the mutable unboxing place of row 13) and 10. Row 15, the root,
is NOT fixed: commit 2 only makes the seed a constant. Your ruling of 2
December (code ids, symbols and slots are fixed names) makes an order over
them no fault for the proofs. No plan below is written yet; each goes to
the orchestrator first.

- Row 1 (simplify_let_cont_expr.ml 287-291, extra parameters for aliases):
  sorted by stamp: stable under a shift, not kept by a renaming. No order of
  the term is known there. Smallest change: the flow analysis records the
  order in which variables are defined (all variables in scope at a
  continuation are bound on the chain of its enclosing continuations, so
  that order is total and the term's), and this sort uses it: 40 to 60
  lines. TE.stable_compare_variables (binding time, unit, stamp) is not the
  smaller change: no typing environment there, binding times are not
  comparable across scopes (the compiler's comment at 279-286), and ties
  end in the stamp.
- Row 2 (CSE join, 354-367): NO CHANGE NEEDED, by reading (7 Dec). Sorted
  by TE.stable_compare_simples in the environment at the fork with the new
  cse_params; its last tie-break, for two variables of one binding time and
  one unit, is the stamp (types/env/typing_env.ml 568-587). That tie is
  reached only between variables of ONE OTHER compilation unit: every
  variable of the current unit gets its own binding time when defined
  (add_variable_definition takes next_binding_time and increments it,
  typing_env.ml 643-678), the arguments of the sorted primitives are names
  defined in the fork's environment or new cse_params (cse_with_eligible_lhs
  keeps only those, common_subexpression_elimination.ml 185-198), and all
  variables of other units share the binding time imported_variables
  (typing_env.ml 507-518). Their stamps come from that unit (an imported
  variable keeps its unit and stamp, int_ids.ml 556-557), so no shift or
  renaming of the names of the unit being compiled moves the order.
  Symbols go by linkage name (fixed names), constants by value. The
  creation of the cse_param variables inside the fold was the CSE place of
  row 13, fixed by commit 21.
- Row 14 (CSE, 180-245; found by the tester's run): two equations of one use
  that become one primitive: the one met last in a fold in name order wins,
  so the number of cse_param variables made changes (19 or 20 on the
  tester's cse_count.ml; the term after renaming has one cse_param either
  way; later stamps and symbol names move). FIXED by commit 17
  (df3353a8ff), above.
- Row 5 (value slots): not a fault by your ruling; not pursued.
- Row 6 (expr_builder.ml create_let_symbols): the lets of a lifted
  constant's symbol projections in Variable order. Committed (commit 19,
  above): the order of the projections instead, a smaller change than the
  Lmap first thought of.
- Row 9 (join_points.ml, the n-way join's join_param): Variable order (shown
  to flip); the join creates them in an order that itself follows maps in
  types/. Smallest change: number them as created (join_env.ml, about 15
  lines); the term's order only once the places of types/ that go by
  numbers of names (rows 21 and 25) do.
- Row 11 (uses of a recursive group in Continuation order): committed
  (commit 18, above).
- Row 12: names defined in the order of maps over slots or symbols (fixed
  names); the lead's list asks you one question on it (its downwards_env.ml
  place moves under a shift). Not pursued.
- Row 13: fresh names made inside folds. Its mutable unboxing place: fixed
  by commit 10. Its CSE place: fixed by commit 21. Its join place goes
  with row 9; its value slot place is over fixed names.
- Row 15 (int_ids.ml, the root): see commit 2 and the option below.
- Row 16 (a printer of types, debug output only), rows 17, 21, 23 to 25
  (types/, read by effect; no difference of the term found in the runs) and
  row 28 (the .cmx bytes): not fixed, not planned yet.
- Not bugs, by the lead's list: rows 5, 19, 20, 22, 26, 27; rows 12 and 18
  not for the proofs (fixed names).

## KNOWN AND RECORDED, NOT FIXED

At your word ("record"), 7 December.

- A SOUNDNESS FAULT of the n-way meet and join, seen on the compiler by
  a run (B3, 7 Dec 22:3x; -flambda2-join-algorithm n-way only, the
  binary join, the default, is right): a value that is a block of tag 0
  whose field is a block of tag 1, given two of its types and then one
  of them again, comes out of the join of one use with the case of tag
  1 only. By reading: the join inside the meet (extract_and_join_
  extensions, join_env.ml 894-911, 1141-1199) brings in a variable of
  one case with its own type, and meet_case (meet_and_n_way_join.ml
  566-612; the case is dropped at 588) later finds no value for it
  and drops the case. Not fixed; no commit of the branch changes it.
  Page: overnight-8dec/stream-b/b3/CARRIED-ON-THE-COMPILER-1.md; test
  (fails in its n-way part today): b3/carried/api/. The fix is with
  the writer.

- flambda2/simplify/variant_unboxing.ml fails when the n-way join is
  forced (and join points on): print only, same object (one parameter
  named join_param where the reference has is_int); so since the test
  was added; to promote when n-way becomes the default (root/
  VARIANT-UNBOXING-UNDER-N-WAY-1.md).

- Const.const_null across Int_ids.reset (from 56): MENDED by 60
  (fc528aaa49); reachable before 60 with -instantiate.

- Row 12, its place in simplify/env/downwards_env.ml, lines 818 to 838
  (add_lifted_constant_state, unchanged by the branch): the environment
  extensions of the symbols of lifted constants are added to the typing
  environment by a Symbol.Map.fold, so in the order of the symbols'
  numbers (a hash of the linkage name). Each extension, from
  make_suitable_for_environment, brings existential variables, which
  get their binding times in that order: the order decides the binding
  times of those variables, so which of two aliases becomes canonical.
  No change of the term was seen from it in any run (the tester's, under
  shifts and seeds, and mine on the standard library). The root change
  (row 15, numbers from a counter) would settle it under a shift of
  stamps: symbols would go in the order of their creation. Under a
  renaming of symbols (fixed names, by your ruling) it stays.

- The reaper makes names in an order of the numbers of names (found by
  the writer of hard compiler changes, 7 December, by a run). Each of
  the 1154 native units of the compiler's own main stage was compiled
  twice from the same inputs (the .cmi/.cmx of an unchanged build of
  9181b0afd2): by the boot compiler, and by it with numbers of names
  from a counter (row 15's change). 1153 objects are the same bytes; one
  differs: middle_end/flambda2/datalog/column.ml, the only file with
  [@@@ocaml.flambda_o4] (which turns the reaper on). Its -dflambda: the
  stamps of two value slots are exchanged, and so two offsets in a
  closure (0x18 and 0x20; .text the same size), with stamps of function
  slots, variables and continuations. By reading: reaper/unboxing_
  analysis.ml 742-769, a Datalog.Cursor.fold over a table keyed by
  Code_id_or_name makes variables inside the fold (line 760); where the
  slots are made was not read. The reaper is off by default and in the
  smallest Simplify. Records: compiler-fixes/root/cross/ (results.tsv,
  column/{base,root}/out.txt, cross_all.py).

- A maker of fresh names that is not always fresh (the writer of hard
  compiler changes, by reading): Variable.create_in_compilation_unit
  called with a unit other than the current one (reaper/unboxing_
  analysis.ml 761; reaper/traverse_acc.ml 704) can give back an
  imported variable of that unit with the same stamp, since
  Table_by_int_id.add gives back the number of equal data (unit and
  stamp). Reaper only; true before and after the root change; no
  program that shows it was looked for.

## November bug fixes not committed: plans (to the orchestrator first)

- T7-24 (#8097, `let*` last in a function is not a tail call): adds a
  field to Texp_letop (typed tree; five files, 26 lines). Plan: that diff.
- T3-18 (#8107): 55 lines in lambda_to_flambda.ml, three testsuite outputs
  change. Plan: that diff.
- T5b-1 (#8092, Stack overflow in the join at -O3): 90 lines in six files of
  types/; needs a test. Plan: its author's second form.
- T4-9 (types built by hand only): 14 lines net; its test would be a program
  linked with the types library (api_tests). Later.
- X2-4 (#8088): not taken: a comment there says merged PR #7589 fixes it.

## The November list: what was taken and why not the rest

Of the 27 marked offered: TAKEN T6-6, T6-5, T6-3 (3, 4, 5), T1-14 (11),
X2-5 (12), X5-26 (13), T7-23 (14), T7-25 (15). PLANS: T7-24, T3-18, T5b-1,
T4-9; X2-4 not taken. FIXED BY A PULL REQUEST MERGED AFTER 07a23cd839:
T1-13/T1-12 (#8132), X5-5 (#8009), X5-6 (#8000), T7-21 (#7371), T5-10
(#8191), R5-3 (#8207); in main itself: X2-6 (#8004). AN OPEN PULL REQUEST
COVERS IT: C4-2 (#7317), T7-18 (#7945), T7-22 (#8301), T7-17 (#8295) (who
opened the last two not checked). CLOSED AS INTENDED: T6-1/X5-3 (#8095),
T6-4 (#8110). CANDIDATE REJECTED BY A DEVELOPER: T3-17 (#8075).
QUESTIONS OF INTENT (not fixed): P1-6 (#8083, NaN bits of x *. 1.), X5-28
(#8106, closed by you as expected), T7-20 (#8068), T5b-6 (#8103). KNOWN TO
THE DEVELOPERS: X5-2/T5b-9 (recursive modules), T1-11 (#8030), T1-4 (#7998),
T5b-10 (#7936), X2-17 (#7705), X2-12 (#8315), T4-23 (#7875). NEVER OFFERED:
X2-13 (#8073), T6-11, R4-9.

## An option for int_ids.ml, not taken (no upheaval, your word)

Number the names of a table by a counter in the order of creation, with a
second table from the data to the number so that a name met twice (a
symbol, an imported name) keeps one number. Every map of names would then go
in creation order, which no shift of stamps or change of file name moves.
Not done: it changes the order of the whole output once; references of the
testsuite that print terms may change. To measure first: compile time and
memory of the compiler's own build. The .cmx format does not change.

## The whole testsuite

At the stable tip d61b54f41d (8 Dec, 01:09 to 01:27 UTC, 4 jobs): 3019
test files, 2797 passed, 222 skipped, 0 failed. Against the base run
(ts/base) only new tests differ (32, each absent -> passed); against
the run at 57a8694ce2 (ts/final) only the 15 new flag tests
(ts/COMPARE-stable-vs-base.txt, ts/COMPARE-stable-vs-final.txt).


Run 2 Dec, ended 21:45 UTC, at base 4280b7f2a0 and at tip 70f3c67975,
same build options; the comparison is compiler-fixes/ts/COMPARE.txt, the
logs are in ts/base and ts/tip.

- base: 2987 tests; 2765 passed, 222 skipped, 0 failed.
- tip: 3002 tests; 2780 passed, 222 skipped, 0 failed.
- Differences: only the 15 new tests (absent at base, passed at tip). The
  same 222 are skipped in both runs; no other result changed.

At the FINAL TIP 57a8694ce2 (3 Dec, 01:25:59-01:34:36 UTC, 4 jobs, after
the gate of stage 149 ended; compiler-fixes/ts/final, comparison
ts/COMPARE-final.txt, against the same base run):

- base: 2987 tests; 2765 passed, 222 skipped, 0 failed.
- final tip: 3004 tests; 2782 passed, 222 skipped, 0 failed.
- Differences: only the 17 new tests of the branch (absent at base, passed
  at the tip); no other result changed.
