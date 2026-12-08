# State of the writer of hard compiler changes

Written at 2026-12-08 12:17 UTC. Folder: compiler-fixes/root/ (scripts, logs, results). The keeper's
tip is d61b54f41d. NOTHING OF TONIGHT HAS LANDED; nothing lands without the owner's word.
## 1. NEWEST: UPSTREAM's #8191 ALONE COMPILES A PROGRAM WRONG, WITH NO MESSAGE (runs)
PAGE WITH THE RECIPE FOR UPSTREAM: root/UPSTREAM-8191-ALONE-1.md. The tester's 51-line case saved as
p.ml, `-O3 -flambda2-join-algorithm n-way`: the clean upstream base 4280b7f2a0 + #8191: 10 of 300
lines wrong, status 0; the unpatched boot compiler built the same way: right; with #8245 too: wrong;
with my guard: right. The name of the file matters (as q1-10.ml it is right; why is not found).
THE CAUSE (a print): #8191 lets the n-way join give an inverse relation to the tag of a variable that
only some joined uses have; adding the joined level runs the reduction through it, a meet on that
variable's type where it has no value. Upstream's meet then joins what the cases say ("u is C0, C2
or C4" at the top level); with candidate (i) beside it no case is left and code is made Invalid.
## 2. THE GUARDED HEAD (the orchestrator's ruling): flambda2-compiler-fixes-all-guarded-on-tip
(z1-tree), on the keeper's head with everything 9b1698b80b: HEAD cd4ff0e6dddd4d9c7ec3527a38b25c42761fc3eb
= the guard 64d241c51f (join_env.ml: relations only for a name that all joined environments have, as
before #8191) + two tests. Runs on its tree (root/z1/branch-guard.txt): build from nothing status 0,
install sum ec8fedaaf1d411fc; flambda and flambda2 275 passed, 0 failed; all-programs.sh 29 right;
the tester's files 36 right of 36. Cost: 38 of 1154 objects differ from 9b1698b80b with the n-way
join, all 38 with the same instructions. Origins YES. The types reviewer: no blocker; THE GUARD IS NO
PROOF that a name has a value. PAGES: compiler-fixes/CANDIDATE-ALL-GUARDED-ON-TIP-1.md (owner);
root/N-WAY-JOIN-INVERSE-RELATION-1.md (cause). The keeper's gate (ag-wt), second run: 2813 passed, 0 failed.
## 3. THE FAULT OF THE BINARY (DEFAULT) JOIN: a wrong arm at -O3 ALONE. THE BRANCH HAS ITS HEAD
THE CAUSE (page root/BINARY-JOIN-CASE-LOST-1.md): a later binary join puts an equation again on a
variable that one arm made, because ONE use has one; adding the level meets the type with itself and
the binary meet adds the join of what its cases say, which holds only where the variable has a value.
THE FORMS (runs): fixes in the meet go wrong on k3 or k4; form 2 is right, 318 objects differ; THE
JOIN FIX (a fork variable is in the join only if every use equates it): right, 152 (139 same code).
THE BRANCH: flambda2-compiler-fixes-binary-meet-on-tip (binary-meet-tree), HEAD 98abbfab05 = the fix
ed580bdfad + five tests. Whole testsuite 2802 passed, 0 failed; origins YES; review 0 blocking.
PAGE: compiler-fixes/CANDIDATE-BINARY-MEET-ON-TIP-1.md. NOT KNOWN: no proof that "every use has an
equation" means the variable has a value (S1 of the review); no program against it is known.
## 4. The n-way meet (root/N-WAY-MEET-CARRIED-2.md): CANDIDATE 1 on the tip, 7809934fbc: STANDS STILL.
## 5. TWO SMALL CANDIDATES (pages in compiler-fixes/; runs of each: build ok, flambda tests pass, the compiler's
1154 objects are the tip's bytes; origins YES). CANDIDATE-FORMS-KIND-COMPARE-ON-TIP-1.md: kind-tree, 2bbaaa2d32 = forms
1358ef5d1d + the two places of T6-11 + a test. CANDIDATE-ALIAS-ORDER-ON-TIP-1.md: alias-tree, f8aab720a4 = the tip +
28254c2eda (aliases.ml: two variables of one other unit are ordered by stamps; B4's heavy-check error is gone) + tests.
## 6. Trees (do not write in them): root-tree = base 1bb82384fe; counters-tree = 49f6725574; nway-tree, terms-tree =
candidates 1, 2; upstream-tree = clean upstream 4280b7f2a0 (root/z1/inst-*); binary-meet-tree = 98abbfab05; z1-tree = cd4ff0e6dd.
FOR THE OWNER: which head lands; what is offered upstream (the index compiler-fixes/FOR-UPSTREAM-1.md).
