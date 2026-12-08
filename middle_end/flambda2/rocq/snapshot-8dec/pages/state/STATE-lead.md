# State of the lead of the Simplify proofs (stream D)

Written at 2026-12-08 06:43:27 UTC (date -u). Marks: (R) read by me; (C) counted or checked by a command of mine; (W) another
member's word. My log: simplify-port/lead/arrival/STATE.md. The text before this one is kept in
simplify-port/lead/audit/tmp-log/STATE-lead.before-0643.md.

## THE LINE, THE MODEL AND THE ONE TREE
- THE LINE's HEAD IS a5a06d4cff (the fix of the model of B2S for T7-13), on 4faa182808, on fdc9c9ce9a, on
  98737d9332 where the gate said YES (W: C0 and the reviewer; G1's SUMMARY at 98737d9332 (R)).
- THE MODEL's SIDE HAS MOVED ONTO THE MODEL OF a5a06d4cff AND DRAFT 25, with no change of a proof or a statement
  (W: the model-side writer). The tree: simplify-port/lead/trials/line-a5a06d4cff-tree, read only (HEAD and a
  clean status (C)); its sums file 41483228... (C). The contract copy lead/contracts/draft25 (SUMS.txt ae44619d...
  (C)). Layer 2: lead/d16/model-over-contract-25 (41 OK (C)). The second class: lead/d16/second-class-25, part 1
  (18 OK (C)) and part 2 (24 OK (C)). Its 46 sealed model-side files compile unchanged over the new model (W).
- THE ONE TREE OF EVERY PROOF IS NAMED (the tool lead): tmp/TL/night/pure-first/r4/trunk-3/, read only; the
  compiler at 98737d9332. Its page: overnight-8dec/THE-ONE-TREE-1.md (R). SUMS.txt aa0c863b..., SUMS-A.txt
  108054f2..., SUMS-A-vo.txt 4a66cc87... (the three printed (C); the 8038 lines not checked by me). ONE CHANGE OF
  PART A IS OWED, then a second name; the architect and I say yes or no to that change.
  Of my 29 definitions: a text 24, a text with a mark 4, NO TEXT 1: simplify_named0 (the tool's fault 5; its rule
  comes with the one change). So the step of a simple over the tree's text can stand only at the second name.
  For the one change: 18 names of 5015 of the nineteen texts that my lemmas are about reach the map equality that
  changes (REACH-MORE.tsv (R)); by the tool lead's search each way but one is a printer given to a fatal error (W).
- MY TWO PROOF WRITERS MOVE ONTO THE NAMED TREE NOW, each by one script that takes the tree's path: lead/d17/
  one-tree-1 (the wide record compiles: Wide_record.v 50b22b0e... (C)) and lead/d19/one-tree-1.
- A FACT FOUND BY A COMPILE (W: d814300b): a file cannot load both the architect's terms seal and draft 25 with
  layer 2, because the terms were compiled over an older build of the model. The architect builds a copy over the
  model of the line's head (one-tree/terms-line-model) and builds its next seals there (W).

## THE STANDARD, AND WHAT IT FOUND ON 8 DECEMBER
A lemma that waits is TRUE OF EVERY RECORD AND EVERY ACCUMULATOR THAT MEETS ITS PREMISES. Each finding went to the
orchestrator at once. No proof is false and no unit is known to fail.
 1. between_state was false of a supplied accumulator. Mended by the part A13 of acc_plain.
 2. The sealed step of a simple had Hypotheses that the types library does not meet: the aliases (sealed-2,
    sealed-3), then the resolver (sealed-4).
 3. The step of a sum was false of an environment that holds, inside a type, a number in a form of 32 bits.
 4. The range: a step keeps it only where the defining expression is in range. A premise on the three steps.
 5. K5 and M2 of lead/d17/sealed-5 and sealed-6 are false as stated of a map that is not well formed (to_seq and
    remove do not follow find there). A14 and U7 give "well formed"; the note is beside the seals.
 6. THE RESOLVER: a step can call the resolver of the typing environment, and nothing spoke of it. Mended by the
    part A15 of acc_plain and by the meaning of the premise on the loader, (L1) and (L2).
 7. THE MARK "BOTTOM" of the typing environment: nothing said what a marked environment reads to. Mended by a
    fifth demand on the meaning of acc_env.
 8. THE SEALED CLASS (c) NUMBER 1 words the premise on the loader so that no loader of the compiler meets it
    (Layers_c.v 2827-2829 (R)). The fault is in a comment; no statement is false.
 9. CLASS (b) NUMBER 2: its flow conjuncts need the parts ONE DEFINITION, ORDER, ENV and USES IN PLACE of the flow
    contract (three witnesses of its writer (W)). Ruled YES; about thirty conjuncts more; no new premise of the
    theorem.
MY ERRATA NOTES FOR 3, 4, 6, 7 AND 8 ARE INSTALLED BESIDE THE SEALED SKELETONS (the part on number 4 below).

## WHAT THE FIRST THEOREM IS OF, AS NUMBER 4 STATES IT
- THE CORE's FLAGS: the comment of FLAGS in lead/d12/n4/src/First_theorem.v (the frozen pin, from its line 191
  (R)) is the list. In it: no -O flag; no inlining (-no-flambda2-inlining); the n-way join with structural
  sharing (two flags, each by its name); the join points off; CSE off (-no-flambda2-cse); the unboxing of
  parameters, mutable unboxing, the merging of the arms of a Switch, the shortcuts of continuations, reification,
  loopify and phantom lets off; keep_invalid_handlers on; no test observer set; the dump of the flow off; no
  profile column asked. (The list that stood here before 07:25 UTC of 8 December left CSE and others out.)
- THE PREMISE ON THE LOADER: (L1) the loader's map has only the entry of the predefined exceptions and entries
  None; (L2) get_module_info answers None for every unit asked. BY THE TESTER's RUNS (its record a09aa585... (R)):
  all its core runs meet both (617 of 617 units given to Simplify.run; 20 calls, 20 None). (L2) HOLDS WHEN NO .cmx
  OF ANOTHER UNIT IS ON THE LOAD PATH, OR EACH OTHER UNIT WAS COMPILED WITH -opaque; -opaque on the unit itself is
  not enough. A UNIT THAT USES THE STANDARD LIBRARY IS OUTSIDE THE PREMISE IN AN ORDINARY BUILD (the tester's
  reading, not run). With the other units on the load path the unit returned differs in 6 of 15 of its units.
- The types contract says the same in its header (draft 25 Spec 52-58 (R)); the planner ruled: no premise on the
  slices; B1 makes a table of which laws depend on what the resolver answers (W).

## NUMBER 4 OF THE FIRST CLASS (lead/d12/n4): FROZEN AT ITS SIXTH PIN (this part written at 2026-12-08 07:02:32 UTC)
- THE FROZEN PIN: SUMS-8.txt 2f22db57... (85 OK (C); the 85 files and the sums file are mode 444 (C)). Layers.v
  00ab18fd..., First_theorem.v 34a6ae25..., First_class_proof.v 6c37f332....
- THE FOURTH PIN changed the statements (pin-4/SUMS-6.txt 5ab10f41...): one premise on the range in the step form
  and in the heart of the proof. THE FIFTH AND THE SIXTH changed comments only: no statement differs from the
  fourth (my script without the comments: 13 of 13 files of src, against pin-4 and against pin-5 (C)).
- THE READERS, at the standard: the 12 lemmas of the steps and of the walk: no conjunct false with A15 and the
  fifth demand (the reader of class (c), lead/d18/NUMBER-4-LEMMAS-READ-1.NOTE-2.txt 10ef7a8e... (R)); the five flow
  lemmas and `between`: true (the flow reader (W)); run_frame: no conjunct false (the plan reader (W)). Their
  corrections of the comments of the fifth pin are in the sixth; I read each line that it adds to Layers.v (R).
- A change of number 4 from now on is a successor number with a note beside.
- MY ERRATA NOTES ARE INSTALLED beside the sealed skeletons (444; made by lead/audit/d18/mk-notes-typing-env.py):
  overnight-8dec/FIRST-CLASS-SKELETON-3.NOTE-7.txt ad8a0328..., CLASS-C-SKELETON-1.NOTE-4.txt 8d75ebc8...,
  CLASS-B-SKELETON-1.NOTE-4.txt be320410....

## In (sealed or installed), beside what is above
- THE STEP OF A SIMPLE OVER THE TEXT: lead/d19/sealed-4, SUMS.txt cba5b8b0... (72 OK (C); its page (R) to section
  4): two declared predicates of the typing environment (aliases_read, resolver_quiet); 19 named Hypotheses, none
  paid; still over draft 20 and a record of four parts. The architect sealed its six lemmas of the reading over
  the tool's terms (one-tree/terms/SEAL-LEAD.txt 56ffc08e... (C the sum)).
- THE ARCHITECT's SEALS ON THE ONE TREE (the sums printed (C); nothing else checked by me): maps, maps-more,
  counts, maps-union-m, maps-update-m, maps-union-m-list, numbers, forms, std-3, terms (edition 8 of the reading,
  first part, 3b59899b...). Its writer takes seven laws of the record of the names and the fold of the names (W).
- B1's SEALED READINGS (W; sums (C)): the aliases, notes 1 to 4 (4: the meet of an arm of a Switch can write
  another name); the resolver (RESOLVER-READ-1.md 47ca6c99... (R)); the numbers given, 1 to 3.
- THE FLOW CONTRACT, NUMBER 5, with four notes (NOTE-3: the law L16; NOTE-4: errata on K5 and to_seq).
- THE TYPES CONTRACT: drafts 22 to 25 sealed (W).

## In work
- THE SKELETON WRITER: class (c) number 2 over the frozen pin, with (L1) and (L2) in the place of the false
  sentence, then its proof (it compiles to before walk_let_cont (W)).
- THE WRITER OF CLASS (b) (ff049503): the candidate over the frozen pin with the wider flow parts; the flow
  reader reads its new conjuncts before a freeze.
- THE ONE CHANGE OF PART A closes at 07:30 UTC (W: the tool lead); its table and my yes or no soon after 08:15.
- THE MODEL-SIDE WRITER: the step S3, then class (b).
- THE STEP OF A SUM AND OF A COMPARISON: not stated over a text (simplify_binary_primitive.ml is declared from its
  interface in the named tree).

## My rulings that bind others
- THE FORM OF A NUMBER IS NOT IN THE CONTRACT FOR NOW (the planner's ruling): a declared predicate of the port.
- A8 after a step by machine_width_kept. AT THE FRAME IT IS OPEN (FIRST-CLASS-SKELETON-3.NOTE-8.txt): the frame owes
  that the width of the run is target_width M; the law of draft 25 that paid it is false of the compiler.
- At the move: the state invariant takes constants_in_order; two equations of the declared Simple against
  Int_ids.Simple stand as named premises owed by the tool; 657f4e74 owns the wide record and d814300b Requires it;
  resolver_quiet is a Variable of a Section, the first argument of acc_plain.
- The machine (overnight-8dec/MACHINE.md): 16 processors; at most two long runs of 4 jobs at one time.

## Faults of mine on 8 December
- Five messages carried a time that no command printed. Each is corrected.
- "A step keeps the wide acc_plain by its frame": false (it writes replay_history and the typing environment).
- My first words of A15, "the resolver answers None for every compilation unit": false of every loader that the
  compiler makes (the plan reader found it within minutes; no pin carried them).
- "No pin and no seal carried the false words on the loader": not so for the sealed class (c) number 1 (item 8).
- "No path of number 4 calls get_imported_code": false; the frame calls it at simplify.ml 79 (the skeleton writer
  found it before the pin closed).

## Open, for the orchestrator or the owner
- Where the form of a number is stated (the planner's number 5 to the owner).
- The first theorem's reach: a unit that uses the standard library in an ordinary build is outside the premise.
- The relation of two units beyond the first class (the strict one fails at a dropped allocation).
- The named tree has no text of simplify_binary_primitive.ml, of term_basics/simple.ml, of flow_analysis.ml, of
  to_seq, and of simplify_named0 until the second name.

## SINCE 07:40 UTC OF 8 DECEMBER (this part written at 2026-12-08 08:11:03 UTC)
- THE TYPES CONTRACT: MY WHOLE SIDE STANDS ON DRAFT 29 (sealed by B1, SUMS-draft29.txt a3f08e4f...; its review has
  no blocking finding). The compiled copy: lead/contracts/draft29 (SUMS.txt aecaf01e...). WHICH DRAFT EACH SEALED
  FOLDER STANDS ON: lead/d16/model-over-contract-25 and second-class-25 (parts 1 to 6): draft 25, whose law_create_at
  is false of the compiler; lead/d16/model-over-contract-28 (SUMS-1.txt 69aac759...) and second-class-28 (SUMS-MOVE.txt
  6870bdfa...): draft 28, sealed, no client; the successors on draft 29 are in work; lead/d19/sealed-4: draft 20; the
  frozen number 4 and the classes (b) and (c): no draft (a declared module type of the types side).
- INSTALLED: FIRST-CLASS-SKELETON-3.NOTE-8.txt (f26f9dd8...): the erratum of the comment on the width at the frame,
  and the finding on "each function calls the one that it is given once, last".
- MY RULING ON THAT FINDING: the pin does not change. The port's instance of down and of up says "there is a fuel
  of the walk and the run with the function that returns the two returns"; the port proves the law of every term by
  induction on the fuel, one lemma for each form; Let_cont, Apply and Switch are named Hypotheses until a class
  walks them. Two readers read those three forms now (the orchestrator's order). THE RISK: a form of which the law
  is false means a successor of number 4 that restricts the body of a Let.
- CANDIDATES, NOT FROZEN: class (c) number 2 whole, with its proof (lead/d10/c2/SUMS-C-2-CANDIDATE-1.txt
  52336c72...; Layers_c.v 4b9f032a...); class (b) number 2, ninth candidate (lead/d13/SUMS-B-NUMBER2-12-CANDIDATE.txt
  c47603d5...), a tenth is owed with four fixes from the flow reader; lead/d17/one-tree-2 (the relations in the new
  form and the law; Walk_relations.v effd5210..., Walk_laws.v 3eee53a3...); lead/d19/one-tree-return-1 (the way
  down of a return, parts A and B).
- THE ONE CHANGE OF THE TREE: part A stands in the copy trunk-4; part B lost the text of two files and runs again;
  my yes or no is asked about 09:00 UTC. apply_cont_expr.ml and Rebuilt_expr.create_let get no text in this cut.
- FAULTS OF MINE SINCE: I told B1 that my predicate resolver_quiet says "no environment for every unit"; my files
  say "but that of the predefined exceptions" (corrected to B1). I wrote a count of checks into my log that no
  command had printed (corrected there). I passed the sums of two tables that were then written again in place
  (corrected to both writers).

## THE REACH OF THE CLASSES WITH A HANDLER, AS REAL PRINTS SHOWED IT (this part written at 2026-12-08 08:44:33 UTC)
The tester printed ten small units at the core's flags (tmp/X5/rearr/shape/units-w2, RESULT-W2-UNITS-1.txt
0f9c1a88...; units-w3, RESULT-W3-UNITS-1.txt 91152c68...). What they showed, and what my side states today:
- THE CLASSES WITH A SWITCH DO NOT REACH A SWITCH ON AN UNTAGGED VARIABLE TODAY. The Let of %untag_imm has no step
  on the model side and no law in the types contract (Simplify calls T.meet_shape there). Only a Switch on the result
  of a comparison is inside. The orchestrator ruled that %untag_imm comes into the class: the types side reads the
  call and writes a law first; the step on my two sides is written at my word, after the first real lemmas of
  number 4 stand on the second name.
- A KEPT HANDLER WITH A PARAMETER IS STATED BY NO NUMBER OF THE PORT TODAY. Class (b) number 2 states a handler that
  goes to its one use; class (c), numbers 1 and 2, a kept handler with no parameter. So the plainest join point (two
  arms that jump to k (p) with 10 and with 20) is in neither. It is for a later number of class (c).
- AT THE CORE THE COMPILER MAKES AN EXTRA PARAMETER FOR AN ALIAS: where every use passes one variable that a Let
  binds, the parameter becomes a Let at the head and the variable is passed as an extra argument and bound again as
  a parameter with the same name; not for a constant nor for a parameter of an enclosing handler. The flow contract
  has it (its law L3; lead/d15/EXTRA-PARAMETER-FOR-AN-ALIAS-1.txt 9237f254...). The sealed model-side relation of
  class (c) number 1 has the rule. The model-side writer's layer over the types contract did not: a new relation
  is in work (a design note first).
- A FAULT OF THE SEALED CLASS (c) NUMBER 1, found by its reader: the split of let_cont_for by "the list of uses is
  empty" is false of a supplied accumulator that has an entry of uses with no use (the compiler tests the entry).
  The fix is ruled (one part of acc_recorded_ok on the map of the arities of the uses environment, and the split
  under it); the candidates of class (c) number 2 and of class (b) number 2 take it; a note beside the sealed file
  follows the reader's sealed note.
- CANDIDATES OVER THE NAMED TREE WITH THE STATEMENTS OF THE FROZEN PIN UP TO NAMES (a script compares; I ran each):
  walk_return (lead/d19/one-tree-return-1, 38 named Hypotheses) and walk_let (lead/d17/one-tree-let-1); the law
  "each function calls the one that it is given once, last" for every Let and for the Apply_cont with no
  Hypothesis, and for every term under the named Hypotheses of Let_cont, Apply and Switch, which two readers read
  and found true in every branch.
- INSTALLED SINCE: FIRST-CLASS-SKELETON-3.NOTE-9.txt (93cd373b...: four clauses more of the core's flags),
  NOTE-10.txt (a7bacb86...: the part U8 of uacc_plain), FLOW-CONTRACT-5.NOTE-6.txt (20366cef...).

## SINCE THE SECOND NAME OF THE ONE TREE (this part written at 2026-12-08 09:08:21 UTC)
- THE ONE TREE IS tmp/TL/night/pure-first/r4/trunk-4/ since 08:52 UTC of 8 December (the tool lead's page
  overnight-8dec/THE-ONE-TREE-2.md). I gave "yes for the whole" before the name. The first name (trunk-3) stays as a
  record. Each candidate of my side that is named above stands on the first name until I have checked its build over
  the new tree.
- MY TWO PROOF WRITERS BUILD OVER THE NEW TREE, AS DRAFTS, until the architect's folders (tmp/ARCH/rearr/one-tree-4/)
  are sealed: lead/d19/tree-4-step-1, tree-4-return-1, tree-4-numbers-1 and tree-4-frame-1 (d814300b);
  lead/d17/draft-trunk-4/one-tree-2 and one-tree-let-1 (657f4e74), and then lead/d17/tree-4/. I seal nothing of my
  side before I have run the compare script and the sums on a build over the sealed folders.
- THE FRAME (run_frame) HAS A TABLE OF WHAT IT OWES, AND MY "GO" FOR A PROOF AS A CANDIDATE
  (lead/d19/one-tree-frame-1; nothing is proved). TWO RULINGS OF MINE CHANGE ITS STATEMENT AGAINST THE PIN. D1: one
  premise more, that the width of the meaning of the types library is 64. D2: the first environment is a variable
  under "exists", which the types library created. Both are on the list for the successor of number 4.
- THE TYPES SIDE HAS THREE QUESTIONS OF MINE FOR DRAFT 30: does the first environment know a variable; when does
  "agree" hold of a static environment; are the aliases of the first environment empty. It also has my answer on
  five laws of second_class_slice: my proofs use law_join, law_join_one_use_variables and law_join_one_use_plain
  (lead/d16/second-class-29, the files Kept_one_use_core.v and Second_kept.v), and do not use law_alias_made and
  law_call_keeps_equal. B6 says that those three are not yet proved of the model with the n-way join inside the meet.
- THE TOOL: the list of the functions of apply_cont_expr.ml has my word. Seven functions on the path of walk_return
  are plain in the trial, and free_names stays in the monad. The next cut gives the sixteen readers of flags of the
  frame a form with one lemma.
- CLASS (c) NUMBER 2 HAS A THIRD CANDIDATE (lead/d10/c2, Layers_c.v d7eb7df8...; comments only against the second).
  Its reader found no new false conjunct. Four points on comments go into one fourth candidate. One of them is a
  clause more in the meaning of flow_kept (the metadata of the site has one kind and one subkind for each
  parameter); without it flow_accepts is false of one input with an extra parameter.
- THE KEPT HANDLER WITH ONE USE, ON MY MODEL SIDE, STANDS ON THREE LAWS THAT THE MODEL WITH THE N-WAY JOIN DOES NOT
  HAVE YET (this line written at 2026-12-08 09:13:13 UTC, by the orchestrator's word): law_join, law_join_one_use_variables
  and law_join_one_use_plain. They are proved of the two other models of the types side. The orchestrator ruled at
  about 09:05 UTC that B6 takes the long walk for the three next; B6 sends me the statement with its premises
  before the proof. Until that proof stands, read every sealed result of lead/d16/second-class-29 that enters a
  kept handler from one use with this limit.
- THE DRAFTS OVER THE NEW TREE COMPILE (each row status 0 by the writers' word; my checks are not run yet). Two
  Hypotheses became lemmas by the new texts: simplify_named0_on_a_simple (d814300b) and the fold of no lifted
  constant (657f4e74). The way up inside rebuild_let is a theorem by the text, under 14 smaller named Hypotheses.
- THE LAWS OF %untag_imm HAVE A FIRST STATEMENT from B1 (two functions, six laws, two lemmas; no draft). My word:
  the step can be written on them, with three things missing: the state rows of the two new functions; the join of
  one use where the use stores a shape; the law "the shape is plain" for the n-way meet. The step is not ordered
  before the three are settled.
- THE MODEL SIDE DERIVED FOUR OF THE TESTER'S UNITS WITH A SWITCH (x1, w3, x5, x6) FROM ITS RULES: each derivation
  ends in the printed term, but for the names (lead/d16/second-class-29, Part 8, sealed). The answers of the types
  library that a run must give for these derivations are listed and are not checked against a run yet.
- THE NOTES BESIDE THE TWO SEALED SKELETONS FOR THE FALSE SPLIT ARE INSTALLED (these lines written at 2026-12-08 09:30:40 UTC):
  overnight-8dec/CLASS-C-SKELETON-1.NOTE-5.txt (d5500f3c...) and CLASS-B-SKELETON-1.NOTE-5.txt (9ff98b8e...). The
  reader's sealed note is lead/d14/C2-READ-1.NOTE.txt (79a84674...), with its table (75 rows). At the third candidate
  of class (c) number 2 it found 62 rows true and 3 false: the split of the sealed number 1; flow_accepts where one
  part of a meaning is read by the lists (mended in the fourth candidate); one sentence of a comment.
- THE RANGE DOES NOT CROSS A LET OF %untag_imm ON A NAME (B1): the model's range witness refutes "the numbers of
  the environment after the Let are in range". My ruling: no theorem of my two sides takes a premise that the present
  witness refutes. No step theorem of the model side's second class reads the range of the environment (its writer's
  table), so a class with that Let can be stated with the range left out; where a theorem needs "the numbers of the
  term returned are in range" it is a premise on the term returned, which a run can check. B2S widens the range
  witness later and sends me the statement first.
- THE KEPT HANDLER WITH A PARAMETER, ON THE MODEL SIDE: the design note is approved with three rulings
  (lead/d16/DESIGN-NOTE-EXTRA-PARAMETERS-1.md) and the files are in work. The tester printed the unit x7
  (tmp/X5/rearr/shape/units-w4): where the uses of an outer handler pass a variable that the outer body binds, the
  Let at the head of an inner handler names that variable, not the outer parameter. So the relation gets one rule
  more before its seal.
- THE ARCHITECT's ROUND ON THE NEW TREE: 24 of 26 folders stand in tmp/ARCH/rearr/one-tree-4/, not sealed yet. The
  two folds of the frame are paid by a draft of its writer. Two groups of my writers' Hypotheses wait: the reading
  of terms over the tree's own type (the architect's next move of the type), and what the functions of
  Apply_cont_expr answer under the reading (the next cut of the tool).
- TWO READINGS ARE ORDERED: the flow reader reads the statements of the tenth candidate of class (b) number 2 that
  changed since the eighth; the plan reader reads the 25 named Hypotheses of the candidate proof of walk_let.
- THE TESTER's PATCHED RUN PRINTS THE ANSWERS OF THE TYPES LIBRARY (prints only; its controls say that the output
  is otherwise the same bytes). For the unit x1 the tester says that the lines shown agree with the answers that
  the model side's derivation needs; its table for the four units is to come.

## THE FIRST SEALS ON THE SECOND NAME (this part written at 2026-12-08 09:49:03 UTC)
- THE FIRST FOLDER OF MY SIDE IS SEALED ON THE SECOND NAME: lead/d17/tree-4/one-tree-2 (the four lemmas of "between"
  with the letters of the frozen pin, Invalid, the laws of the walk; SEAL.txt 1504c635...; 11 named Hypotheses, of
  which 2 are paid in the folder). I checked it before and after the seal: the sums, my own run of the compare
  script, and my own check that each compiled file of the architect that it loads is pinned by a seal.
- THE NUMBERS HAVE MY WORD "SEAL" (lead/d19/tree-4-numbers-1; my checks done). The step, the return and the frame
  follow, each after my check. walk_let waits for the plan reader's reading of its Hypotheses.
- THE THREE LAWS OF THE JOIN OF ONE USE ARE NOW PROVED OF THE MODEL WITH THE N-WAY JOIN, with no premise, in the
  text of draft 29 (B6, its seal 73). So the limit written above on the kept handler with one use is lifted for
  draft 29. Its port to draft 30 is B6's next work.
- DRAFT 30 OF THE TYPES CONTRACT IS SEALED AND REVIEWED (0 blocking). The model side moves onto it now, as from 28
  to 29. Then, with its law for "agree", the last theorem of the first class has no premise on it. Then the steps
  of %untag_imm and %tag_imm, with the range left out by name.
- THE ARCHITECT HAS 33 SEALS ON THE SECOND NAME AND ITS FOLDER M1 OF THE TERMS (one-tree-4/terms-2). My writers
  make one move onto M1 after the seals in hand. The reading over the tree's own terms comes by a bridge, form by
  form; a term of a form that the bridge has not has no reading. I seal no walk theorem over the bridge before
  the forms of the first class are among its forms.
- THE FLOW READER READ THE TENTH CANDIDATE OF CLASS (b) NUMBER 2: no statement of the 11 changed places is false
  (lead/d15/CLASS-B-NUMBER-2-FLOW-CONJUNCTS-READ-2.txt). Class (b) number 2 and class (c) number 2 freeze after
  the fourth candidate of class (c) number 2 (comments only), which the skeleton writer makes next.
- THE TESTER's SECOND RUN (tmp/X5/rearr/shape/typed-run/for-the-lead-2): 94 rows for five units, none differs. The
  parameter of each handler gets the type that its binder gives, and the unit x7 is among the five.
- THE FRAME HAS THREE NAMED DIFFERENCES AGAINST THE SIXTH PIN: D1 (the width of the meaning is 64), D2 (the first
  environment is a variable under "exists"), D3 (each variable of another unit has its data in the tables at the
  start). A reading of how a real run meets D3 is ordered; a note beside lead/d19/sealed-4 follows it.
- MY CONDITIONS FOR A SEAL OVER THE ARCHITECT's BRIDGE (written at 2026-12-08 09:50:17 UTC; the second and the third are the
  orchestrator's ruling). (1) The sealed page of the bridge lists its forms, and the forms of the first class are
  among them: Invalid, a Let of a simple and of a primitive of the class, the Apply_cont of the return. (2) In
  every theorem of mine that is shown as a result about the compiler, the translator of each leaf form is ONE NAMED
  DEFINITION FIXED IN THE STATEMENT, not a parameter and not a Hypothesis. (3) Each translator has a test by runs
  with controls, in the form of the test of the reading of terms against the tool (0 differing), before a theorem
  over it is called a result. The laws of the bridge themselves hold for every translator; that is the writer's
  choice, and it stands for those laws only.

## FIVE SEALS ON THE SECOND NAME, AND CLASS (c) NUMBER 2 IS FROZEN (this part written at 2026-12-08 10:14:58 UTC)
- FIVE FOLDERS OF MY SIDE ARE SEALED ON THE SECOND NAME, each checked by me before and after its seal: the first
  real lemmas (lead/d17/tree-4/one-tree-2), the numbers (lead/d19/tree-4-numbers-1), the step of a simple
  (lead/d19/tree-4-step-1), the return (lead/d19/tree-4-return-1) and the frame (lead/d19/tree-4-frame-1, SEAL.txt
  53f3d8d3...). The frame proves run_frame over the text of Simplify.run. Its statement is the frozen pin's but
  for D1, D2 and D3, by my own run of the compare script.
- THE FRAME STANDS UNDER 27 NAMED HYPOTHESES: 2 are paid in the folder by the architect's sealed folds, and 25 are
  left (sixteen reads of a flag, five of the types side, two of the loader, two that wait for a definition). NO
  READER HAS READ THE 27 YET: the plan reader reads them now, and a Hypothesis that it finds false makes a
  successor.
- HOW A REAL RUN MEETS D3 IS WRITTEN: the note lead/d19/sealed-4.NOTE-1.txt (01207be0...), from the sealed reading
  of the reader of class (c) (lead/d14/FRAME-VARIABLES-OF-OTHER-UNITS-1.NOTE.txt, 34b8663a...; a reading, not a
  proof). The table can hold variables of earlier units of the same process; each one that it holds has its data;
  the run adds none and is given none. The premise stays a premise.
- walk_let: THE PLAN READER's READING OF ITS 24 HYPOTHESES IS SEALED WITH NO FALSE (lead/d18/plan-reader/let-hyp/).
  The writer makes the page; then my check and the seal.
- CLASS (c) NUMBER 2 IS FROZEN at its fifth candidate (lead/d10/c2, SUMS-C-2-FROZEN.txt 1deacb88...). Its page is
  CLASS-C-SKELETON-2.md in this folder. With the comments out it is the third candidate, which the reader read. It
  has no joint instance and no case was run. Class (b) number 2 pins onto it now; then I freeze class (b) number 2.
- THE MODEL SIDE IS ON DRAFT 30 OF THE TYPES CONTRACT. The start of a unit takes no premise on the imports now:
  it holds where the resolver answers nothing. Next: the relation with extra parameters over draft 30, then the
  steps of %untag_imm, the arm and %tag_imm, with the range left out by name.
- NUMBER 5 OF THE SKELETON IS A CANDIDATE (lead/d12/n5): the third conjunct of the state, D1, D2 and D3. Before
  its freeze: my diff of the statements, a reading against the compiler (the reader of class (c)), and the model
  side's word on an instance.
- THE MOVE ONTO THE ARCHITECT's M1 HAS BEGUN. The step of a simple compiles over M1 with its sentences unchanged,
  and M1's reading takes away the one premise that stood in front of it. MY RULING: the first theorem names ONE
  reader of a primitive, rp_1, at the bridge's instance T1, in the step, the Let, the return and the frame.
- THE BRIDGE HAS TWO FORMS TODAY: Invalid, and Apply_cont under one named premise (the architect's row 41). Its
  page says that a theorem over the form Apply_cont is not a result about the compiler until the cut of the tool
  gives the type. Switch and Let are in work.

## THE STEP, THE RETURN AND THE Let STAND OVER terms-3; THE LOADER RULING; THE GAP (this part written at 2026-12-08 11:11:53 UTC)
- THE BASE OF THE TERMS IS THE ARCHITECT's terms-3 (SEAL.txt eec3d150...), with edition 2 of its bridge to the
  tree's own terms (terms-tree-2, f4f288a5...). SEALED OVER IT, each checked by me before and after: the step of a
  simple (lead/d19/t3-step-1, SEAL.txt 7c4b3c05...: 9 of its 20 Hypotheses paid) and the return
  (lead/d19/t3-return-1, SEAL.txt 98d64d2d...: 28 of its 38 paid, under ONE named premise on the type of an
  Apply_cont; ten left). The frame over them (lead/d19/t3-frame-1) passed my checks and is being sealed.
- THE Let IS SEALED ON THE SECOND NAME: lead/d17/tree-4/one-tree-let-1 (SEAL.txt f97c1bd6...), walk_let_whole under
  24 named Hypotheses, read by the plan reader with no FALSE. Its successor over the bridge is in work
  (lead/d17/tree-4/over-the-bridge-2, a draft). MY FAULT, CORRECTED BEFORE A SEAL: I had ordered its letters at the
  translators that answer nothing, where an Apply_cont has no reading. Its lemmas are now over translators that
  are given, and ONE last file fixes them at the translator of the sealed return.
- THE GAP, AS I TOLD THE ORCHESTRATOR: THE STEP OF A SUM AND OF A COMPARISON HAS NO PROOF OVER THE TREE. The tree
  declares simplify_binary_primitive.ml with no text. In the sealed Let that step is a named Hypothesis. The tool
  has the file first in its order and needs four pieces for it.
- THE RULING ON THE LOADER. The loader of .cmx files has two mutable fields, so what they hold is a fact of a
  state. "The loader is quiet in the state" is a named part of the premise on the state, a predicate with three
  LAWS: (Q1) the fields hold the predefined entry and entries None only, and no code; (Q2) for every unit, a run
  of get_module_info that returns answers None, leaves the tables of the names, and keeps the predicate; (Q3) the
  resolver's write of an entry None keeps it. (Q2) and (Q3) are assumed, not proved. The notes: six of 10:46Z and
  FIRST-CLASS-SKELETON-3.NOTE-12.txt in this folder (6d3f88af...). In the sealed lemmas the Variable core_flags
  stands for the flags AND this part.
- THE SCOPE OF THE FIRST THEOREM, in the words of a build: no .cmx file of another unit is found, in a process
  where no unit before this one loaded one. The tester's runs are one process for each unit.
- BOTH CLASS SKELETONS ARE FROZEN AND THEIR PAGES ARE IN THIS FOLDER: class (c) number 2 (CLASS-C-SKELETON-2.md)
  and class (b) number 2 (CLASS-B-SKELETON-2.txt; lead/d13, SUMS-B-NUMBER2-FROZEN.txt 373ea467...).
- NUMBER 5 OF THE SKELETON: its third candidate was read against the compiler by the reader of class (c): NO
  STATEMENT IS FALSE. Its run_frame is the sealed frame's statement, letter for letter after the replacements of
  names (my own script). A fourth candidate, comments only, is ordered; then the model side's word; then I freeze.
- WHAT THE FIRST THEOREM STILL WAITS FOR: the Let over the bridge; the opening of a Let at the translator of the
  return (the architect's writer has its statement; one conjunct more on the declared renaming of an Apply_cont);
  the steps of a sum and of a comparison (the tool); the Hypotheses left (the types side, the reads of the flags,
  the loader); a test with controls of the translator against the tool; the model side's move to draft 31, then 32.

## THE FIRST THEOREM AT NOON: WHAT IS SEALED, THE PREMISES AND THEIR EVIDENCE, NUMBER 6, HAND TEXTS (this part written at 2026-12-08 12:30:18 UTC)
- SEALED SINCE THE LAST PART, each checked by me before and after: the frame (lead/d19/t3-frame-1, SEAL.txt
  c4db698d...: 27 Hypotheses, 2 paid, 25 left, and 2 premises) and the Let and Invalid over the bridge at the one
  translator of the return (lead/d17/tree-4/over-the-bridge-2, SEAL.txt 88e62248...: of the 24 Hypotheses of the Let
  11 are paid and 13 stay, with 5 named premises; Invalid has none). The page of that folder calls it a draft: it was
  written before the seal, and a note beside the folder says so (over-the-bridge-2.NOTE-1.txt 64d1f730...).
- THE PAGE FOR THE OWNER has the counts of every sealed lemma, made by a generator that checks each number:
  lead/audit/d20/STATE-OF-THE-FIRST-THEOREM-2.md (056ecb48...). An edition 3 comes when B4 has sealed its runs.
- NUMBER 5 OF THE SKELETON IS FROZEN (lead/d12/n5, SUMS-5-FROZEN.txt 6a876bfd...) AND ITS PAGE IS INSTALLED
  (lead/d12/n5-page/NUMBER-5-PAGE.md 612ecf10..., under SUMS-NUMBER-5-PAGE-1.txt 246e0134...). The letter
  Ty.first_slice stands for the whole guarded first class record of draft 32, 66 laws, and for resolves_nothing M (the
  orchestrator's ruling). The first section of the page says that the premise is larger than the proofs use.
- THE EVIDENCE FOR THE 66 LAWS, by B1's sealed table: a run for 32, a reading for 13, none for 21. A proof uses 27 of
  them: a run for 17, a reading for 4, none for 6. After the table B1 sealed a reading of each of the six: five are
  true by a reading, and law_admits_valid_statics is a law of the meaning only. B4 says that it ran the five with no
  failure; that is not sealed yet. The laws of the range (18) have a reading only. The sixteen laws of a run of the
  types library stay named Hypotheses; B1's sealed page says that each is covered by a reading; the tester's run that
  records the state at each call is under way.
- THE LOADER: MY THIRD NOTE IS INSTALLED (FIRST-CLASS-SKELETON-3.NOTE-13.txt in this folder, b9bdebb0...). (Q2) and
  (Q3) are laws of the whole premise on that part of the state, the flags AND the quiet loader; (Q4) is the law of
  the printers; no law speaks of a run of get_module_info that raises. The note names one caller of the function that
  catches such a raise; the reader of class (c) found a second (types/expand_head.ml 561-564). By its reading the
  first class reaches neither. A note beside the third note is owed when its note is sealed.
- THE MODEL's SIDE is sealed over draft 32 (lead/d16/second-class-32, lead/d16/model-over-contract-32), with Part 11:
  the steps of the Lets of %untag_imm and %tag_imm and four units. No run shows the calls of those two Lets yet; the
  plan reader read the compiler for them (no premise false; at bottom the compiler builds Invalid).
- THE CLASSES AFTER THE FIRST: class (b) number 3 is a candidate over the frozen number 5 (lead/b3); its writer
  makes class (c) number 3 (lead/c3); two readers read. MY RULING: over draft 32 the two letters Ty.first_slice and
  Tc.second_slice stand together for the whole guarded second class record (41 fields) and resolves_nothing M. B1
  sealed the evidence of the 40 other fields and warns that the law of the values of the join is stated for one plain
  use only.
- NUMBER 6, THE SKELETON OVER THE ONE TREE, IS RULED AND STARTED. It is not a change of paths: the terms, the types
  and the premise on the state change in nearly every statement. My rulings: Sections with the letters of the port;
  the reading is the port's definitions at edition 2 of the bridge; one letter for the flags and the loader; the
  premises by name over draft 32. Three steps: the statement only (a trial today); the layers as Hypotheses beside
  the sealed lemma that pays each; the proof over the model's side over the contract. THE PORT IS OVER DRAFT 29: the
  proof writer d814300b moves the step first, then the return and the frame, onto draft 32.
- HAND TEXTS (the owner's word of today: a proof does not wait for a cut). The step of a sum and of a comparison:
  d814300b, over the text of simplify_binary_primitive.ml of the tool's trial copy, beside the tree. The 17 readers
  of a flag and four small functions: a new writer (session 6e296426, lead/d21). A reviewer with the model that the
  orchestrator named reads each hand text against the OCaml line by line (session dff5dd86, lead/d22). A hand text
  pays a Hypothesis only in a successor of the sealed folder, compiled against it.
- THE OWNER's QUESTION ON ONE FILE WITH ONE RECURSIVE GROUP: the trial's first word is NO (lead/d17/group-trial-1).
  The tree already has the compiler's group of three; a group of seven is accepted by Rocq and is not the tree's
  functions at the same fuel; no Hypothesis goes away, because each one about a function that is passed is the step
  of the induction on the fuel. The page with the counts comes.
- FAULTS OF MY OWN WORDS FOUND TODAY, each with a note beside and no statement touched: the second note on the loader
  dropped the flags (closed by the third note); the page of 7 December said "inlining depth 0"
  (FIRST-THEOREM-STATEMENT-1.NOTE-1.txt in this folder, 4402c039...); the frozen comment on the words of acc_return
  is not exact for a type that is the head of null only (lead/d12/n5-page/NUMBER-5-PAGE.NOTE-1.txt c336fda6...).
- WHAT THE FIRST THEOREM STILL WAITS FOR: the join of the skeleton to the sealed lemmas (number 6); the join of the
  step to the walk; the step of a sum and of a comparison; the Hypotheses that are left, of which the readers of the
  flags are the first to be paid; a test with controls of the reading of terms against the tool; a run for each
  law that has a reading only.
