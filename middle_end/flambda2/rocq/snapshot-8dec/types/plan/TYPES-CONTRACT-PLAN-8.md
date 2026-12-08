# The types contract: number 8 of the plan

The planner, for the owner, 8 December. THIS PAGE STANDS ALONE: it
says where the types part is at 11:27 UTC, a time that a command
printed. It takes the place of number 7, of its page of five
corrections and of its note 2; they and number 6 are the history.
A reviewer checked number 6 against its sources, and sections 7 and
10 of number 7 (section 11). This page has every mend of those two
checks. Nothing has landed. Nothing is pushed. No reviewer has read
this page itself.

Marks: (C) counted by a command of mine; (R) read by me; (L) another
member's result, whose seal I checked and whose page I read whole;
(N) not checked. "T" is the team's scratch folder; the paths of
section 12 are under it.

## 1. In short

1. NO THEOREM OF THE TEAM IS ABOUT THE COMPILER AT ITS DEFAULT
   FLAGS. The first theorem names the n-way join by flags. The
   default is the binary join, which no model transcribes.
2. THE CONTRACT IS AT DRAFT 32, sealed and reviewed, with a witness.
   Nothing blocks. NEW: six of its laws now have the premise that
   the loader of other units is quiet (section 3). The Simplify
   side seals its move on draft 32.
3. THE RANGE OF THE NUMBERS NOW CROSSES `let u = %untag_imm o`. It
   did not when number 7 was sealed (section 4).
4. THE MODEL WITH THE N-WAY JOIN INSIDE THE MEET has 66 of the 66
   laws of the first class and 102 of the 104 laws of the second
   class of draft 30. That is a proof of a model, in a domain; it
   is not a proof of the compiler (section 2).
5. SECTION 7 LISTS THE KNOWN FAILURES OF THE COMPILER AND THEIR
   MENDS. NEW: with types loaded from another unit, an ordinary
   compile breaks an invariant of the aliases that the compiler's
   own heavy check asserts. It is upstream's too.
6. ONE HEAD PASSES EVERY PROGRAM CHECK THAT WAS RUN: the guarded
   head `cd4ff0e6dd`. Its guard is ours and is no proof (section 7).
7. THE BINARY JOIN, THE DEFAULT, MAKES WRONG CODE at plain `-O3`,
   upstream too. The mend is one file. Its open point is measured,
   and stays open (section 8).
8. THE LAW OF THE JOIN OF SEVERAL USES is stated and not proved.
   Work on it is stopped until you answer decision 10.
9. TEN DECISIONS ARE FOR YOU (section 10).

## 2. What the theorems are about, and what not to conclude

- THE COMPILER (C, an earlier diff of mine). The readings are of
  `98737d9332`: the stable tip `d61b54f41d` and six files of the
  types library.
- THE FLAGS (R: the comment in the lead's `First_theorem.v`, from
  line 191). The first theorem names the n-way join, and has join
  points and CSE off.
- THE DEFAULT (L: `b6/DEFAULT-FLAGS-1.md`). At the stable tip the
  default is the binary join, with the meet of `meet_and_join.ml`
  and the join of `join_levels_old.ml`. The model transcribes
  neither. No record of the contract is proved of the compiler at
  its default flags.
- THE CONTRACT IS A LIST OF LAWS. A witness is a library that has
  them, proved in Rocq. The model's library is a witness. The
  compiler's library is NOT proved to be one: for it the laws rest
  on readings and on runs.
- THREE PREMISES THAT A CLIENT MUST DECLARE:
  1. The loader of other units answers no type ("a quiet loader").
     This is false of ordinary compilation against other units.
  2. At an alias equation, one of the two sides is held equal to
     no variable of another unit. `law_untyped_alone` pays this
     for a variable that has no type yet; for another name no law
     pays it.
  3. The run starts at the witness's width.

WHAT NOT TO CONCLUDE from this page (the reviewer's list, N2):

- A closed proof of the model is not a proof of the compiler's
  text, of its port, or that the two agree.
- A theorem for the first class, or for a join of one use, does
  not mend the n-way meet outside its domain. It is not about a
  join of two uses.
- The model has no loader and no other unit. It is no evidence
  for a law whose premise is about them.
- The model with the mended meet inside does not prove the patched
  compiler sound. The check that #8191 adds is not in the model.
- Generated inputs and programs that pass do not prove a condition
  sufficient. They do not show that Simplify cannot reach an input
  that was made by hand.
- A sealed page with sums that match says which files were
  checked. It does not make a reading true. A computation is no
  proof of a premise that it did not test.
- A law about a call that returns is not a law that the call
  returns.
- Bounds are not the machine form of a number.

## 3. The contract: draft 32

- WHAT IT IS (C: `draft32/SUMS-draft32.txt`, 33 lines, all OK; my
  diff against draft 31 with the comments taken out: 0 lines out,
  84 in). 161 laws. The model is a witness: its three audit logs
  have "Closed under the global context" 451, 77 and 47 times, and
  no "Axioms:" (C).
- WHAT CHANGED SINCE DRAFT 24, the draft of number 5:
  - 25: the first environment with its width named.
  - 26: a premise in `law_find_kind`; a premise in one rule.
  - 27: a premise in `law_alias_made`.
  - 28: a premise in `law_create_at`; `law_untyped_alone`.
  - 29: the look-up law for a variable that the environment
    stores; a record of six laws for the loader.
  - 30: three functions and ten laws, for `let u = %untag_imm o`,
    `%tag_imm` and an arm of a Switch on `u`. One of the ten is
    `law_agree_quiet`: where the loader answers no type, the
    premise `agree` asks nothing of the static environment. It
    gives no variable a value. It rests on a reading.
  - 31: two laws of the range, for the two Lets (section 4).
  - 32: THE GUARDED RECORDS (below).
- THE REVIEWS (R, each read whole; readings, no build). Drafts 25
  to 27: one law false of the compiler, mended in draft 28. Drafts
  28 to 32: nothing that blocks. Two points of wording on draft 32
  are in a sealed page beside it (`draft32-correction-1`).
- A WARNING THAT STANDS. THE WITNESS DOES NOT TEST THE PREMISES ON
  THE LOADER. The model has no loader and no other unit, so it
  proves each such law without its premise.

DRAFT 32: SIX LAWS GET THE PREMISE OF A QUIET LOADER.

- THE FINDING (L: `b4/RUNS-FOR-B1-GROUP-1.md`; B1's reading,
  `alias-of-two-imported-1`). Six laws say "the environment that
  the call answers has the invariant". Where the loader answers an
  environment of one other unit that holds two variables, an alias
  equation between the two gives an answer that breaks one
  condition of the invariant: the order of the canonical element.
  B4 ran it: 24 of 28 calls on real `.cmx` files make such an
  alias, and the compiler's own check of the aliases, run on the
  answer, fails in 26 of 26.
- FIVE OF THE SIX ARE FALSE OF THE COMPILER THERE: the equation by
  B4's run; the meet, the extension and the two relations by a
  reading (B4 runs them now). The sixth, the law of the join, is
  NOT SHOWN TO HOLD there: the join was not read line by line. No
  input is known against it.
- THE MEND (choice 277). Every statement of draft 31 is kept. Six
  new laws say "the loader is quiet, then the old law". Four new
  records hold them: THE GUARDED RECORDS ARE THE CONTRACT. A bridge
  lemma gives each old record from its guarded record and the
  premise, so a client with a quiet loader changes one line.
- THE RULE FOR A CLIENT. A theorem that is shown as a result about
  the compiler takes the guarded record, and "the loader is quiet"
  as a premise with its own name. A theorem over an old record
  alone is no result about the compiler.
- THE FIRST THEOREM TAKES A QUIET LOADER, so what it says does not
  change. To show that a run of the compiler has a quiet loader is
  a duty of the client; the draft does not pay it.
- THE REVIEW (R: 103 lines, sha256 04dc7622). Every old statement
  is unchanged; the guarded records differ from the old in the six
  laws only; it found no other law refuted on B4's input.

OTHER LAWS THAT THE COMPILER DOES NOT KEEP AS FIRST WRITTEN. Each
has a premise; none is a fault of the compiler.

1. `law_create_at`: the compiler makes a first environment at any
   width; a witness is of one width.
2. `law_alias_made`: for two variables of ONE other unit, where
   the loader has no environment for that unit, the compiler drops
   the alias (L: B4, by a run).
3. `law_find_kind`: where the loader answers a type for a name of
   another unit, the look-up does not compare kinds. B4 ran it: a
   loaded name is found at another kind too.

ALSO FALSE OF THE COMPILER, and never a law (L:
`frame-three-items-1`): "a first environment knows no variable".
The compiler answers "known" for every variable of another unit.
The lead's invariant speaks of the variables stored.

## 4. The Let of `%untag_imm`, and the range

- WHY (L: the tester's `tmp/X5/rearr/shape/units-w2/`, its sums
  file OK (C); the head of its page read). The tester wrote four
  small units by hand with a Switch and one handler. In three of
  the four the Switch is on a variable `u` that a Let
  `u = %untag_imm o` defines. Draft 29 had no word for that Let.
- WHAT THE COMPILER DOES (L: `untag-imm-read-1`, a reading). It
  defines `u`, makes a type that says "the tagged immediate of `u`"
  (the shape), and meets the type of `o` with the shape. In a plain
  environment with a mild other type, the call makes no variable
  and does not mark the environment as bottom.
- NO NEW DOMAIN (L: `b2/UNTAG-IMM-DOMAIN-1.md`). B2S widened one
  clause of "flat"; its nine files of the domain compile with no
  proof changed. The environment after the Let is plain.
- THE SAME CALLS ON THE COMPILER (L:
  `b3/UNTAG-IMM-ON-THE-COMPILER-1.md`; the installed stable tip,
  the n-way join). In 26,576 calls and 88 arms no variable is
  defined. In ten joins of one use NO NEW VARIABLE IS MADE: nine
  answers define the `u` of the use, and one has no `u`.
- THE RANGE OF THE NUMBERS CROSSES THE LET NOW. When number 7 was
  sealed it did not: the model's witness of the range listed five
  forms of stored types, and the shape was none.
  - B2S widened the witness by one form, in three pieces: 1301
    lines new (L: its seals 34 to 37). The 22 theorems of the
    witness keep their statements. B1 ported each piece to the
    tip's copy of the model; each compiled at the first try.
  - Draft 31 has two laws of the range for the two Lets.
  - An example crosses the two Lets and an arm of the Switch with
    the range, by the laws as stated, and runs on the witness (L:
    `range-untag-example-1`).
- ITS LIMITS (L: the page of draft 31; its review).
  - The law of `%tag_imm` is for the alias type of a simple in
    range only. For every type in range it is false of the
    witness; a compiled check in the draft shows that.
  - The witness stays narrow: a block or a boxed number is not one
    of its forms.
  - For the compiler the two laws rest on a reading.
  - A client needs two laws beside the first class and the first
    record of the range: the range law of the meet, and the law of
    the type of one naked immediate. The range of the constant of
    an arm comes from the client.
- THE LEAD'S SIDE may now state the untag Let, the selected arm
  and the tag Let with the range (the reviews of drafts 31 and
  32). Those steps are not sealed yet.

## 5. The model with the n-way join inside the meet

- THE FIRST CLASS: 66 OF 66 laws of draft 30, with the wide "flat"
  (L: `b6/PORT-DRAFT-30-1.md`; C: its audits closed, no axiom).
  With the older "flat" the shape is not flat, so the record of
  draft 30 is on the wide definition only. Every call of the
  lead's first class is in the domain, in two ways (L: B2S's seal
  31; reviewed, nothing that blocks).
- THE SECOND CLASS: 102 OF 104. B6 proved the join of ONE plain
  use (L: `b6/JOIN-OF-ONE-USE-2.md`; 746 lines). The three laws of
  the join of one use follow; the lead's proofs use them today.
- NOT PROVED: `law_alias_made` and `law_call_keeps_equal`. Neither
  is shown false. IN WORK: B2S proves them; 500 to 600 lines by
  its guess. A theorem that takes the whole record of the second
  class cannot be paid by the n-way model without them.
- "NO PREMISE" means that the record is proved with no premise
  more. The laws keep the premises of their statements.
- LIMITS. One use. The fork and the use are plain; a relation in
  the use makes it not plain. The laws are those of draft 30; the
  port to draft 32 is in work. The meaning is B2S's. The choices
  of the meet do not define a known variable again; on the stable
  tip and on candidate (i) no generated input does (L: B4).

## 6. Readings for the lead's frame

B1 sealed each; readings at `98737d9332`; nothing proved or run.
They take as given the n-way meet with the strategy Dfs, and
identity coercions.

- THE CALLS OF THE TYPES LIBRARY on the path of the first class
  make no variable, symbol, code id or continuation. They write
  one table: the table of constants. Simplify's own code on that
  path makes identifiers; that is outside the reading.
- The code age relation is empty on that path.
- In an environment that is not marked and stores no bottom type,
  the lead's three forms and the meet at the use do not mark the
  environment as bottom. A fourth form can; Simplify drops that
  environment.
- No law of draft 29 is false of the compiler in a marked
  environment. The condition that one law needs (no stored type is
  bottom) is in the words of draft 30.
- The lead's frame takes "the width of the witness is 64 bits" as
  a premise (L: the lead's message).

## 7. The compiler: the known failures and their mends

This is a list of failures. It is not a count of causes.

| Failure | Shows with | Mend |
|---|---|---|
| A. The n-way meet carries a fact too far | n-way join | candidate (i) |
| B. Upstream's #8191 is not in our branch | n-way join | #8191 |
| C. Upstream's #8245 is not in our branch | n-way join | #8245 |
| D. #8191 alone: wrong code, no message | n-way join | a guard, ours |
| E. #8191 with candidate (i): "Invalid code" | n-way join | the guard |
| F. The binary join gives a type again | plain `-O3` | one file |
| G. Fatal errors with result types | one flag | none |
| H. The heavy check of the aliases stops | a debug flag | none |

The n-way join is not the default. A, D and E are of one family:
a fact that holds where a variable has a value is used on a path
where it has none. F and H show at the default join too.

- A. Candidate (i), head `7809934fbc`, is right on the ten wrong
  programs. On it no law of the values with no domain fails in
  7,942,509 generated inputs; on the tip the control fails (L:
  B4's round 3).
- B. On the tip, upstream's test of #8191 prints a wrong number
  with the n-way join (R: the orchestrator's notes of its runs).
  C is another change of upstream: extra parameters that are not
  bound.
- D, NEW (R: `compiler-fixes/root/UPSTREAM-8191-ALONE-1.md`, the
  writer's page, read whole at sha256 d51c77bf; it has one section
  more now, read, sha256 888518d1; no sums file). THE
  CLEAN UPSTREAM BASE WITH #8191 compiles a program of 64 lines
  wrong: it prints 5 where 4 is right, with status 0 and no
  message. The base with no patch, built the same way, is right.
  #8245 does not mend it. The outcome depends on the NAME OF THE
  FILE: wrong under 18 names of 20 (R: the tester's page). B3 found why:
  the meet adds the equations of an extension in an order that a
  hash of the unit's name decides, and the orders do not give one
  answer (L: `b3/NAME-ORDER-8191-1.md`, read whole). The compilers
  are boot compilers. Not known: whether a later upstream has it.
  ON REAL CODE (L: B3's seals 39 to 41): 1136 units of the
  compiler, from upstream's sources, with the n-way join named,
  by the base with #8191 and by the same with the guard. 1095
  objects are the same bytes. 35 differ in bytes and have the same
  normalised instruction text. 6 differ in instructions. NO UNIT
  WITH WRONG CODE WAS FOUND IN THIS RUN. In the 6, each difference
  of the final terms has the same words on its two sides in
  another order; that each is one order of parameters was not
  proved. #8191 recovers 3,262 relations that the guard refuses,
  in 328 units. B3 judged 16 of the types that change after them,
  by reading: no false one. That is one reading, not a proof.
- E. The same step, where candidate (i) is in: no case is left
  and the code after the join is made invalid.
- G (L: `b3/FATAL-WITH-RESULT-TYPES-1.md`, its head read). One
  shape gives two fatal errors, on the upstream base and on the
  tip. The cause was not read. It is not looked at further.
- H, NEW (L: `b4/HEAVY-CHECK-ALIAS-ONE-UNIT-B4-1.md`, B4's page in
  the form for upstream). Two files, of 5 lines and 1 line: the
  second matches on a variant value of the first. With `-O3
  -dflambda-heavy-invariants` its compile stops: "Canonical
  element ... is not earlier than all of its aliases". It stops on
  the upstream base, on the stable tip and on the guarded head.
  WITHOUT THE FLAG the status is 0. The cause is that of section
  3: two variables of one loaded unit are made aliases, and every
  variable of a loaded unit has the same binding time. NOT KNOWN:
  whether any program is compiled wrong without the flag. B3
  tried 40 programs on this shape at plain `-O3`: each prints what
  the bytecode prints (L: `b3/ALIAS-OTHER-UNIT-PROGRAMS-1.md`). It
  compared outputs only.
- IN THE MODEL (L: `b6/INVERSE-RELATION-SHAPE-1.md`; by
  computation). With the rule of #8191 the model has the bottom of
  E with every join, and in one form of the input a false fact
  with no bottom. With the guard's test the answer holds. LIMIT:
  the check that #8191 adds is not in the model.

THE GUARD (R: `compiler-fixes/CANDIDATE-ALL-GUARDED-ON-TIP-1.md`,
the writer's page, sha256 182b6760, read whole in its first form
and lines 96 to 131 in this one). 17 lines added and 3 taken out,
in one file. The join recovers a relation only for a name that all
the joined uses have, as before #8191. It keeps the check that
#8191 makes of each relation, and upstream's test of #8191 still
passes. It gives up the relations that #8191 newly recovers for a
name that only some of the joined uses have. It is ours, not
upstream's.

- ITS LIMITS. IT IS NO PROOF that a name that passes has a value.
  The reviewer of the types part found nothing that blocks it, and
  names two limits; neither is shown reachable from Simplify. (a)
  A type for the name in every joined use does not say that the
  name has a value at run time; and the part of #8191's check for
  a known tag takes it that a known shape has already used up its
  extensions, which the guard does not establish. (b) With no
  relation at all, the
  join's replay of an equation can meet the type of such a name
  with itself: the open point of section 8.
- ITS COST (R: the same page; the writer's run). Of 1154 units,
  compiled with the n-way join named, 38 objects differ between
  the head with no guard and the guarded head; all 38 have the
  same instructions. That is against the head with no guard, not
  against the tip.

THREE HEADS (R: the keeper's and the writer's pages):

| Head | What is in it | Wrong in the checks run |
|---|---|---|
| `9b1698b80b` | A, B, C and F mended; no guard | E |
| `d8ebcad634` | A and F mended | B |
| `cd4ff0e6dd` | A, B, C and F mended; the guard | none found |

"Wrong" is of the program checks that were run. NO HEAD MENDS G OR
H; the heavy check of H stops on the guarded head too.

- THE GUARDED HEAD, WHAT WAS RUN. The writer: a build from
  nothing; the tests of the two flambda folders, 275 passed. The
  keeper: its own build; the whole testsuite twice. The first run
  had 1 failure; the keeper's reading is that the cause was
  timing. The second, on a quiet machine, had 2813 passed and 0
  failed.
- B3'S PROGRAMS (L: `b3/THE-MENDS-TOGETHER-1.md`, `-3.md`). 72
  programs under their sets of flags: 509 rows. On the tip 110 of
  the 509 are wrong; on the guarded head 0. The tester's program
  of failure E under 7 sets is right on both: with it, 516 rows.

## 8. The binary join: the failure, the mend, its cost

- THE FAILURE. A program at plain `-O3` takes a wrong arm of a
  match with no message. 13 small programs show it (L: B3).
  Upstream at `4280b7f2a0` has it too.
- THE CAUSE (R: the writer's page). A join gives a variable that
  only one use defines a type by cases. A later join gives that
  variable an equation again, because one use has one. The meet
  that adds it adds facts that hold only where the variable has a
  value.
- THE MEND, head `98abbfab05`: one file of the join, and five
  tests. A variable of the fork gets an equation only if EVERY use
  has one. A rule in the meet does not close the failure. A
  narrower mend, by a record of the variables that a join kept
  with no value, is not sound: three programs are wrong with it
  (L: B3).
- ITS COST (L: B3). Of the compiler's 1155 units at plain `-O3`,
  1003 objects are the same bytes. 139 differ in bytes and have
  the same instruction text once names, immediates and offsets
  are taken out. 13 HAVE INSTRUCTIONS THAT DIFFER. 5 of the 13
  lose facts that B3 calls true (`mode`, `typemode`, their two
  copies, `Owee_object`); the rest lose dead code or change form.
  RUN TIME IS NOT MEASURED. With the guarded head the same 13
  differ, with the same code.
- DOES REAL CODE DEPEND ON THE FALSE FACTS? (L: B3.) With a test
  switch that takes away the facts that it tracks, 153 units of
  the compiler and 79 of the standard library have the same
  object, byte for byte. THE SWITCH DOES NOT TRACK EVERY ROUTE: it
  misses an alias, and a variable that comes through the result
  type of a function. So this is one measured comparison, not a
  proof that no unit depends on the failure.
- THE OPEN POINT (the review of the mend, S1). AN EQUATION IN
  EVERY USE IS NOT A PROOF THAT THE VARIABLE HAS A VALUE IN EVERY
  USE. It is measured now (L: `b4/LAWS-AS-TESTS-4.md`). "The pair"
  is the premise: each variable of the fork that a use equates has
  a value in the world of that use.
  - In the tested family, with the pair, the mended join has 0
    failures in 1,095,115 inputs. The tip has 22,407.
  - An input MADE BY HAND, outside the pair, breaks the mended
    join, and the n-way join too. B4 found no way to make such a
    use by true equations.
  - Of 13,307 generated inputs outside the pair, 22 break the
    mended join. The n-way join has such failures too.
  - SO: no failure was found in the tested family where the pair
    holds. Whether Simplify always gives such uses is open. That
    is a result of tests; it is no theorem of the compiler.
- LIMITS OF B4'S ROUND. The family is small. The controls and the
  heavy runs of the last form of its generator are not in the
  seal. The third form of the generator counted inputs wrongly;
  the sealed counts are of the fourth form.

## 9. The law of the join of several uses

- The law that I asked for first is false in the model (L: B2S).
  B2S's law takes the pair of section 8 as its premise at each
  use.
- THE STATEMENT COMPILES against the Spec. The model's theorem
  behind it rests on no statement that is not proved (L: B2S's
  seal 38), under premises that need two more laws. The
  first of the two fails on one computed input; its premises on
  kinds were checked there by reading only (L: `b6/LAW-ONE-1.md`).
- A CLIENT CANNOT USE IT YET: one premise at the use is of the
  aliases that a meet writes, and no law carries it along a
  client's calls. To give that is a large walk, not begun.
- THE JOIN OF ONE PLAIN USE DOES NOT WAIT FOR THIS: it is proved
  (section 5).
- THE ORCHESTRATOR RULED that the work on several uses stops
  here, until you answer decision 10 or the Simplify side reaches
  a join point of two uses.

## 10. For the owner: ten decisions

Each has its alternatives. Where I have advice, it is marked.

1. WHICH COMPILER PACKAGE MAY LAND? (a) Keep the tip: A, B, C and
   F are not mended. (b) Candidate (i) and the binary mend, head
   `d8ebcad634`: B and C are not mended. (c) The guarded head
   `cd4ff0e6dd`: A to F are mended as far as the runs of section
   7 show; it carries a guard of ours on upstream's #8191, to be
   judged again when the base has #8191. The head with no guard
   is not an option: E. No head mends G or H. The command for each
   is in the compiler side's pages.
2. WHAT IS OFFERED UPSTREAM? (a) The programs only: F, D and H
   each have a small one. (b) Also the binary mend and the guard,
   with their open points named. (c) Wait. To report and to land
   are two decisions. MY ADVICE: (a) now for the three; (b) for
   the binary mend.
3. WHICH COMPILER IS THE FIRST THEOREM FOR? (a) The n-way flags,
   as now. (b) Also the default: a transcription of the binary
   meet and join into the model, and their proofs; the size is not
   known. MY ADVICE, and the orchestrator's: (a) for now.
4. THE BOUNDS OF THE NUMBERS. (a) An invariant with laws, as now;
   the witness grows one form at a time (section 4). (b) A fact
   of the type of a constant; that changes the core model, the
   terms and the port, and its size is not counted.
5. THE MACHINE FORM OF A NUMBER (31, 32 or 63 bits). The bounds do
   not give it. (a) A named premise of the port, as now. (b) Laws
   of its own in the contract. (c) Types of constants that hold
   the width.
6. IS A QUIET LOADER ENOUGH FOR THE FIRST THEOREM? (a) Yes: the
   theorem is for a compile whose loader gives no type
   information from `.cmx` files. That shuts out ordinary
   compilation against other units. (b) No: the contract gets
   words for loaded types. What (b) would need, as far as it is
   known:
   - a narrower premise than a quiet loader for the six laws of
     section 3; with loaded types the compiler itself does not
     keep the invariant that they speak of (failure H);
   - the join read line by line: its law is guarded because it
     was not read;
   - `law_find_fits` settled for a loader that answers types; B4's
     run of it on the standard library found no failure;
   - B1's two tables (L: `resolver-laws-1`, 83 laws; `-2`, 57
     laws; `loaded-types-1`): in the first, four laws have a
     premise for the loader, eight more are guarded by one of
     them, and three rest on a fact of the loaded types. "A loaded
     type is well formed" does not make it flat.
   No size is known for (b).
7. THE STATE: WHEN DOES THE TYPES LIBRARY GET A TEXT IN THE PORT?
   (a) Named bridges for now, on B1's readings. The port's sealed
   step and return have 21 Hypotheses left; 11 are laws of a run
   of a function of the types library that the tree declares with
   no text (L, the lead, by B1's message; its table is not
   sealed). The lead asks for ONE RECORD of those laws, so that
   the first theorem takes one named premise; B1 reads for it now.
   (b) A transcription of the operations that the next class
   uses. No size is known for (b).
8. LAWS ABOUT "A CALL THAT RETURNS". (a) Keep them: every draft is
   written so. (b) Add duties of return and of exceptions. With
   (a) nothing says that every input returns.
9. SUBKINDS OF A BINDER, AND ARRAYS, in the model. They are two
   gaps. (a) Neither now. (b) Subkinds. (c) Arrays. (d) Both.
10. THE LAW OF THE JOIN OF SEVERAL USES (section 9). (a) Go on now
    with its invariants and proofs. (b) Wait until a client with
    two uses needs it. The orchestrator ruled (b) until you answer.

## 11. The two fact checks, and my faults

- THE CHECK OF NUMBER 6 AND ITS ADDENDA (R:
  `REVIEW-TYPES-PLAN-6-FOR-THE-OWNER.md`, 210 lines, read whole,
  sha256 5175d836). 11 claims wrong or out of date, 5 to mend, 3
  notes. Each was a fault of my pages. Number 7 had the mends;
  this page keeps them. The ones that matter most:
  - the list of failures lacked #8191 alone, and counted "four
    faults" where a list is right (section 7);
  - "no unit depends on the fault" was more than B3's switch
    shows; "139 differ only in numbers inside names" was more than
    B3's comparison shows (section 8);
  - "the mend is right where..." was no theorem (section 8);
  - the alias premise and the loader sentence were too wide
    (section 2, decision 6).
- THE CHECK OF SECTIONS 7 AND 10 OF NUMBER 7 (R:
  `REVIEW-TYPES-PLAN-7-SECTIONS-7-10.md`, 24 lines, read whole,
  sha256 244c09bd). Five places said more than their sources. The
  worst was mine and new: "#8191 with no guard changes no code by
  a fact". This page has the five mends: failure D on real code;
  what the guard keeps; the guard's limit (a); the table of
  heads; decision 6.
- NOT CHECKED BY A REVIEWER: this page; sections 1 to 6, 9, 11 and
  12 of number 7, and most of its section 8.
- Two faults of form, mine: addendum 4 of number 6 has no time in
  its line 6 (an erratum is sealed beside it); one entry of mine in
  the choices file was first written with lines over 80 columns.

## 12. Files and checks

| What | Sums file | sha256 |
|---|---|---|
| Draft 32 | `draft32/SUMS-draft32.txt` | 0741aa7b |
| Its two corrections of words | `SUMS-draft32-correction-1.txt` | 5d418f0a |
| Draft 31 | `draft31/SUMS-draft31.txt` | f8b8cefe |
| Two imported variables | `SUMS-alias-of-two-imported-1.txt` | 1e3b3aa0 |
| The example of the two Lets | `SUMS-range-untag-example-1.txt` | c0ce9640 |
| The wide range file on the tip | `SUMS-range-wide-tip-c-1.txt` | 629d10dd |
| The Let, read | `SUMS-untag-imm-read-1.txt` | dffff5a4 |
| The lead's frame, three items | `SUMS-frame-three-items-1.txt` | 1229e8a2 |
| The loader, second table | `SUMS-resolver-laws-2.txt` | 3b67751d |
| Loaded types | `SUMS-loaded-types-1.txt` | e9e37db6 |
| The domain of the first class | `b2/SUMS-B2S-31.txt` | d8969703 |
| The wide "flat" | `b2/SUMS-B2S-32.txt` | ed042a93 |
| The range: pieces; table | `b2/SUMS-B2S-34.txt` to `-37.txt` | 1f16250f |
| The law of the join, pages 3, 4 | `b2/SUMS-B2S-30.txt`, `-38.txt` | da9131b1 |
| The shape on the compiler | `b3/SUMS-B3-38.txt` | fd656953 |
| The mends together | `b3/SUMS-B3-33.txt` to `-36.txt` | 0d9c5ecb |
| The name of the file | `b3/SUMS-B3-37.txt` | cd96123e |
| #8191 on real code | `b3/SUMS-B3-39.txt` to `-41.txt` | 3b71816a |
| 40 programs on the shape of H | `b3/SUMS-B3-42.txt` | 04b1d8aa |
| Real code, pages 4 to 6 | `b3/SUMS-B3-28.txt` to `-31.txt` | d86752b9 |
| The laws as tests, round 3 | `b4/SUMS-3.txt` | 1fce9606 |
| The laws as tests, round 4 | `b4/SUMS-4.txt` | 2f20a1db |
| B1's runs, group 1; failure H | `b4/SUMS-B1-1.txt` | 6c0d35b8 |
| One computed input | `b6/SUMS-B6-67.txt` | 1b4593dd |
| #8191 in the model | `b6/SUMS-B6-69.txt` | 5fd00fab |
| The default flags | `b6/SUMS-B6-71.txt` | ac646534 |
| The join of one use | `b6/SUMS-B6-73.txt` | 0b72fdf5 |
| The witnesses on draft 30 | `b6/SUMS-B6-74.txt` | f2bc9458 |
| Number 7, corrections, note 2 | `SUMS-7.txt`, `-NOTE-2.txt` | cd1489ac |

The drafts and B1's notes are under `T/tmp/PLAN/rearr/types-contract/`,
each note in the folder of its name; `b2/` to `b6/` are under
`T/overnight-8dec/stream-b/`. The sum is of the sums file, its first
8; where a row names more than one, of the last. I ran
`sha256sum -c` on each of the 43 (C, 11:26 UTC): no line
that is not OK.

The reviews have no sums file; they are in
`T/tmp/R6/types-contract-review/`. The compiler side's pages are
in `T/compiler-fixes/`; `INDEX.for-the-human.md` there is its page
for you. Number 5, sections 5 and 8, has the detail of decisions
4, 5 and 7.

The choices made without the owner:
`T/overnight-8dec/STREAM-B-CHOICES.md`, to number 283 (C). My
record of the night: `T/tmp/NL/work/typesRelabel/README-alias-step.txt`.
