# Simplify against the model: a record of how the proofs came about

This page keeps the record of how the files of this folder came about, and the
counts and the tests from outside the tree that `README.md` told, which the
pages and the comments that describe the tree as it is leave out. The passages
of the first part stood in `README.md`; they are here word for word, each under
the heading of the section in which it stood, with a line that says where in
the section. The second part is the history that the comments of the .v files
told.

## The passages that stood in README.md

### The port of Simplify against the model

Where it stood: COUNTS MADE AGAIN.

COUNTS MADE AGAIN. The counts explicitly attributed here to checker version 21,
in a table of reach outside this tree or its separate reification measures, are
reported with matching values by recorded runs of checker versions 20 and 21.
This concerns the selected counts matched to those records; it does not say
that every count in these files was made again.

Where it stood: The reported settings are 1021 .fl units.

The reported settings are 1021 .fl units under middle_end/flambda2/tests, of
which 975 are simplified, with a separate process for each unit and each of
four sets of flags: default, -O3, -nway, and -nway -O3. The reported setting
for the ordinary premise-check cap is 60 checked calls per row in a unit. The
separate M1 to M5 reification measures are not subject to that per-row cap. The
work limit is 33000 per unit, adding one plus the number of names for each
typing environment read into the model. Counts of calls seen, checked and
measured are distinct. No elapsed-time stop was reported in these eight runs;
the checker still has an elapsed-time stopping condition. This is not a claim
about every future execution.

Where it stood: The original matching searched numbers.

The original matching searched numbers written with two to six digits, with
separately checked sums. The reification measures named below, including the M4
split, were matched separately. This is not an exhaustive search. The search
left out, unless separately identified here: single-digit counts, unmatched or
unversioned counts, tests on inputs built by hand, comparisons of the text at
real calls, and unchecked numbers derived from other counts. Other observations
retain their original attribution unless explicitly updated.

Where it stood: A count with no reported failure.

A count with no reported failure means no selected check reported a failure;
partial and undecided checks do not count as failures. It does not mean that
every premise holds. Agreement of reported counts does not establish the
globally quantified claims of a theorem or validate the words surrounding a
count.

### What is here

Where it stood: `try_to_reify_keeps`.

counted on runs of the compiler's Simplify: at 2482 of 6295 calls of
`try_to_reify` at the default flags the answer of `T.reify` in that run was one
that the premise lets through;

Where it stood: `try_to_reify_keeps`.

and it was checked at no call

Where it stood: `named_primitive_keeps_fully`.

no run was looked at for this statement

Where it stood: `answers_same_fail_any`.

NO COMMITTED DEFINITION OR RULE CHANGES.

Where it stood: `answers_kept_at_parts`.

NO COMMITTED DEFINITION OR RULE CHANGES.

Where it stood: `quiet_keeps_statics`.

the model had it of one step

Where it stood: `call_as_direct`.

after which this statement is written

Where it stood: `target_valued_in_range`.

IT FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no
file of this folder: the join brings into the target, under its own name, a
variable that the uses know, every use on some instances and one use of two on
others, and that the source does not know, and the analysis has no definition
for it

Where it stood: `target_valued_in_range_at_use`.

on instances of the model's own join, computed and not proved, in no file of
this folder, one use of two knows such a variable

Where it stood: `tags_read_kept_by_meet_not_proved`.

a test outside this tree, WHICH IS NOT A PROOF, with the test function that is
proved to decide the property (the unit after this one), found no failure on 28
meets that the model's functions compute, in 18098 cases that it enumerated; 12
of the 28 meets (4430 cases) were seen to need the join inside the meet. What a
case is (some valuations are counted more than once), what the test checks of a
case (some of the premises, not all) and how the need of the join was seen are
said in the section of the witnesses, in this range.

Where it stood: `tags_read_kept_by_join_not_proved`.

the same test outside this tree, WHICH IS NOT A PROOF, found no failure on 20
joins that the model's functions compute, in 12519 cases that it enumerated (a
use, a valuation of it and a valuation of the target; some are counted more
than once, and the test checks some of the premises, not all: the section of
the witnesses, in this range, says which)

Where it stood: `rebuild_apply_cont_forwarded`.

and the witness of a test outside this tree is on states that the test built,

Where it stood: the row of `simplify_switch_down_within`.

On runs of Simplify on the tree's test units (a count outside this tree: a
table of reach, version 7, at the default flags, 975 units simplified), the
premises of `simplify_switch_down` that a run decides hold together on 1036 of
the 1116 calls of `simplify_switch`; `arms_run_ok` is decided by no run there,
nor are `good_meet_valued` and `good_kept_by_meets` of the model's `good`, nor
the premises on `kept`; on the 36 calls whose environment does not read, the
reading of the accumulator fails and `typing_env_fits`, `no_extensions`, the
scrutinee and the arguments of the arms are not decided; and
`arity_recorded_as` and `uses_read` are decided only in part.

Where it stood: the row of `rebuild_switch_up`.

STATED AGAIN: the premise `arms_not_merged` goes, `arms_not_single` and
`merge_fails` come, and `arms_not_merged_covered` shows that the old premise
gives the two new ones, so every run the first statement covered the second
covers UNDER THE WIDER CONTRACTS (the group `lists` and five more fields of
`switches_up`).

Where it stood: the row of `arms_not_merged_covered`.

THE OLD PREMISE GIVES THE TWO NEW ONES:

Where it stood: the row of `arms_not_merged_covered`.

the premise of the statement in the commit that added it:

Where it stood: the row of `arms_not_merged_covered`.

So every run that the first statement of `rebuild_switch_up` covered, the
second covers, under the wider contracts.

Where it stood: the row of `rebuild_switch_merged`.

In the commit that added it, it took `merges_up X`, which no compiler
satisfies; it now takes `merges_up R X U`.

Where it stood: the row of `rebuild_switch_stay`.

In the commit that added it, it took `merges_up X`, which no compiler
satisfies; it now takes `merges_up R X U`.

Where it stood: the row of `rebuild_switch_kept`.

In the commit that added it, it took `merges_up X`, which no compiler
satisfies; it now takes `merges_up R X U`.

Where it stood: the row of `rebuild_switch_kept`.

On runs of Simplify on the tree's test units (a count outside this tree: a
table of reach, version 10, row rebuild_switch_kept, at the default flags, 975
units simplified), the premises that a run decides hold together on 324 of the
925 calls of `rebuild_switch` (5 of them with a mask that drops an argument);
`uacc_relates` and the model's premises in `switch_data_described`
(`arm_starts`, `arm_not_taken`) are decided by no run there, and
`merge_fails_kept`, the readings of the environments of all but three arms and
`uacc_names` only in part.

Where it stood: the row of `joined_in_range_exits_admit`.

IT FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no
file of this folder (the join brings into the target, under its own name, a
variable that the uses know, every use on some instances and one use of two on
others, and that the source does not know, and the analysis has no definition
for it); under the flag of the n-way join, which is not the compiler's default,
the compiler's join of the uses of a continuation defines in its result a
variable of the environments joined at 502 of 2516 joins at the default flags
and at 724 of 3133 at `-O3` (a count outside this tree of what that join
defines, not of whether the analysis has a definition; the section says more)

Where it stood: the row of `joined_in_range_use_admit`.

NOTHING WAS COUNTED OF THIS STATEMENT:

Where it stood: the row of `joined_in_range_use_admit`.

what was counted at the compiler's n-way join, of things that correspond to
three of the things asked of each use, is in the paragraph of the rule.

Where it stood: the row of `in_range_use_witnessed`.

AND THE MODEL'S OWN JOIN DOES NOT ANSWER THAT TARGET ON THOSE INPUTS (computed
and not proved, in no file of this folder: it answers a target that does not
know the variable)

Where it stood: the row of `try_to_reify_binds_states`.

(it says: "A statement of these files that was added after that reading is not
classified here.")

Where it stood: the row of `simplify_let_down_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_static_down_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_static_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_cont_down_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_cont_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_cont_recursive_down_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_let_cont_recursive_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_apply_down_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_apply_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_apply_cont_down_correct`.

and the second entry records also two runs of one test program in which the
equation and both orders of the meet lost the variable at the normal mode
(those runs used the replay of the tests, not the reading of the claims, did
not evaluate all the premises of fit, and set the current unit explicitly)

Where it stood: the row of `simplify_switch_down_correct`.

and the second entry records also two runs of one test program in which the
equation and both orders of the meet lost the variable at the normal mode
(those runs used the replay of the tests, not the reading of the claims, did
not evaluate all the premises of fit, and set the current unit explicitly)

Where it stood: the row of `simplify_switch_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_invalid_down_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_invalid_up_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_expr_correct`.

among them the three added for a rewrite that adds extra arguments (`Ps`, `PRp`
and `PRt`)

Where it stood: the row of `simplify_expr_correct`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_expr_correct_at_one_reading`.

(it says: "A statement of these files that was added after that reading is in
none of the numbers of this paragraph and is not classified here.")

Where it stood: the row of `simplify_expr_correct_at_one_reading`.

so that count stays as it is.

### Claims that do not hold of the compiler

Where it stood: the opening paragraph, after "The source arguments in these
entries are from reading the compiler".

The entry on a variable after the current unit changes also records two runs of
its equation and meet witnesses. Those observations do not validate the other
entries.

Where it stood: THE COUNT, OF THE FILES ABOUT SIMPLIFY'S FUNCTIONS, second
sentence.

was added after that reading

Where it stood: the paragraph "The rows of the 16 cases of the induction".

were added after that reading

Where it stood: REIFICATION, last sentence.

It was added after the reading of the count, so

Where it stood: THE PROVER OF TAGGED IMMEDIATES, last sentence.

The statement was added after the reading of the count;

Where it stood: the title of the entry THE SAME PROVER.

IN THE OLDER FORM

Where it stood: ADDING A VARIABLE WHEN THE MODEL FINDS NO SINGLETON, after TWO
STATEMENTS MORE.

They were added after the reading of the count, so

Where it stood: THE TYPE OF A SIMPLE, after NINE STATEMENTS MORE.

They were added after the reading of the count, so

Where it stood: AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES, after
TWELVE STATEMENTS MORE.

They were added after the reading of the count, so

Where it stood: AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES, the two
paragraphs after "The witness has a source argument".

Two recorded runs of one built test program, outside this tree, also showed the
equation returning a non-bottom environment and both meet orders returning
`Ok`. For this case, normal-mode membership was true before and false after,
and the variable's mode changed from normal to in types. With the variable's
alias first, the meet answered that alias type; with the tagged 0 first, it
answered the type of the tagged 0. These are observed answers and memberships,
not observations of which internal branch ran.

Where it stood: AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES, the two
paragraphs after "The witness has a source argument".

In each run, each of the three calls lost the variable at five of the eight
tested changed-unit cases in each of eight settings. In the unchanged-unit
control it kept the variable at normal in all 64 cases for each call. These are
repeated settings of the same cases, not a claim about arbitrary inputs or
effective internal strategy changes. The tests used their replay, not the
claims' `R`, and did not evaluate all the Rocq fit premises. They set the
current unit explicitly, rather than obtaining the state from a real
compilation. The runs used the same build, tree and cases. They do not prove
the coverage, ordinary-driver reachability or a complete native instance.

Where it stood: THE EQUALITY OF SIMPLES WHOSE READING IS POISON, after SIX
STATEMENTS MORE.

They were added after the reading of the count, so

### Where the ported Simplify answers Invalid

Where it stood: WHY THE STATEMENTS ARE AT THE TAGGED IMMEDIATES.

ONE FORM OVER EVERY ARGUMENT WAS TRIED, at an earlier state of this folder, AND
IT FAILED: a functor of this folder that applies the port's functor once more
to its argument. That application makes another type of the possible results
than the port's module has, and an equation between the port's `simplify` and
its body written again over the new application could not be proved by
`reflexivity`. That is the failure of the form that was tried. It does not show
that no form over every argument holds; no other was tried.

### The model's term where the ported Simplify answers Invalid

Where it stood: WHAT IS COMPARED, for this prover.

NO RECORDED RUN HAS SEEN A STOP OF THIS PROVER, NOR `None` OF THE MODEL'S: both
answered on every input.

### What the ported Simplify returns where its table answers The_other_side

Where it stood: WHAT A READING THAT DROPS A COERCION OF DEPTH WOULD HAVE TO BE,
the sentence NO CODE OF THIS READING IS IN THIS TREE.

is not changed

### The model's term where the port's table answers Exactly

Where it stood: WHAT `Print Assumptions` SHOWS of these two today, its end.

THE COUNT: with these two the target prints 39 theorems, where it printed 37;
of each of the 37 it prints, line for line, what it printed before; the twelve
older files of this folder were not touched.

### Two claims about OCaml's List follow from two contracts of the port

Where it stood: WHAT CHANGES BY THESE TWO THEOREMS, AND WHAT DOES NOT, first
item.

THE FIVE THEOREMS ARE NOT TOUCHED.

Where it stood: THE COUNT, the last paragraph.

THE COUNT. With these two the target prints 41 theorems, where it printed 39;
of each of the 39 it prints, line for line, what it printed before; the
fourteen older files of this folder were not touched.

### What the port's check returns on the set of the one number

Where it stood: EACH LINE THAT THE COMMENT BEFORE THE THREE CLAIMS NAMES.

and no new check is added for them

Where it stood: THE COUNT, the last paragraph.

THE COUNT. With this one the target prints 42 theorems, where it printed 41; of
each of the 41 it prints, line for line, what it printed before; the sixteen
older files of this folder were not touched.

### What the ported Simplify returns where its table answers Exactly

Where it stood: WHAT KIND OF PREMISE IT IS, the item under THE LAW.

Until these theorems no proof used a premise about `simple_reads`:

Where it stood: THE COUNT, the last paragraph.

THE COUNT. With these four the target prints 46 theorems, where it printed 42;
of each of the 42 it prints, line for line, what it printed before; the
eighteen older files of this folder were not touched.

### What the ported Simplify returns where both arguments have one known number

Where it stood: WHO READ EACH LINE, AND WHAT IS NOT READ.

and no new check is added for it

Where it stood: THE COUNT, the last paragraph.

THE COUNT. With this one the target prints 47 theorems, where it printed 46; of
each of the 46 it prints, line for line, what it printed before; the twenty
older files of this folder were not touched. THE NEW THEOREM IS THE FIRST OF
THE TEXT, and not the last: the target takes the Proofs files in the order of
their names.

### The port's operation on two known numbers against the model's operation

Where it stood: the paragraph "WHAT WAS OPEN, AND WHAT THE THEOREMS SAY", its
label.

WHAT WAS OPEN, AND

Where it stood: WHAT THE LINES GIVE, AND UNDER WHAT, last sentence.

One of the two other readings (below) compared, BY A CALCULATION that is not in
this tree, a transcription of these lines with the ten sentences of the model,
on pairs in the range, and found no difference: that is a calculation, not a
run of the compiler and not a proof.

Where it stood: WHO READ EACH LINE, AND WHAT IS NOT READ (the one that read
every line).

THE ONE OF THE CALCULATION

Where it stood: WHO READ EACH LINE, AND WHAT IS NOT READ (THE OTHER READING).

It did not use the calculation of the first, and made no calculation and no
test of its own.

Where it stood: WHO READ EACH LINE, AND WHAT IS NOT READ (THE OTHER READING).

BOTH READINGS WERE MADE on earlier revisions of those files, and

Where it stood: WHO READ EACH LINE, AND WHAT IS NOT READ (THE OTHER READING).

and no new check is added for the ten

Where it stood: THE COUNT, the last paragraph.

THE COUNT. With these three the target prints 50 theorems, where it printed 47;
of each of the 47 it prints, line for line, what it printed before; the
twenty-two older files of this folder were not touched.

Where it stood: THE COUNT, the last paragraph.

That was so when the three came.

### What the ported Simplify returns where both arguments have one known number, together with the model's refinement

Where it stood: THE COUNT, the last paragraph.

THE COUNT. With these two the target prints 52 theorems, where it printed 50;
of each of the 50 it prints, line for line, what it printed before; the
twenty-four older files of this folder were not touched.

### A direct proof: the interface

Where it stood: THE CONTRACTS, the claim of DA.add_variable.

A test outside this tree, of the first field against the compiler, found that
case; it then ran both fields as they stand and found no failure (the evidence
of each field has what it ran).

Where it stood: THE COUNT.

THE COUNT. With this section the target prints 56 theorems, where it printed
52: one of `SimplifyOutcomeProofs.v` and three of the model's two Proofs files.

### The arithmetic of tagged immediates is right

Where it stood: THE COUNT.

THE COUNT. With this section the target prints 57 theorems.

### Physical equality is right

Where it stood: THE COUNT.

THE COUNT. With this section the target prints 58 theorems.

### Four unary primitives are right outside relations

Where it stood: THE COUNT.

THE COUNT. With this section the target prints 64 theorems: four of
`SimplifyUnaryPrimitivesProofs.v` and two of the model's Proofs file.

### The simples of a term are read right

Where it stood: THE CONTRACTS, the field of TE.type_simple_in_term_exn.

and seen by a test outside this tree

Where it stood: THE COUNT.

THE COUNT. With this section the target prints 66 theorems.

### The comparison of tagged immediates is right

Where it stood: WHAT THE UNIT HAS BESIDE THE INTERFACE.

EACH OF THE ELEVEN WAS ALSO RUN BY A TEST OUTSIDE THIS TREE, at the 64-bit
width, on 98 numbers: none fails. A test shows nothing of the other numbers,
and the fields stay assumed.

Where it stood: THE COUNT.

THE COUNT. This unit adds six theorems to what the target prints: one of
`SimplifyIntCompTaggedProofs.v`, four of `FlambdaModelIntCompPossibleProofs.v`
and one of `FlambdaModelUnsignedCompareProofs.v`. The target then prints 72
theorems.

### The unary primitives that record a kind, and the dispatcher

Where it stood: THE COUNT.

THE COUNT. With this section the target prints 108 theorems: thirty-six of
`SimplifyUnaryKindsProofs.v`.

### The dispatcher of the binary primitives

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
then prints 109 theorems.

### The binding of the variable of a result

Where it stood: ONE THEOREM, add_variable_starts.

and a claim of equality was found false twice

Where it stood: WHAT WAS TESTED outside the tree.

WHAT WAS TESTED outside the tree: each of the eight fields and each of the two
claims of text; none fails. Types, simples, names, variables and kinds were
read as the model's by `tests/semantics/types/type_converter.ml`; the typing
environments by a copy, outside the tree, of the replay of
`tests/semantics/types/provers_of_compilations.ml`; for `definition_ok`, that a
value has a type and that a valuation satisfies an environment was decided by a
program outside the tree, which has not been read again, independently; for the
two texts, the compiler's function was compared with the OCaml that the build
extracts from the text. `definition_kept` WAS TESTED IN PART. A test is no
proof.

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 254 before it and prints 255 with it.

### The binding of the variable of a result, with every list of outer places kept

Where it stood: THE PREMISES.

and what was observed of them on test calls

Where it stood: IN RUNS OF SIMPLIFY, and THE COUNT.

On the tree's test units, a check outside this tree found that the premises
that it checks hold together on some but not all of the calls of
`DA.add_variable` that it checked (`type_fits` and `binding_keeps` in part). On
the others the environment or the type does not read as one of the model's. It
does not check `runs_typed` nor the three premises on the two properties.

Where it stood: IN RUNS OF SIMPLIFY, and THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 516 before it and prints 517 with it.

### The binding of the variable of a result, with what may occur in terms

Where it stood: THE PREMISES.

and what was observed of them on test calls

Where it stood: IN RUNS OF SIMPLIFY.

On the tree's test units, a check outside this tree found that the premises
that it checks hold together on some but not all of the calls of
`DA.add_variable` that it checked (`type_fits` and `binding_keeps` in part). On
the others the environment or the type does not read as one of the model's. It
does not check `runs_typed` nor the three premises on the two properties.

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 544 before it and prints 545 with it.

### What a result gives the `Let`

Where it stood: ONE GROUP OF CONTRACTS, result_flags.

and each tested outside the tree

Where it stood: THE COUNT.

THE COUNT. This file adds no theorem to what the target prints.

### A witness for the premises on the model's side

Where it stood: WHAT THEY DO NOT SHOW.

what can hold of a declared call is seen on test calls of the compiler's
functions, on states built by hand, and the head of each Spec file of a theorem
for a `Let` says what was seen; a test decides parts of them on the test calls
tried and on no other.

Where it stood: WHAT THEY DO NOT SHOW.

OR BY THE TESTS

Where it stood: THE COUNT.

THE COUNT. This unit adds five theorems to what the target prints. The target
printed 342 before them and prints 347 with them.

### The binary primitives, for the `Let`

Where it stood: THE ARITHMETIC HAS TWO MORE PREMISES, ONE NEW GROUP
alias_types.

and tested outside the tree

Where it stood: THE COUNT.

THE COUNT. This unit adds four theorems to what the target prints. The target
printed 255 before them and prints 259 with them.

### `simplify_primitive`, at a binary primitive

Where it stood: WHAT WAS TESTED outside the tree.

WHAT WAS TESTED outside the tree: each of the eight claims; none fails, and the
line of evidence of each says on which inputs. For a claim that a function runs
as its text, the compiler's function was compared with the OCaml that the build
extracts from the text, on the same inputs (the whole dispatcher on 35383
inputs). A test is no proof.

Where it stood: IN RUNS OF SIMPLIFY.

(the parts of the premises that a run can decide hold together on states built
by hand, in calls of `simplify_primitive` and not in a run of Simplify on a
term, as a test outside the tree showed)

Where it stood: WITNESSES THAT PREMISES CAN HOLD.

The premises on what calls return (`cse_finds_nothing`, the nest of
`premises_after_cse`): PARTS OF THEM SEEN ON TEST CALLS, which are calls of the
function on states built by hand, and not runs of Simplify on a term. Tested,
outside the tree: 7512 calls of `simplify_primitive` (2 accumulators, the 24
primitives that read, two simples of the kind of values from a pool of 12 or
13). The two calls of `S.simplify_simple` returned on all; the call of
`apply_cse` answered none on 7511; ON 7491 TEST CALLS, AT ONCE, the call of
`apply_cse` answered none, `try_cse` answered an accumulator, every part of
`premises_after_cse` that a call can decide held of it, and
`simplify_primitive` returned. THAT IS NOT `cse_finds_nothing` NOR
`premises_after_cse`, which are of every fuel and every state. The 21 others:
20 where a comparison is recovered, and 1 where the check that `apply_cse`
answers none failed (the test seeds there a primitive that the common
subexpressions have; ITS OUTPUT DOES NOT TELL A HIT FROM AN EXCEPTION). DECIDED
IN PART ONLY: `typing_env_fits` and `binding_keeps`. NOT FOR A TEST CALL:
`good_valid`, `good_kept_by_binding`. `apply_cse` and `try_cse` are not
exported: the test ran the compiler's lines, copied by a script. TEST CALLS,
HOWEVER MANY, DO NOT PROVE A PREMISE THAT IS OF EVERY FUEL AND EVERY STATE:
they show that the parts of it that a call can decide held on the calls tried.

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 347 before it and prints 348 with it.

### `simplify_named`, at a binary primitive

Where it stood: WHAT WAS TESTED, outside the tree.

WHAT WAS TESTED, outside the tree: each of the four claims; none fails.
`simplify_primitive` was compared with the OCaml that the build extracts from
its text on 199 inputs, primitives of every arity. The two getters were tried
on bindings that are kept only: no deleted binding. A test is no proof.

Where it stood: On test calls (after IT ASSUMES).

On test calls, the parts of the premises that a run can decide hold together on
states built by hand, in calls of `simplify_named` and not in a run of Simplify
on a term (`t56_witness_named.txt`, outside the tree).

Where it stood: WITNESSES THAT PREMISES CAN HOLD.

The premises on what calls return (`pattern_binds`, the nests of
`primitive_premises`): PARTS OF THEM SEEN ON TEST CALLS, which are calls of the
function on states built by hand, and not runs of Simplify on a term. Tested,
outside the tree: 7512 calls of `simplify_named` on a pattern of one variable
and a binary primitive that reads. On all: the two calls that `pattern_binds`
is of answered as it asks. On 7491: the parts of `primitive_premises` that a
call can decide held. ON THOSE 7491 TEST CALLS ALL THE PARTS OBSERVED HELD AT
ONCE, and `simplify_named` returned. THAT IS NOT THE PREMISES THEMSELVES, which
are of every fuel and every state. The 21 others: 20 where a comparison is
recovered, and 1 where the check that `apply_cse` answers none failed (the test
seeds there a primitive that the common subexpressions have; its output does
not tell a hit from an exception). TEST CALLS, HOWEVER MANY, DO NOT PROVE A
PREMISE THAT IS OF EVERY FUEL AND EVERY STATE: they show that the parts of it
that a call can decide held on the calls tried.

Where it stood: THE FIRST OPEN POINT.

(seen by a test on every opening tried)

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 348 before it and prints 349 with it.

### What `simplify_named` gives a `Let`, in the forms that a `Let` takes

Where it stood: THE COUNT.

THE COUNT. This unit adds four theorems to what the target prints. The target
printed 540 before them and prints 544 with them.

### What a result gives a `Let`, with more

Where it stood: THE CLAIM (the group result_names).

(a test outside this tree, test 72, found it on 4 inputs of 4)

Where it stood: WHAT WAS OBSERVED OF THE CLAIM ON TEST CALLS.

WHAT THE 76 INPUTS SUPPORT: on them, the names of the set and the free
variables of the model's term agree, under the tests' two converters. THEY DO
NOT SHOW that the readings of the names, of a variable, of a simple and of a
primitive fit together: the tests do not take them from the statement.

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 545 before it and prints 546 with it.

### The binary primitives, for the `Let`, with more

Where it stood: THE READINGS, THE GROUPS OF CLAIMS AND THE PREMISES.

what was observed of them on test calls,

Where it stood: By counts outside this tree.

By counts outside this tree (version 10 of the table of reach, rows
simplify_arith_tagged_binds, simplify_comp_tagged_binds,
simplify_phys_equal_binds and binary_primitive_binds), on runs of Simplify on
the tree's test units the cited checker reports no failure among its selected
checks of the premises of the statements in the tree on 1861 of the 1931
checked calls of the arithmetic (of 1995), 541 of the 564 of the comparison (of
765; 541 and 564 as version 21 of the table of reach gives them, with the bound
33000 on the checker's work in a unit), 153 of the 170 of physical equality (of
170) and 2536 of the 2650 of the dispatcher (of 2930; 2536 and 2650 as version
21 of the table of reach gives them, with the bound 33000 on the checker's work
in a unit). Of the comparison, version 21 reports 541 of 564 checked calls with
no failure among its selected checks. In each of two reported default-flag runs
of version 25, with the same work bound, 537 calls have no failure among its
selected checks. The reported comparison with version 21 attributes the
difference to four calls failing the added row-admissibility check L1, with no
failure among the older checks. L1 requires recovery of a comparison to answer
no primitive; it is a limit of the checker row, not a formal premise of the
theorem of the comparison. At those four calls the checker's copy of recovery
returns a primitive. These counts do not assert every premise of the theorem.
It does not check `kept_by_add_variable`, `good_valid` nor
`good_kept_by_binding`, nor, in the rows of the three primitives, what is asked
of the term given. THREE PREMISES IT DECIDES IN PART ONLY. `binding_keeps`: in
part, and for the type that the function gave only. In the row of the
dispatcher, that the primitive given is `prim` on two simples whose readings
are the arguments: it checks that the primitive given is a binary primitive and
that its two simples have the arguments as readings, not that its operator is
`prim`. And `recovers_nothing`, which is of every run on which
`recover_comparison_primitive` returns: it runs a copy of that function once,
on the arguments of the call. It counts no claim of the groups that the
statements take, and no call of the dispatcher on a primitive of another case.

Where it stood: THE COUNT.

THE COUNT. This unit adds four theorems to what the target prints. The target
printed 546 before them and prints 550 with them.

### `simplify_primitive` and `simplify_named` at a binary primitive, with more

Where it stood: THE READINGS, THE GROUPS OF CLAIMS AND THE PREMISES.

what was observed of them on test calls,

Where it stood: No count of the premises.

No count of the premises of these two statements on runs of Simplify is
recorded (version 10 of the table of reach has no row of `simplify_primitive`
nor of `simplify_named`); the two sections named say what was observed on test
calls.

Where it stood: THE COUNT.

THE COUNT. This unit adds two theorems to what the target prints. The target
printed 550 before them and prints 552 with them.

### Reification, where it keeps the term

Where it stood: REACH.

Counted on runs of the compiler's Simplify, outside the tree, by a compiler
that logs what `T.reify` answers at each call of `try_to_reify`: at 2482 of
6295 calls at the default flags, and at 2651 of 6597 at `-O3`, the answer in
that run was one of those that the premise lets through. FOR THOSE THE THEOREM
GIVES A RESULT UNDER ITS PREMISE ONLY. THE PREMISE IS OF EVERY FUEL AND EVERY
STATE, AND OF EVERY TWO FUNCTIONS THAT HAVE ITS TWO PREDICATES, WHICH A RUN
DOES NOT DECIDE: IT WAS CHECKED AT NO CALL. The units are the 1021 of the
tree's tests that are files `.fl` (Simplify returned on 975; of the 46 others:
a fatal error on 29, the parser refuses 11, another exception on 6); no input
was built by hand. At the default flags, 6295 calls: `Cannot_reify` at 2238 and
a `Simple` of which `Simple.equal` answered true with the simple of the
variable at 244, the answers that the premise lets through (2482); a `Lift`
where a constant was then lifted at 925 and another `Simple` at 2888, which it
shuts out (3813); a `Lift` where nothing was lifted and Invalid at none. At
`-O3`, 6597 calls: 2339 and 312 (2651), 926 and 3020 (3946), none and none. THE
COUNT IS OF WHAT `T.reify` ANSWERED AT EACH CALL, IN THE STATE OF THAT RUN,
with the two functions of the text. It is not the premise, and the other calls
of the premise were not looked at. No program in OCaml source and nothing of
the standard library is among the units.

Where it stood: THE COUNT.

THE COUNT. The two files add one theorem to what the target prints. The target
printed 505 before it and prints 506 with it.

### Reification, for the `Let`

Where it stood: THE CONDITION ON d.

In the runs counted (below) no such call was seen; nothing here says that there
is none.

Where it stood: THE CONDITION ON d.

(10 of the calls counted)

Where it stood: THE GROUP reification, text_de_add_equation_on_variable.

the compiler's function and the OCaml extracted from the text agree on 180
inputs built by hand (on 53 both return; on 127 both raise an exception, which
the test catches and finds the same; the state after a call is not compared).

Where it stood: WHAT WAS COMPARED FOR THE CLAIMS ABOUT T.reify AND TE.find.

WHAT WAS COMPARED FOR THE CLAIMS ABOUT `T.reify` AND `TE.find`, outside this
tree, at calls of `try_to_reify` in Simplify on the 1021 .fl test units. The
following run counts are reported for the reification measures of checker
version 21: notes M1 to M5 and their call totals, not premise-check rows of the
table of reach. The same values are reported by the corresponding recorded
version 20 run in each configuration. With a work limit of 33000 per unit, at
default flags 6295 calls were seen and 5821 were measured; at `-O3`, 6597 were
seen and 6123 measured. In each configuration the unmeasured calls were in
seven units whose checker work reached that bound. The measures are not capped
at 60 calls per row. The typing environment and the type were read into the
model by the tests' replay and converter. `T.reify` against the model's
extracted `Reify.reify`, with the compiler's two functions carried over: where
the compiler answers `Simple` the model answers the same simple at 2605 calls
(the environment does not convert at 53); where it answers `Cannot_reify` the
model does at 2145 (93 do not convert); where it answers `Lift` the model does
at 868 (57 do not convert; what is lifted was not compared). No difference was
reported in the comparisons performed. No Invalid answer was reported among
these measured calls, so these observations provide no Invalid-case witness.
The earlier test on inputs built by hand was not run again as part of this
count update. In that earlier test, with `T.reify` called by the test, it
answers Invalid on 19 of 23 types made to have no value, as the model's text
does; of 7 of the 19 the test tried the values that it has, in 280 valuations,
and none has the type: a finite sample, not the claim. The simple answered is
known at the normal name mode by the environment read at 2605 calls and not
known at none, and is of the kind of the type at 2605 and of another at none (a
constant at 1148, a symbol at 406, a variable at 1051). The model's `find` of
the bound variable, at the kind, gives the type that `T.reify` was given at
5618 calls and another at none (203 do not convert). `Simple.equal` of the
simple answered and of the variable is the equality of the two after conversion
at 2653 calls, and differs at none. At `-O3`, no difference was reported in the
comparisons performed. LIMITS: those test units only; one state at each call.
Where a required conversion fails, that comparison supplies no result. The
model's two functions were the compiler's answers carried over, not a model of
them. The lifted contents were not compared. A comparison is no proof.

Where it stood: Counted on runs of the compiler.

Counted on runs of the compiler's Simplify, outside the tree, by a compiler
that logs what `T.reify` answers at each call of `try_to_reify`: at 5370 of
6295 calls at the default flags, and at 5671 of 6597 at `-O3`, the answer in
that run was one of those that the premise on the calls lets through. THE
PREMISES WERE CHECKED AT NO CALL: the one on the calls is of every fuel and
every state, and of every two functions that have its two predicates; the
conditions on the model's side are of an environment and of every start under
it. A run decides neither. At the default flags, 6295 calls: `Cannot_reify` at
2238, a `Simple` of which `Simple.equal` answered true with the simple of the
variable at 244 and another `Simple` at 2888, the answers that the premise lets
through (5370); a `Lift` where a constant was then lifted at 925, which it
shuts out; a `Lift` where nothing was lifted and Invalid at none. At `-O3`,
6597 calls: 2339, 312 and 3020 (5671); 926; none and none. Where the answer was
another `Simple` (the 2888), the primitive that Simplify was given had, by the
compiler's own account of its effects, no effect and no coeffect at 2878 and an
allocation at 10 (an immutable block of values at 8, a boxed number at 2): none
is a primitive of the heap of the model. THAT CLASSES THE PRIMITIVES OF THE
COMPILER THAT THE RUN RECORDED; it does not check the condition on the heap of
a reading in the model, nor the premises together. THE COUNT IS OF WHAT
`T.reify` ANSWERED AT EACH CALL, IN THE STATE OF THAT RUN, with the two
functions of the text. It is not the premise. No program in OCaml source and
nothing of the standard library is among the units.

Where it stood: THE COUNT.

THE COUNT. The two files add six theorems to what the target prints. The target
printed 506 before them and prints 512 with them.

Where it stood: THE COUNT.

THE COUNT. This unit adds four theorems to what the target prints. The target
printed 512 before them and prints 516 with them.

### `simplify_named`, at a primitive of any arity, with more

Where it stood: THE CLAIMS, reification_text and or_invalid_map.

Compared outside the tree at real calls: in runs of the compiler's Simplify on
the 1021 units of the tree's tests that are files `.fl`, at the first 12 calls
of each unit, the compiler's function and the OCaml extracted from the text
return the same bytes (what each returns; the state after the call is not
compared): at the default flags at 4506 of the 4506 calls compared (of 6295
calls), at `-O3` at 4624 of 4624 (of 6597). A control that replaces a field of
what the text returns shows at 2155 of 2155 calls. LIMITS: an older tree of the
extracted text (the text of the function is the same bytes); both sides were
given no debugging information and a bound variable made again; the case of
Invalid is not shown to be compared at any call (the runs that count the
answers of `T.reify` have none).

Where it stood: THE CLAIMS, reification_text and or_invalid_map.

Tested outside the tree ON INPUTS BUILT BY HAND: of `Ok`, on 79 inputs it
returns on 67, each time `Ok` of the very value that a call of the function on
the contents returned (on the 12 others the function raises, and so does it);
of Invalid, Invalid on 29 of 29. THE TEST ASKS MORE THAN THE FIRST CLAIM SAYS:
that what is under `Ok` is a value that a call of the function, which it
records, returned. Of its controls, the one that answers Invalid of `Ok` fails
on 79 of 79 and is against the claim on each; the one that answers `Ok` of the
contents without a call fails on 79 of 79 BY WHAT THE TEST ASKS, which does not
make 79 inputs against the claim (where a function returns its argument, `Ok`
of the contents has every property that the claim asks); the one that answers
`Ok` of Invalid fails on 29 of 29 of the second claim.

Where it stood: REACH.

No run was looked at for this theorem.

Where it stood: REACH.

The counts at the calls of `try_to_reify` are in the two sections of
reification.

Where it stood: THE COUNT.

THE COUNT. The four files add one theorem to what the target prints. The target
printed 558 before it and prints 559 with it.

### The load and the store of a field of a block, for the `Let`

Where it stood: TWO THEOREMS.

that had none

Where it stood: TWO THEOREMS.

They are the first theorems of this folder about a primitive that reads or
changes the heap.

Where it stood: THE GROUP block_access R, named_of_term.

tested on 11 terms at three machine widths, by a later test outside the tree,
on inputs built by hand

Where it stood: TWO ARE CLAIMS OF TEXT, WHAT WAS COMPARED IN THE TESTS.

WHAT WAS COMPARED IN THE TESTS OF THE TWO TEXTS is the compiler's function with
the calls of its original made in turn, the last being the compiler's own
`create`; and, by a later test outside the tree, with THE OCAML EXTRACTED FROM
THE ROCQ TEXT, on inputs built by hand (3300 and 176; the two agree on each:
what is returned, compared as data, or the string of the exception caught on
both sides; the state after is not compared; where one does not return, an
exception is caught on both sides). TWO THINGS THAT THE TESTS FOUND: the
control of `text_create_unit` does not differ in an accumulator that has a
variable of the bottom type, so there the test cannot tell the text from a
wrong one; and `type_this_tagged_zero` was run with a process for each machine
width, since in one process the calls at two widths do not both return.

Where it stood: THE WITNESS.

On the side of the calls, three runs of the compiler's two functions, outside
the tree, through the two dispatchers, ON STATES THAT THE TEST BUILT BY HAND
and not ones that Simplify came to on a term: a load of a constant is Invalid;
a load of a variable and a store keep the term, with the flag false and the
type that the theorems name. A RUN SHOWS ONE STATE, not a premise that is of
every state (`binding_keeps`), and the premises of the theorems were not
checked in those runs.

Where it stood: No run of Simplify on a term.

No run of Simplify on a term is recorded in which the premises of either hold
together.

Where it stood: THE COUNT.

THE COUNT. The seven files add five theorems to what the target prints: two of
`SimplifyMutableBlockLoadProofs.v`, one of `SimplifyBlockSetProofs.v` and two
of `SimplifyBlockAccessWitnessProofs.v`. The target printed 371 before them and
prints 376 with them.

### The unary primitives, for the `Let`

Where it stood: ONE NEW GROUP, unary_binders.

and tested outside the tree

Where it stood: THE COUNT.

THE COUNT. This unit adds forty theorems to what the target prints. The target
printed 301 before them and prints 341 with them.

### The answer of the test of the kinds

Where it stood: ONE THEOREM, arg_kind_mismatch_answer.

IT IS THE FIRST THEOREM OVER A REFERENCE AND OVER `List.iter`:

Where it stood: WHAT IT RESTS ON, the group writes_no_reference.

and tested outside the tree

Where it stood: BOTH ANSWERS HAPPEN.

BOTH ANSWERS HAPPEN: a test outside the tree ran the OCaml extracted from the
text: with the checks off, true in 3819 calls and false in 273; with them on,
false in 91 and a fatal error in 1273.

Where it stood: THE PROOF.

which assumed this theorem as a statement owed as a proof and now takes it.

Where it stood: THE COUNT.

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 341 before it and prints 342 with it.

### The model's rules for exits

Where it stood: application_starts.

which it had not as it is committed with the shortcut and the range.

Where it stood: application_starts.

SO THE DEFINITION ASKS LESS OF AN ENVIRONMENT, and a rule that takes it has a
weaker premise.

Where it stood: AN EXIT AT WHICH EVERY ENDING IS PERMITTED.

NO COMMITTED DEFINITION OR RULE CHANGES;

Where it stood: A CONTINUATION THAT STAYS.

NO COMMITTED DEFINITION OR RULE CHANGES.

Where it stood: THE CONTINUATIONS OF A CALL ON THE WAY UP, By a count outside
this tree.

By a count outside this tree (a table of reach, version 15, on runs of Simplify
on the tree's test units; it is not checked here, and these numbers were read
in its lines D10 and meets_give of the direct call kept): at 933 of the 954
direct calls that are kept and not inlined at the default flags, and at 840 of
the 859 at `-O3`, by the table's test of the subkinds, what Simplify has
recorded for a parameter of the handler of the exception continuation does not
imply what the use states of the value, and the compiler's meet of the type of
the use with the unknown type of what is recorded does not read as that unknown
type (by a reading not checked here: the handler's parameter may be null, the
type of the use is of a value that is not null). For the return continuation,
of the 954 calls: that meet does not have that unknown type as its reading at
59, has it as its reading at 865 and is not decided at 30; of the 859 calls at
`-O3`: at 49, at 778 and at 32.

Where it stood: SCOPE OF THE CALL RULES, A USE WHOSE TYPES SAY MORE.

by a count outside this tree, the use of the exception continuation of 933 of
the 954 direct calls that are kept and not inlined at the default flags, and of
840 of the 859 at `-O3`, states what the handler does not.

Where it stood: THE COUNT.

THE COUNT. This unit adds 214 theorems to what the target prints: 84 when it
came (the target then printed 193), 20 with the shortcut and the range of a
valuation, which came after the units of the three sections that follow (the
target printed 199 before them and prints 219 with them), 10 with the rules of
a handler put where its one application is (the target printed 259 before them
and prints 269 with them), 7 with the rules of a recursive `Let_cont` (the
target printed 376 before them and prints 383 with them), 19 with the rules of
an exit at which every ending is permitted (the target printed 383 before them
and prints 402 with them), 41 with the rules of a continuation that stays, of a
`Let_cont` that is not made again, of the top from another environment and at a
stronger property, of an `Apply_cont` whose values are mapped and of a list of
outer places kept (the target printed 436 before them and prints 477 with
them), 15 with the rules of a call that is kept (the target printed 477 before
them and prints 492 with them), and 18 with the second stage of the rules for a
call (the target printed 519 before them and prints 537 with them).

### The range of the valuation of the target of a join

Where it stood: WHERE THE PREMISES COME FROM: THE SECOND IS OWED.

IT FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no
file of this folder: the join brings into the target, under its own name, a
variable that the uses know and that the source does not know, and the analysis
has no definition for it. On some of the instances every use knows the
variable; on others one use of two does.

Where it stood: WHERE THE PREMISES COME FROM: THE SECOND IS OWED.

REACH (a count outside this tree, on the 1021 .fl test units of the tree; the
compiler's Simplify with the n-way join, which is not the default; counted in
the compiler, not in the model): the join of the uses of a continuation defines
in its result a variable of the environments joined at 502 of 2516 joins at the
default level, and at 724 of 3133 at -O3.

Where it stood: THE COUNT..

THE COUNT. This unit adds 1 theorem to what the target prints. The target
printed 402 before it and prints 403 with it.

### The range of the valuation of the target of a join, at one use

Where it stood: WHERE THE PREMISES COME FROM: THE SECOND IS OWED.

On instances of the model's own join (computed and not proved, in no file of
this folder) one use of two knows such a variable: there the premise fails at
the other use. ITS REACH IS NOT COUNTED: the count of the section before this
one is of the joins at which the compiler's n-way join defines in its result a
variable of the environments joined, and not of the uses that know that
variable.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 559 before it and prints 560 with it.

### A witness: the property of the tags does not pass a join of the model

Where it stood: THE COUNT..

THE COUNT. This unit adds 2 theorems to what the target prints. The target
printed 297 before them and prints 299 with them.

### The property of the tags as the meaning of types reads a type

Where it stood: STATED, NOT PROVED: "In short".

and a test that is proved to decide the property found no failure on joins and
meets that the model computes;

Where it stood: THE COUNT..

THE COUNT. This unit adds 10 theorems to what the target prints. The target
printed 403 before them and prints 413 with them.

### A test that decides the property of the tags

Where it stood: THE COUNT..

THE COUNT. This unit adds 2 theorems to what the target prints. The target
printed 413 before them and prints 415 with them.

### Witnesses: the property of the tags on two joins and a meet of the model

Where it stood: WHAT IS KNOWN BESIDE THESE.

WHAT IS KNOWN BESIDE THESE, of the two definitions that are not proved: A TEST
OUTSIDE THIS TREE, NOT A PROOF. The test function of the section before this
one was evaluated on joins and meets that the model's functions compute. - WHAT
IT ENUMERATES. For a join: each use that is not bottom, each choice of values
for the variables of the use from a short list, and each choice for the
variables of the target. For a meet: each choice of values for the variables.
Two of the lists have a value twice, so THE CASES COUNTED ARE NOT ALL DIFFERENT
VALUATIONS. - WHAT IT CHECKS OF A CASE before it counts it. For a join: the
valuation of the use passes the boolean test of satisfaction at the use and at
the source, and the test of the property at both; the valuation of the target
agrees with it, passes the test of satisfaction at the target, and the
definitions of the analysis hold. For a meet: the valuation passes the test of
satisfaction after the meet, the test of the property before it, and the test
of the property of the type added, at the value of the name. THESE ARE SOME OF
THE PREMISES OF THE TWO DEFINITIONS, NOT ALL: that `typing_env_fits` holds of
the environment is not tested, and satisfaction is tested name by name, which
is not the whole of strict satisfaction. A case counted is not a full witness.

Where it stood: WHAT IS KNOWN BESIDE THESE.

- THE COUNTS. 20 joins, 12519 cases: the property is false at the target in
none. 28 meets, 18098 cases: false after none. Of the 28 meets, 12 (4430 cases)
answer nothing if the model's meet is given a join that answers nothing in the
place of the model's join. That is how "the meet needs the join" was seen; no
call was recorded. - BY THE SAME TEST, AND NOT BY THE THEOREM
`tags_read_at_lost_instance`: the join of the second instance without the
premise at the source, 952 cases, false at the target in 340. The old property
`tags_of_blocks`, by the same count on 16 of the joins: 9659 cases, false in
1734, all at the join of the first instance.

Where it stood: WHAT IT DOES NOT SHOW: The two definitions.

and a test

Where it stood: THE COUNT..

THE COUNT. This unit adds 3 theorems to what the target prints. The target
printed 415 before them and prints 418 with them.

### Apply_cont: the way down and the way up

Where it stood: THE PREMISES that the statement shows.

A check outside this tree shows the premises on `good` met by `with_tags` of a
valid static environment;

Where it stood: THE NEW GROUPS OF CONTRACTS: WHAT WAS TESTED.

WHAT WAS TESTED: no field of the two files of contracts fails a run of the
tests of the contracts; for a field that says a function runs as its text, the
compiler's function and the OCaml extracted from its text agree on the inputs
tried (one OCaml state, the extraction trusted).

Where it stood: THE NEW GROUPS OF CONTRACTS: WHAT WAS TESTED.

that the test uses

Where it stood: THE COUNT..

THE COUNT. This unit adds two theorems to what the target prints. The target
then prints 195 theorems.

Where it stood: THE COUNT..

THE COUNT. This adds one theorem to what the target prints, about a run of
Simplify, with REACH "reach not shown". The target printed 517 before it and
prints 518 with it.

### Apply_cont: arguments dropped and shortcuts

Where it stood: WHERE THE SHORTCUT THEOREM APPLIES.

the witness of the tests is on upwards environments that the test built.

Where it stood: THE NEW GROUP OF CONTRACTS: TESTED.

TESTED: ten of the eleven fields were run by a test outside this tree, on a
64-bit target, and none fails. The compiler's `EB.rewrite_apply_cont` and
`make_rewrite` agree with the OCaml extracted from their texts on 80640 and
1260 inputs (controls differ in 2752 of 4024 and 336 of 432); `cs_apply` holds
in 288 cases. `ac_import_args` was not run: it holds by the reading that the
test uses. The test did not use the model's reading of a simple; the flow
result in its upwards accumulators is a placeholder, and it made 4 upwards
environments only. Of `cs_apply` a second test made a suite of 9 cases, eight
with a coercion that is not the identity and one control without: the compiler
puts the argument given with the target's coercion applied; the reading of the
tests refuses such a simple, so the field claims nothing in the 8 with a
coercion (the control holds); under a reading that read such a simple as itself
the conclusion would fail in 6 of the 9.

Where it stood: THE COUNT..

THE COUNT. This unit adds five theorems to what the target prints. The target
printed 219 before them and prints 224 with them.

### Apply_cont: a handler inlined at its one use

Where it stood: THE NEW GROUPS OF CONTRACTS: TESTED; THREE THINGS FOUND.

TESTED: 25 of the 27 fields and that claim were run by tests outside this tree
and none fails (`EB.make_new_let_bindings` agrees with its extracted text on
360 inputs, its control differs in 210 of 210; `RE.create_let` holds on 288);
`bps_to_list` and `bound_var_var` are true by the reading of the test. THREE
THINGS FOUND: `RE.create_let` holds where the reading takes the binder of a
`Let` as stored, and is false of a reading that opens it with a fresh name (288
of 288), so the reading of a rebuilt `Let` must take the stored binder;
`ListLabels.map2` is said by what its answer is, and at two lengths it does not
return (90 of 90); `RE.mark_as_cold` keeps the term (31), and a reading that
read the temperature would fail in 16. `Simple.equal` is false under a reading
that forgets a coercion (a control fails 4 of 196).

Where it stood: A WITNESS.

Tests call the compiler's functions on states that they build and decide
sampled facts of them: that is neither a run of Simplify on a term nor a
discharge of the contracts or of the premises together.

Where it stood: THE COUNT..

THE COUNT. This unit adds two theorems to what the target prints. The target
printed 351 before them and prints 353 with them.

### Apply_cont: a trap action

Where it stood: THE NEW GROUP OF CONTRACTS: TESTED.

TESTED: the 4 fields were run by a test outside this tree and none fails as
stated (the text of `clear_demoted_trap_action_and_patch_unused_exn_bucket`
agrees with the extracted text on 24048 inputs; the three others hold on 672).

Where it stood: THE NEW GROUP OF CONTRACTS: TESTED.

ONE THING FOUND: the first form of `ac_is_raise` (`true` only of a `Pop` with a
raise kind) was false in 28 of 672, as `is_raise` answers `true` of a `Pop` of
the handler applied without one;

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 355 before it and prints 356 with it.

Where it stood: THE READING OF A `Pop`, MENDED.

THE READING OF A `Pop`, MENDED.

Where it stood: THE READING OF A `Pop`, MENDED.

That definition read a `Pop` by its handler only, so that one `Apply_cont` with
a `Pop` read as several terms of the model, one for each raise kind.

Where it stood: THE READING OF A `Pop`, MENDED.

One definition is changed and one is new, in that file; no other `.v` file is
changed, and each proof compiles as it was. THE PRINTED STATEMENT CHANGES, by
that conjunct wherever the reading of a trap action is unfolded, FOR TWENTY-TWO
THEOREMS: `simplify_apply_cont_down_correct`
(`SimplifyApplyContCorrectProofs.v`); `rebuild_ac_dropped_forwarded`
(`SimplifyApplyContDropForwardProofs.v`); `rebuild_ac_dropped_inlined`
(`SimplifyApplyContDropInlineProofs.v`); `rebuild_apply_cont_dropping`
(`SimplifyApplyContDropProofs.v`); `rebuild_apply_cont_forwarded`
(`SimplifyApplyContForwardProofs.v`); `rebuild_apply_cont_inlined`
(`SimplifyApplyContInlineProofs.v`); `simplify_apply_cont_down`
(`SimplifyApplyContProofs.v`); `rebuild_apply_cont_trap`
(`SimplifyApplyContTrapProofs.v`); `rebuild_apply_cont_up`
(`SimplifyApplyContUpProofs.v`); `simplify_apply_cont_within`
(`SimplifyApplyContWithinProofs.v`); `simplify_expr_correct`,
`reads_step_monotone`, `asks_step_monotone` (`SimplifyExprCorrectProofs.v`);
`simplify_invalid_up_correct`, `simplify_invalid_down_correct`
(`SimplifyInvalidCorrectProofs.v`); `simplify_switch_down_correct`
(`SimplifySwitchCorrectProofs.v`); `rebuild_switch_kept`
(`SimplifySwitchKeptProofs.v`); `rebuild_switch_merged`, `rebuild_switch_stay`
(`SimplifySwitchMergeProofs.v`); `simplify_switch_down`
(`SimplifySwitchProofs.v`); `rebuild_switch_up` (`SimplifySwitchUpProofs.v`);
`simplify_switch_down_within` (`SimplifySwitchWithinProofs.v`). What each of
them rests on is printed as before, and the count of theorems is not changed.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints.

### Apply_cont: a rewrite, then a shortcut or an inlined handler

Where it stood: THE COUNT..

THE COUNT. This unit adds two theorems to what the target prints. The target
printed 353 before them and prints 355 with them.

### The relation of the way up

Where it stood: THE COUNT..

THE COUNT. This adds nine theorems to what the target prints, none about a run
of Simplify. The target printed 492 before them and prints 501 with them.

### The way down of a Switch

Where it stood: WHAT IT RESTS ON.

A test outside this tree ran 18 of them (one as first stated) (the three
getters are true by its reading) on its inputs and found none false; a test is
not a proof.

Where it stood: THE COUNT..

THE COUNT. This unit adds 3 theorems to what the target prints. The target then
prints 198 theorems.

Where it stood: THE STRONGER WAY DOWN.

On test runs (a count outside this tree: a table of reach, version 10, at the
default flags), the accumulator given to `simplify_switch` answers `Analyzing`
on 253 of the 1116 calls; on each of those 253 the test ran the compiler's
`simplify_switch` again, in a forked process, on the same arguments with a
`down_to_up` of its own, and no such probe takes the branch that specializes
(none sees `Lifting_out_of`).

Where it stood: THE STRONGER WAY DOWN: Its proof.

adapted (its lemmas copied and changed where they carry the list and `kept`),

Where it stood: THE COUNT..

THE COUNT. This unit adds 1 theorem to what the target prints. The target
printed 518 before it and prints 519 with it.

Where it stood: A FIELD MENDED
(`text_da_decrease_continuation_lifting_budget`).

A FIELD MENDED. The field `text_da_decrease_continuation_lifting_budget` of the
group `switches` (`SimplifySwitchContractsSpec.v`), as it stood from the commit
"Flambda 2 Rocq: Simplify: the way down of a Switch: one theorem", was FALSE of
the compiler. It said that `DA.decrease_continuation_lifting_budget` runs as
its Rocq text, which sets the budget to `max 0 (budget - cost)` with the
subtraction of Z. The compiler's subtraction wraps at 63 bits: at a budget of 0
and the cost `min_int` the compiler answers the budget 0, the text 2^62. Every
statement that takes the group stood under the false claim:
`simplify_switch_down`, `simplify_switch_down_within`, `rebuild_switch_up`,
`distinct_vars_merge_fails`, `rebuild_switch_merged`, `rebuild_switch_stay` and
`rebuild_switch_kept`.

Where it stood: A FIELD MENDED
(`text_da_decrease_continuation_lifting_budget`).

The group assumes less; the seven statements print as before.

Where it stood: A FIELD MENDED
(`text_da_decrease_continuation_lifting_budget`).

TESTED, by a test outside this tree (test 94): 693 inputs (eleven accumulators,
budgets from `min_int` to `max_int`, nine costs among them `min_int` and
`max_int`): the uses answered are physically those given on all; and the field
as first stated fails on 99 of them, where the compiler's budget is not the
text's in exact integers.

Where it stood: A FIELD MENDED
(`text_da_decrease_continuation_lifting_budget`).

THE COUNT. This unit adds 0 theorems to what the target prints. The target
prints 559, as before.

### The way up of a Switch

Where it stood: THE STATEMENT IS STATED AGAIN.

THE STATEMENT IS STATED AGAIN (in the commit that added it, it had the premise
`arms_not_merged`): `arms_not_merged` goes, and two premises come,
`arms_not_single` (no arm stays, or two that stay have two [Apply_cont]s) and
`merge_fails` (where the arms that stay all go to one continuation, the merge
of their arguments fails).

Where it stood: THE STATEMENT IS STATED AGAIN.

so EVERY RUN THAT THE FIRST STATEMENT COVERED, THE SECOND COVERS, UNDER THE
WIDER CONTRACTS: the second also takes the group `lists` and five more fields
of `switches_up`.

Where it stood: `merge_fails` is a premise about the data of this run.

The tested calls show the two ways the merge fails: on the runs W1 (two
distinct variables) and W2 (the constants 5 and 9, two arms) of a test outside
this tree (t46_merge_fails, of the compiler's text of the calls, copied into
the test); on the controls where the merge succeeds the premise is false. This
shows the patterns; it does not show that the premise, which is over all
answers, holds.

Where it stood: WHAT IT RESTS ON: ONE NEW GROUP, `switches_up`.

a test outside this tree ran 22 of them, the other true by its reading, on its
inputs, and found none false; a test is not a proof;

Where it stood: THE COUNT..

THE COUNT. This unit adds 1 theorem to what the target prints (the second
statement replaces the first, and `arms_not_merged_covered` is new). The target
printed 349 before it and prints 350 with it.

Where it stood: A FIELD MENDED (`ac_set_add`).

A FIELD MENDED. The field `ac_set_add` of the group `switches_up`
(`SimplifySwitchUpContractsSpec.v`), as it stood from the commit "Flambda 2
Rocq: Simplify: the way up of a Switch: one theorem", was FALSE of the
compiler. It said that the set that `Apply_cont_expr.Set.add` answers holds the
one added.

Where it stood: A FIELD MENDED (`ac_set_add`).

Its line of evidence now cites the set's lines (`container_types.ml` 268 to
313, `stdlib/set.ml` 136 to 146), not those of the maps.

Where it stood: A FIELD MENDED (`ac_set_add`).

`rebuild_switch_up` stood under the false claim; `rebuild_switch_stay` and
`rebuild_switch_kept` too (and under the group `merges_up`, mended in the same
unit: the section "The merge of the arms of a Switch"). `switches_up` is now
the same group with this field mended; its other fields remain assumed.
`rebuild_switch_up` prints as before;

Where it stood: A FIELD MENDED (`ac_set_add`).

TESTED, by a test outside this tree on the compiler: 48 adds of an [Apply_cont]
to a set that holds one that compares equal to it and differs only in one of
the two fields (24 each), and the 65 inputs of the earlier test; the mended
field holds on all 113, and the field as first stated fails on the 48.

### The merge of the arms of a Switch

Where it stood: NEW CONTRACTS.

TESTED OUTSIDE THIS TREE, on the compiler and on inputs built by hand: 9 of the
10 fields, none against them; `ac_import_free_names` was not run.

Where it stood: THE COUNT..

THE COUNT. This unit adds 3 theorems to what the target prints. The target
printed 501 before them and prints 504 with them.

Where it stood: THE WITNESSES.

THE WITNESSES, on states built by hand by a test outside this tree: the run W1
of the test t46 (two arms whose arguments have as readings two distinct
variables) has the data premise `distinct_variables` of
`distinct_vars_merge_fails`; the test prints the answer `None` of
`recognize_mergeable_argument` from its copy of the compiler's text (the
extracted text is run only through `rebuild_switch`). Its control C (one
variable in both arms, all names required) is answered `Invariant_argument` by
that copy, and the compiler's and the extracted `rebuild_switch` both rebuild
one [Apply_cont]: the case of `rebuild_switch_merged`. The term alone shows no
merge: with no name required the copy answers `None`, and both still rebuild
one [Apply_cont], by the collapse of `EB.create_switch`. C is one observed
answer and its outcome, not `merge_invariant`, which is over all answers. The
test prints these outcomes; its count of failures does not check them. A run is
a witness, not a proof: one state, those inputs, neither the effects nor the
whole state, nor all the premises together.

Where it stood: A GROUP MENDED; TWO FIELDS MENDED.

A GROUP MENDED. The group `merges_up` (`SimplifySwitchMergeContractsSpec.v`),
as it stood from the commit "Flambda 2 Rocq: Simplify: the merge of the arms of
a Switch", took the readings `R` and `U` INSIDE its field
`ac_import_free_names`: it asked that the free names of an [Apply_cont] read,
by EVERY reading of names, as the model's. That holds of no compiler (where the
model's free variables are none, a reading that names one variable fails it).
So `rebuild_switch_merged` (from that commit), and `rebuild_switch_stay` and
`rebuild_switch_kept` (from that commit and from "Flambda 2 Rocq: Simplify: the
way up of a Switch with a mask rewrite"), were true for want of an instance and
said nothing. The group now takes `R`, `X` and `U`, its field is of those
readings, and the three statements take `merges_up R X U` in the place of
`merges_up X`: their printed premise changes, and they assume less. The group's
other fields are as before, and remain assumed. `distinct_vars_merge_fails`
does not take the group and prints as before. TESTED, by a test outside this
tree, as mended, at the readings of the other tests: 168 [Apply_cont]s built by
hand (with and without arguments, variables, symbols and constants among them,
and none, a push or a pop as trap action), against the model's
`free_variables_of_apply_cont` as Rocq extracted it: the field holds on all,
and with one variable more in the model's list it fails on all. The test
numbers the continuations itself (the converter has no reading of a
continuation; the model's function reads none). Not tried: an argument with a
coercion, an [Apply_cont] made by Simplify on a term.

Where it stood: A GROUP MENDED; TWO FIELDS MENDED.

THE COUNT. This unit adds 0 theorems to what the target prints. The target
prints 559, as before.

Where it stood: A GROUP MENDED; TWO FIELDS MENDED.

TWO FIELDS MENDED. The fields `alias_set_singleton` and `alias_set_find_best`
of the group `merges` (`SimplifySwitchMergeContractsSpec.v`), as they stood
from the commit "Flambda 2 Rocq: Simplify: the merge of the arms of a Switch",
said what `Alias_set.singleton` of every simple and `Alias_set.find_best` of
every set answer, at every state.

Where it stood: A GROUP MENDED; TWO FIELDS MENDED.

The group assumes less; the theorem prints as before.

Where it stood: A GROUP MENDED; TWO FIELDS MENDED.

THE COUNT. This unit adds 0 theorems to what the target prints. The target
prints 559, as before.

### The way up of a Switch with a mask rewrite

Where it stood: HOW MUCH IS LEFT OUT.

HOW MUCH IS LEFT OUT, on the same runs (a table of reach, version 10, a count
outside this tree): of the 1926 arms that `rebuild_arm` meets, 589 have a
rewrite that does not read as a mask and 382 a shortcut (359 have no rewrite,
978 a mask, of which 15 drop an argument); of the 925 calls of
`rebuild_switch`, the compiler merges the arms in 47.

Where it stood: WHAT IT RESTS ON: ONE NEW GROUP, `kepts`.

A test outside this tree (test 62) ran it on 520 rewrites built by hand with
the compiler's `Apply_cont_rewrite.create`, with both answers, and found none
against it; it compares the booleans returned only, not the fuel, the state
after or the effects, and it was not run on rewrites of real terms.

Where it stood: THE COUNT..

THE COUNT. This unit adds 1 theorem to what the target prints. The target
printed 504 before it and prints 505 with it.

Where it stood: REACH.

On runs of Simplify on the tree's test units (a count outside this tree: a
table of reach, version 10, row rebuild_switch_kept, at the default flags, 975
units simplified), the premises that a run decides hold together on 324 of the
925 calls of `rebuild_switch` (5 of them with a mask that drops an argument);
`uacc_relates` and the model's premises in `switch_data_described`
(`arm_starts`, `arm_not_taken`) are decided by no run there, and
`merge_fails_kept`, the readings of the environments of all but three arms and
`uacc_names` only in part. (The count reads the extra arguments of a rewrite at
every use that the rewrite records, as `rewrite_mask` asks.)

### The way down of a `Let`

Where it stood: THE PREMISES: WHAT THE `Let` ASKS OF ITS RUN, (b) AND (c).

What a test decides of `typing_env_fits` on a test call: that the environment
is well formed, that its types are well formed, and that no name has an
obviously bottom type; not that its levels agree, nor that it is kinded.

Where it stood: THREE NEW GROUPS OF CLAIMS: THE SIX NEW CLAIMS WERE TESTED;
WHAT RUNS OF THE COMPILER SHOW.

THE SIX NEW CLAIMS WERE TESTED OUTSIDE THIS TREE, ON STATES BUILT BY HAND (test
66). The repeated field is not of that test. NOT A RUN OF SIMPLIFY ON A TERM. A
test that a function runs as its text compares the compiler's function with the
OCaml extracted from the text, on the inputs tried; the extracted function
calls the extracted texts of what it calls, so an agreement is of all of them
together. THE COMPARISON. AN AGREEMENT IS ONE OF TWO THINGS: both return the
same value, or BOTH RAISE THE SAME EXCEPTION. For `simplify_let` and
`simplify_named` each of the two runs in a process of its own, for 30 seconds
at most, and the same value is: the two values, written out with their
closures, are the same bytes, or are not the same bytes and, read back, are the
same word for word. THE SECOND CASE DID NOT OCCUR: every pair of values that
the two returned in those processes was the same bytes. For the two functions
of the accumulator the two run in one process, and the same value is: the same
word for word. The same exception is: the two print as the same string (every
fatal error of the compiler prints as one). ONLY WHAT A CALL RETURNS OR RAISES
IS COMPARED, not the state that it leaves. A call that does not end is no
agreement; in a process of its own it is counted apart, as no answer, and there
was none. So only calls that return or raise enter the comparison. THE LIMITS
OF THAT TEST: one accumulator, at the toplevel of a unit, and those that the
compiler's functions answer from it; patterns of one variable; no set of
closures, no static constants and no `Rec_info` as a defining expression; the
function for the bodies of functions is never called.

Where it stood: THREE NEW GROUPS OF CLAIMS: THE SIX NEW CLAIMS WERE TESTED;
WHAT RUNS OF THE COMPILER SHOW.

WHAT RUNS OF THE COMPILER SHOW, of the premises that a run decides. By a count
outside this tree (version 10 of the table of reach, row simplify_let), on runs
of the compiler's Simplify on the test units of its tree, default flags: 19795
`Let`s checked (this count, and 14800 and 19770 below, as version 21 of the
table of reach gives them, with the bound 33000 on the checker's work in a
unit); the checker reports no failure among its selected checks on 14800. Where
one failed, the pattern was not one variable (a static pattern, or a set of
closures), or the count could not read the environment (a type that the model
has not). The environment that goes to the body knows every name that the
environment given knows on all 19770 that reach the body, and the uses of each
continuation in the accumulator of the result are those of the accumulator
given on the same 19770. `simplify_named` answered `Rewritten` on none of the
answers seen. NOT CHECKED BY THAT COUNT: that the levels of the environment
after agree and that its aliases are kinded (two parts of `typing_env_fits`);
the two parts of `typing_env_kept` on types and kinds; `terms_kept`;
`let_starts_all`; what the term kept does (`named_as`, `named_no_value`);
anything of `kept`, which is an argument; what the body asks of its own run;
the claims. A PREMISE THAT IS OF EVERY FUEL AND EVERY STATE, or of every start,
is not shown by a count of calls: the count shows what was observed on them.

Where it stood: Reach is not shown for the other statements.

By the count above, on runs of Simplify on the tree's test units the cited
checker reports no failure among its selected checks on 14800 of the 19795
`Let`s that it checked (of 22501; 14800 and 19795 as version 21 of the table of
reach gives them, with the bound 33000 on the checker's work in a unit); it
does not check `named_as`, `named_no_value`, `let_starts_all`, `kept`,
`terms_kept`, two parts of `typing_env_fits`, two parts of `typing_env_kept`,
nor what the body asks of its own run. It counts no claim of the groups. THE
COUNT IS OF THE FIRST STATEMENT, on every `Let`. Of what the second asks of the
defining expression (`binary_named_asks`) it checks that the pattern is one
variable, and nothing else.

### A witness for premises of the way down of a `Let`

Where it stood: WHAT THIS DOES NOT SHOW.

a test decides parts of them on the calls tried, and

Where it stood: WHAT THIS DOES NOT SHOW.

or by the tests

Where it stood: THE COUNT..

THE COUNT. This unit adds six theorems to what the target prints. The target
printed 552 before them and prints 558 with them.

### The equations on the parameters at a use

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
then prints 199 theorems.

### The parameters of a continuation, defined

Where it stood: THE THREE NEW GROUPS.

the compiler's function and the OCaml that Rocq extracts from the text answered
the same, word for word, in two runs: 224 inputs on environments that were few
distinct values, then 132 inputs on 11 environments that are each another
value; in 5 of the 132 neither returns.

Where it stood: THE THREE NEW GROUPS.

tested on 15 folds.

Where it stood: THE THREE NEW GROUPS.

tested on 120 parameters.

Where it stood: WHAT IT RESTS ON.

which came with the binding.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 272 before it and prints 273 with it.

### The model's join for runs, and the exits of a body at a join

Where it stood: WHY THE RUNS ARE A PARAMETER.

of the join as the compiler has since changed it,

Where it stood: WHICH JOIN.

Tested outside this tree (test 75): the default is the binary join at
`-Oclassic`, `-O2`, `-O3` and with no such flag; and on two instances built by
hand the model's meet answers the type that the compiler's meet answers with
the flag at n-way, the new variables renamed, and not the type that it answers
with the flag at binary or at checked.

Where it stood: THE COUNT..

THE COUNT. This unit adds 19 theorems to what the target prints. The target
printed 273 before them and prints 292 with them.

Where it stood: THE COUNT..

THE COUNT. This pair adds 2 theorems to what the target prints. The target
printed 299 before them and prints 301 with them.

Where it stood: ONE RULE FOR VALUATIONS IN RANGE: of the range of the target.

IT FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no
file of this folder: THE JOIN BRINGS INTO THE TARGET, UNDER ITS OWN NAME, A
VARIABLE THAT THE USES KNOW and that the source does not know, and the analysis
has no definition for it (the imported variables of the model's
`types/join/FlambdaJoinEnv.v`).

Where it stood: ONE RULE FOR VALUATIONS IN RANGE: of the range of the target.

Tested outside this tree, on inputs built by hand: where both of two uses know
the variable, the target knows it and the analysis has no definition for it on
6 of 6 inputs; where one of the two uses knows it, on 4 of 12 inputs, and on
the other 8 the target does not know it. THE COMPILER'S N-WAY JOIN BRINGS
VARIABLES IN ON UNITS OF THE TREE'S TESTS. A count outside this tree (version
16 of the table of reach: runs of the compiler's Simplify on those units UNDER
THE FLAG OF THE N-WAY JOIN, which is not the compiler's default; no input built
by hand): the compiler's join of the uses of a continuation defines in its
result a variable of the environments joined at 502 of 2516 joins at the
default flags and at 724 of 3133 at `-O3`; at 41 of the 3133, and at none of
the 2516, it brings in a variable, with an equation, that some and not all of
the environments joined know. IT IS A COUNT OF WHAT THE COMPILER'S JOIN
DEFINES, NOT OF WHETHER THE ANALYSIS HAS A DEFINITION: that was not counted;
and nothing was counted of the binary join, the compiler's default, of which
the model has no text.

Where it stood: THE COUNT..

THE COUNT. The two pairs add 4 theorems to what the target prints. The target
printed 431 before them and prints 435 with them.

Where it stood: THE RULE WHERE THE JOIN BRINGS IN A VARIABLE THAT THE USES
KNOW: WHAT WAS COMPUTED.

WHAT WAS COMPUTED OF THE MODEL'S OWN JOIN, not proved, in no file of this
folder, on inputs built by hand: where both of two uses know the variable,
everything that the new premise asks holds of the answer of the model's join on
6 of 6 inputs (the analysis has no definition there, so what is asked of
definitions asks nothing); where one of the two uses knows it, on the 4 of 12
inputs on which the target knows the variable the second thing fails at the
other use, which is not bottom.

Where it stood: THE RULE WHERE THE JOIN BRINGS IN A VARIABLE THAT THE USES
KNOW: WHAT WAS COUNTED.

WHAT WAS COUNTED AT THE COMPILER'S N-WAY JOIN, outside this tree, is of three
things of the compiler that are LIKE three of the things asked of each use.
THEY ARE NOT THESE PREMISES, AND THE COUNTS ARE NO BOUNDS ON WHERE THE PREMISES
HOLD: the second thing counted can fail where the premise holds (the variable
may have a definition in the analysis, which was not counted), and the third
was not decided at some uses. (The notes of version 17b of the table of reach:
runs of the compiler's Simplify on 1021 units of the tree's tests under the
flag of the n-way join, which is not the compiler's default; no input built by
hand.) The joins of the uses of a continuation are 2516 at the default level
and 3133 at `-O3`; their uses that are not bottom are 2516 (one at each join)
and 3720. "The use knows every variable that the source knows": at every one of
those uses. "Every variable that the join brings into its result under its own
name is known to the use": at 2516 of 2516 and at 3673 of 3720; IT FAILS at 47
uses, of 41 joins, all at `-O3`: there the second thing asked fails unless the
analysis has a definition for the variable, which was not counted. "Every
variable that the join makes has a simple at the use": at 2516 of 2516 and at
3714 of 3720; not decided at 6 uses, of 2 joins. All three at every use that is
not bottom: at 2516 of 2516 joins and at 3091 of 3133. NOT COUNTED: that a
constant of a definition is in range; that the target knows no other variable
(one that a meet of the last phase of the join defines: whether that can be is
not known here); the contract; anything of the binary join.

Where it stood: A CLOSED WITNESS OF THE PREMISES OF THAT RULE: WHAT THE WITNESS
DOES NOT SHOW.

AND THE MODEL'S OWN JOIN DOES NOT ANSWER THIS TARGET ON THESE INPUTS: computed
and not proved, in no file of this folder, the model's join answers there a
target that does not know the variable, with the compiler's choices and with
the repaired ones, with the variable to avoid or with none (the use knows
nothing of the variable but its kind).

Where it stood: THE COUNT..

THE COUNT. The two pairs add 6 theorems to what the target prints. The target
printed 563 before them and prints 569 with them.

### The environment of a use

Where it stood: THE TWO NEW GROUPS.

on 495 uses the compiler's functions and the text answered the same.

Where it stood: THE TWO NEW GROUPS.

the compiler's functions and the OCaml that Rocq extracts from the texts
answered the same on 99 inputs (in 22 neither returns) and on 55 inputs (in 12
neither returns). Not seen: a replay history made by a pass of Simplify.

Where it stood: THE COUNT..

THE COUNT. This unit adds two theorems to what the target prints. The target
printed 292 before them and prints 294 with them.

### The parameters at the unknown types of their subkinds

Where it stood: THE TWO NEW GROUPS.

EACH OF THE THREE FIELDS IS TESTED ON INPUTS BUILT BY HAND (a test outside this
tree, test 61), not on a run of Simplify on a term.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 294 before it and prints 295 with it.

### The environment of a handler, where no join is made

Where it stood: THE TWO NEW GROUPS.

tested once, there.

Where it stood: THE TWO NEW GROUPS.

The two fields that are not the repeat are TESTED ON INPUTS BUILT BY HAND (a
test outside this tree, test 61), not on a run of Simplify on a term; for
`DE.with_join_analysis` the test is with no analysis only, and it HAS NO
CONTROL.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 295 before it and prints 296 with it.

### The environment of a handler, for one inlinable use

Where it stood: THE THREE NEW GROUPS.

tested once, there.

Where it stood: THE THREE NEW GROUPS.

The five fields that are not repeats are TESTED ON INPUTS BUILT BY HAND (a test
outside this tree, test 61), not on a run of Simplify on a term.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 296 before it and prints 297 with it.

Where it stood: A SECOND THEOREM: REACH ON COMPILER RUNS.

A count outside this tree (version 8 of the table of reach, row
`compute_handler_env_one_use`, whose premises this statement shares): at the
default flags, 2454 calls of the function in this case, of which 2357 are calls
where no premise that a run decides fails; at -O3, 2613 and 2514. The premises
about the calls made inside are not decided there, and the table has no count
of the conclusion.

Where it stood: A SECOND THEOREM: REACH ON COMPILER RUNS.

and what is said there of what was checked and of what is outside holds here,
word for word.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 435 before it and prints 436 with it.

### The join at a join point

Where it stood: REACH.

A count outside this tree (version 8 of the table of reach, row
`compute_handler_env_join`): the table has no row for `join`; its row of the
caller where a join is made has, at the default flags, 2516 calls, of which
2234 are calls where no premise of the caller's statement that a run decides
fails (3133 and 2783 at -O3). The premises about the calls made inside, and so
the four premises of this statement, are not decided there.

Where it stood: WHICH PREMISES: (4).

THE RUNS OF THE COUNT ABOVE MADE THE BINARY JOIN: they had no flag for the
join, and

Where it stood: WHICH PREMISES: (4).

a test outside this tree, test 75, read the default at `-Oclassic`, `-O2`,
`-O3` and with no such flag: the binary join at each

Where it stood: THE NEW GROUP.

BOTH FIELDS ARE TESTED ON INPUTS BUILT BY HAND, not on a run of Simplify on a
term. Of the second: three triples of getters that agree on the uses given; the
three answers are the same AS PRINTED (a printed projection: each new variable
named by its place, the lines of the extension and the allowed names sorted),
and ONE COUNTER SHARED BY THE THREE GETTERS is at three times the number of the
uses (the total: not the calls of one getter, nor those on one use). THE TEST
IS NOT OF THE PREMISE AS STATED (two getters that end with the same state, from
every state); and a test of some triples does not show the claim of every
triple.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 429 before it and prints 430 with it.

### The environment of a handler, made from the environment of the fork

Where it stood: REACH ON COMPILER RUNS.

A count outside this tree (version 8 of the table of reach, rows
`compute_handler_env_join` and `compute_handler_env_no_join`, which split the
calls of this case): where a join is made, 2516 calls at the default flags, of
which 2234 are calls where no premise that a run decides fails (3133 and 2783
at -O3); where none is made, 386 and 377 (that row is of the statement with the
premise on the flag). The premises about the calls made inside are not decided
there.

Where it stood: REACH ON COMPILER RUNS: OUTSIDE, by the premises.

In test runs outside this tree at the default flags a use has another number of
argument types than there are parameters on 134 calls of the case of a join and
on 4 of the case without, each of them a call for a recursive continuation.

Where it stood: REACH ON COMPILER RUNS: OUTSIDE, by the premises.

THE RUNS OF THE COUNTS ABOVE MADE THE BINARY JOIN: they had no flag for the
join.

Where it stood: THE NEW GROUP.

TESTED ON INPUTS BUILT BY HAND (three functions, the argument `accumulate`
absent, true and false: the same outcome as the function alone in 9 of 9, the
function called once; one control differs; only the branch with no timer was
exercised); not a run of Simplify on a term.

Where it stood: THE COUNT..

THE COUNT. This unit adds one theorem to what the target prints. The target
printed 430 before it and prints 431 with it.

### The forms of the statements on expressions

Where it stood: `SimplifyExprFormsSpec.v` HAS NO THEOREM: `acc_always`.

At `acc_always`, which holds of every accumulator, the form is that of before.

Where it stood: ONE NEW CLAIM.

(tested outside this tree, on 8 terms built by hand)

Where it stood: THE COUNT..

THE COUNT. This commit adds no theorem to what the target prints. The target
prints 559, as before.

### The model's statements about a primitive, said of its run

Where it stood: THE COUNT..

THE COUNT. The files of this section add forty theorems to what the target
prints. Of the twenty-nine beside what is now
`deprecated/simplify/FlambdaSimplifyPrimitivesSpec.v`, twenty-eight came
together: seventeen of `FlambdaModelPrimitiveRunsProofs.v`, two of
`FlambdaModelResultTypesFitProofs.v`, three of
`FlambdaModelArgumentFitsProofs.v`, one of
`FlambdaModelKindMismatchRunsProofs.v` and five of
`FlambdaModelArgumentInTermsProofs.v`. The target printed 224 before them and
prints 252 with them. One came after, of
`FlambdaModelUnaryPrimitiveRunsProofs.v`: the target printed 253 before it and
prints 254 with it. Eight more are of the model's heap: five of
`FlambdaModelBlockLoadRunsProofs.v` and three of
`FlambdaModelBlockSetRunsProofs.v`. The target printed 363 before them and
prints 371 with them. Three more are of the model's heap too, of
`FlambdaModelImmutableLoadRunsProofs.v`. The target printed 560 before them and
prints 563 with them.

### Closed instances of the model's statements about a primitive

Where it stood: THE CLOSED INSTANCES, first paragraph.

the first file imports that pair no more:

Where it stood: THE COUNT.

THE COUNT. This commit adds no theorem to what the target prints. The target
prints 517, as before.

### The aliases of a `Simple`, in the model

Where it stood: THE DEFINITIONS.

, which the model did not have

Where it stood: THE COUNT.

THE COUNT. This commit adds three theorems to what the target prints. The
target printed 269 before them and prints 272 with them.

### An environment with aliases in which meets may be made

Where it stood: the paragraph "It names the model".

IN THE COMMIT THAT ADDS THE PAIR NO OTHER FILE OF THIS FOLDER IMPORTS IT, so no
theorem about Simplify uses it there.

Where it stood: THE COUNT.

THE COUNT. This commit adds one theorem to what the target prints. The target
printed 350 before it and prints 351 with it.

### A variant of a term, in the model

Where it stood: first paragraph, "These three theorems are what was lacking".

These three theorems are what was lacking to carry a conclusion from a variant
to the term that was given.

Where it stood: THE THEOREMS, `alpha_numbers_in_range`.

; the model had it of a term and its renaming

Where it stood: THE COUNT.

THE COUNT. This commit adds three theorems to what the target prints. The
target printed 356 before them and prints 359 with them.

### Steps of the model's typing environment that keep `typing_env_fits`

Where it stood: first paragraph, its last sentence.

IN THE COMMIT THAT ADDS THE PAIR NO OTHER FILE OF THIS FOLDER IMPORTS IT, so no
theorem about Simplify uses the four there.

Where it stood: THE COUNT.

THE COUNT. This commit adds four theorems to what the target prints. The target
printed 359 before them and prints 363 with them.

### The environment of a use with declared parameters

Where it stood: first paragraph, its last sentence.

IN THE COMMIT THAT ADDS THE PAIR NO OTHER FILE OF THIS FOLDER IMPORTS IT, so no
theorem about Simplify uses the three there.

Where it stood: THE COUNT.

THE COUNT. This commit adds three theorems to what the target prints. The
target printed 537 before them and prints 540 with them.

### Tests of two conditions of `typing_env_fits`

Where it stood: first paragraph, "The other part ... had no test".

The other part, `levels_agree`, and `aliases_kinded` had no test.

Where it stood: first paragraph, its last sentence.

IN THE COMMIT THAT ADDS THE PAIR NO OTHER FILE OF THIS FOLDER IMPORTS IT, so no
theorem about Simplify uses the eleven there.

Where it stood: THE COUNT.

THE COUNT. This commit adds eleven theorems to what the target prints. The
target printed 418 before them and prints 429 with them.

### `try_to_reify`, from the states that listed calls reach

Where it stood: WHAT WAS NOT CHECKED.

a test program that is outside this tree gives counts (on the 1021 `.fl` units
of the tests and on the 79 units of the standard library); they are
observations of runs under that program's own conversion of the compiler's
values, and they prove no premise.

### The arm of a primitive of `simplify_named` calls `try_to_reify`

Where it stood: HOW IT WAS CHECKED, BY AN INDEPENDENT READING.

versions, which had four of the nine files (the walk and the two joined
theorems), at its date;

Where it stood: HOW IT WAS CHECKED, BY AN INDEPENDENT READING, last sentence.

which brought the other five files

### `try_to_reify` keeps the term, from the states that listed calls reach

Where it stood: WHAT WAS NOT CHECKED.

The counts of the section "Reification, where it keeps the term" are of what
`T.reify` answered at each call of a run; they are of no level of this nest.

### Files that have one line each

Where it stood: THE FUNCTIONS OF THE FILES BELOW.

at the commit that added the files

Where it stood: THE INDUCTION OVER A TERM WITH THE CASE OF A `Let_static` THAT
BINDS NO CODE, "WHERE THE CASES FIT TOGETHER".

(by a count on the standard library and the tests, only where the `Let_cont` is
not at the top level of the unit; at 45 of 10212 calls of the form of a single
inlinable use in the standard library)

Where it stood: THE INDUCTION OVER A TERM WITH THE CASE OF A `Let_static` THAT
BINDS NO CODE, last sentence before the list.

For the kept form, the conditions asked of the handler's environment are not
tested on such a run.

### How it is checked

Where it stood: paragraph WHY.

and the target then loaded every Spec file of this folder before it printed a
theorem (what it loads now: HOW LONG IT TAKES, below). So the text of a theorem
changed when a new file of the folder loaded a file that the older ones did
not. It happened once: when `FlambdaPortIntArithOtherSideResultSpec.v` came,
which loads the ported `Simplified_named.v`, 7 of the 30 theorems that were
here printed, in 27 lines in all, `decl.Simplified_named.` where they had
printed `Simplified_named.`, and no file of theirs had been touched. In a text
of before that file, `Simplified_named.X` is the declared one; in a text of
after it and before the flag, it is the ported one.

Where it stood: paragraph WITH THE FLAG THE TEXT OF A THEOREM IS NOT TO DEPEND.

WHAT WAS TRIED when the flag came, on the 37 theorems of that day: (1) the 30
theorems of the five pairs of files that were here before
`FlambdaPortIntArithOtherSideResultSpec.v` print the same text, line for line,
with that file loaded and without it; (2) each of the 37 prints, word for word,
the text that it printed without the flag, with each name written longer: the
name of before is the end of the name of after, and Rocq, asked in the same
place for the name of before (`Locate`), answers the name of after. THAT IS A
TRIAL OF ONE DAY'S FILES, and no proof about Rocq's printer.

Where it stood: paragraph FROM WHICH COMMIT TWO TEXTS.

FROM WHICH COMMIT TWO TEXTS OF THE TARGET CAN BE COMPARED LINE FOR LINE: from
the commit that set the flag (the commit that brought this paragraph). A text
that the target printed before it has short names. Do not compare it line for
line with a later one: print both with the tool of the later commit, or compare
word for word as in (2).

Where it stood: paragraph HOW LONG IT TAKES, AND WHAT THE TARGET LOADS.

HOW LONG IT TAKES, AND

Where it stood: paragraph HOW LONG IT TAKES, AND WHAT THE TARGET LOADS.

UNTIL THE COMMIT THAT BROUGHT THIS PARAGRAPH that file required every Spec file
of the folder (176 of them at that commit, two of them long lists of calls).

Where it stood: paragraph WHAT THE TARGET LOADS, after "The selected
proposition definitions".

In the reported run the 126 check files selected from 1 to 62 Specs each, and
the 657 theorems printed the same bytes as before. This is not a general proof
about Rocq's printer.

Where it stood: paragraph THE TIMES.

THE TIMES, with the port's real build already made, each as it was measured.
BEFORE THAT COMMIT: 42 minutes 17 seconds, when the commit before it was
checked: a run of the whole target in a new work tree of that commit, after the
real build was made there. WITH IT: 26 minutes 30 seconds, ONE RUN IN SCRATCH
BEFORE THE COMMIT: the whole target in a work tree of the commit before, with
the script of the commit that brought this paragraph, but for lines of
comments, after the real build was made there, on the same machine at another
hour and under another load. In that run the files compiled in about 21 minutes
(the commit does not change that step), and the check of the theorems took
about 6 minutes.

### For the next file

Where it stood: item DO NOT GIVE A SHORT NAME TO A WHOLE PORTED FILE.

(17 seconds and 4.7 megabytes in the compiled file, when it was tried)

## History that left the comments of the .v files

- `simplify/against_model/FlambdaModelParamsDroppedSpec.v`: the relation
  `params_dropped` is the relation `drops` of
  `rewrites/params/FlambdaUnusedParamsProofs.v`, written again in this file,
  rule for rule, so that it could be reviewed.
- `simplify/against_model/FlambdaModelTagsReadSpec.v`: before `tags_read` there
  was a first candidate property. Where the join of environments records, for
  the case of a block, that a variable is the tag of `x`, the candidate asked,
  at the top of the type of `x` only, that the relation hold where `x` holds no
  immediate. A meet copies the type of `x`, with that record, into a case of the
  type of another name, and there the candidate asked for the relation even
  where `x` holds an immediate. `tags_read_meet_witness_statement` in
  `simplify/against_model/FlambdaModelTagsReadInstancesSpec.v` is of that meet.
- `simplify/against_model/SimplifyApplyCorrectSpec.v`, `ak_unknown_types` and
  `ak_exn_arity`: in an earlier form these claims said that the types given
  correspond, in the model, to the unknown types of their kinds. A test outside
  the tree found that false at every call that it ran: a nullable value
  corresponds to `unknown_with_subkind`, the bucket of an exception (the
  exception value that its handler receives) is not null, and a result may have
  a subkind, which says more of a value than its kind.
- `simplify/against_model/SimplifyApplyCorrectSpec.v`,
  `typed_call_use_statement`: its first form did not have the premise that no
  type of the list `ts` is obviously bottom, and it was false: with a bottom
  type among them, the environment of the use could fail the condition
  `typing_env_fits`.
- `simplify/against_model/SimplifyContractsSpec.v`, `make_variable`: a test
  outside the tree ran the compiler's `DA.add_variable` on generated types
  without the premise `must_be_singleton ty_m = Some None`. It found the case of
  a type that is no alias but allows one constant only: there the compiler
  records an alias to the constant. The field `make_variable_of_one_constant`
  states that case.
- `simplify/against_model/SimplifyJoinEquationsStatesSpec.v`: the order of the
  calls of the loop of `add_equations_on_params` required by `loop_asks_calls`
  and `loop_adds_no_name_calls` was taken from an earlier form of these
  statements, which the tree does not have, and was not checked again against
  the compiler's text.
- `simplify/against_model/SimplifyJoinEquationsStatesSpec.v`: the premises
  `meet_terms_calls` and `equation_terms_calls` say that the meet and the
  equation keep the simples at the normal name mode: what may occur in terms
  before the call still may after it. They were once part of the claims that the
  statements took at every state with `ok`, each for one correspondence between
  the compiler's environment and the model's. The claim `meet_witness_ok`
  (`simplify/against_model/SimplifyEnvironmentsPortSpec.v`) had that part, and
  `equation_ok` (`simplify/against_model/SimplifyEquationClaimsPortSpec.v`) has
  it; the statements came to take `equation_sound_claims`, which does not have
  it, in place of `equation_ok`. The file now asks the two premises of the calls
  of its first statement only, for every such correspondence.
- `simplify/against_model/SimplifyJoinEquationsStatesSpec.v`, the CR at
  `meet_adds_no_name_calls`: its evidence was in the old head of
  `simplify/against_model/SimplifyTypingEnvContractsSpec.v`. There an instance
  computed for that file, and not in the tree, was described: a type that refers
  to no name but has two cases, in an environment without an extension. A run of
  the compiler on it, outside the tree, under the flag of the n-way join, found
  that `T.meet` answered an environment with each of two new variables at two
  binding times; with the heavy checks of the invariants on, `T.meet` did not
  return ("Cannot rebind").
- `simplify/against_model/SimplifyJoinHandlerNoJoinStatesSpec.v` and
  `simplify/against_model/SimplifyJoinHandlerNoJoinMachineSpec.v`: the premise
  of `handler_no_join_machine_statement` was written before its proof, and no
  definition of the two files was changed for the proof. After the proof was
  first made, two definitions of
  `simplify/against_model/SimplifyJoinUnknownTypesMachineSpec.v` that the
  premise names were changed: the claim of an equation was taken without its
  part that what may occur in terms is kept (the simples at the normal name
  mode), and the premise on the calls for the parameters given the unknown types
  came to ask that part of each of its equations (`gequation_terms_calls`). The
  statement was proved with them by the same text of proof.
- `simplify/against_model/SimplifyJoinHandlerOneUseJointExample.v`: the line
  numbers that the head comment cites for the functions of the compiler that the
  example stands for (`Variable.create` in `identifiers/int_ids.ml`,
  `Bound_parameter.name` in `bound_identifiers/bound_parameter.ml`,
  `DE.with_replay_history` in `simplify/env/downwards_env.ml`, all under
  `middle_end/flambda2/`) were taken from the compiler's files at commit
  5081ad25a3.
- `simplify/against_model/SimplifyLetContDownProofs.v`, the proof of
  `let_cont_down`: section 2 of the file is, byte for byte, section 2 of
  `SimplifyLetContStepStatesProofs.v`, a proof of the step in an earlier form.
  The old comment gives only the name of that file, which the tree does not
  have.
- Sixteen files had, after a line of equals signs part of the way down, a
  comment which said that the part from there to the end was the file as it was
  before the part above the line was put in it. The line of equals signs still
  marks the place. The files, all in `simplify/against_model/`, are
  `SimplifyBindingFullyStatesProofs.v`, `SimplifyBlockSetBoundStatesProofs.v`,
  `SimplifyBoxTagBindsStatesProofs.v`, `SimplifyBoxTagCorrectStatesProofs.v`,
  `SimplifyIsIntBindsStatesProofs.v`, `SimplifyIsIntGetTagStatesProofs.v`,
  `SimplifyJoinDefineStatesProofs.v`, `SimplifyJoinHandlerNoJoinStatesProofs.v`,
  `SimplifyJoinHandlerOneUseStatesProofs.v`,
  `SimplifyJoinUnknownTypesStatesProofs.v`,
  `SimplifyMutableLoadBoundStatesProofs.v`,
  `SimplifyOpaqueIdentityStatesProofs.v`, `SimplifyPhysBoundStatesProofs.v`,
  `SimplifyPhysFullyStatesProofs.v`, `SimplifyReinterpTaggedInt64StatesProofs.v`
  and `SimplifyUnaryArithKnownStatesProofs.v`.
