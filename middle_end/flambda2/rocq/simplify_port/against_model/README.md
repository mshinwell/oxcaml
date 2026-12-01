# The port of Simplify against the model

The .v files are the authority. The words here are a guide and are not
reviewed line by line.

This folder holds statements, proved by Rocq, that say of a PORTED function
of Simplify what a Spec file of THE MODEL says must hold. The model is the
rest of `middle_end/flambda2/rocq/`: its own types and semantics, and, in
its `*Spec.v` files, what Simplify may do. The port is the compiler's
Simplify itself, function by function (`../README.md`). A statement here
joins the two.

ONE PAIR OF FILES HERE IS NOT ABOUT THE MODEL:
`FlambdaPortListClaimsSpec.v` and `FlambdaPortListClaimsProofs.v` say
that two claims of this folder about OCaml's `List` follow from two
contracts of the port (the section "Two claims about OCaml's List follow
from two contracts of the port"). They are here because the claims are
definitions of this folder.

A SECOND PAIR NAMES NOTHING OF THE MODEL:
`FlambdaPortIntArithExactlyKernelSpec.v` and
`FlambdaPortIntArithExactlyKernelProofs.v` say what the port's check of
the possible results returns on the set of one number (the section "What
the port's check returns on the set of the one number"). It is about the
port alone, and it is the piece that the theorems of the section "What
the ported Simplify returns where its table answers Exactly" need.

A THIRD PAIR NAMES NOTHING OF THE MODEL:
`FlambdaPortIntArithBothKnownSpec.v` and
`FlambdaPortIntArithBothKnownProofs.v` say what the ported `simplify`
returns where each of its two arguments has one known number (the
section "What the ported Simplify returns where both arguments have one
known number"). It is about the port alone.

A DIRECT PROOF THAT SIMPLIFY IS RIGHT, FUNCTION BY FUNCTION. The files
whose names begin `Simplify` are for theorems that say of a function of
Simplify, ONE theorem for the whole function, that what it returns
reads as a rewrite that is right in the model's sense (the section "A
direct proof: the interface"). The first is of the arithmetic of tagged
immediates (the section "The arithmetic of tagged immediates is
right"); the second of physical equality (the section "Physical
equality is right"); then four of unary primitives (the section "Four
unary primitives are right outside relations"); and two of the function
that reads the simples of a term (the section "The simples of a term
are read right"), which give the premises `argument_type` of the
others; one of the comparison of tagged immediates (the section
"The comparison of tagged immediates is right"); and thirty-six of the
unary primitives of which Simplify records the kind only, one of them
of the dispatcher of the unary primitives (the section "The unary
primitives that record a kind, and the dispatcher"); and one of the
dispatcher of the binary primitives (the section "The dispatcher of
the binary primitives").
One theorem is of `DA.add_variable`, where Simplify gives the variable
of a `Let` its type (the section "The binding of the variable of a
result").
Four say of the binary primitives what the model's rules for a `Let`
take, on runs of the defining expression (the section "The binary
primitives, for the `Let`").
EIGHTY-THREE FILES NAME THE MODEL ONLY: those whose
names begin
`FlambdaModel` are lemmas of the model that such a theorem needs. They
are here until the model's own folder takes them. Seven of them are the
model's rules for exits and for a call that is kept (the section
"The model's rules for exits"),
which the theorems about expressions rest on: 214 theorems about the
model, and nothing about Simplify.

THE THEOREMS ABOUT EXPRESSIONS have another form, because Simplify's
functions on expressions take the rest of the work as a function (a
callback): the theorem says that a callback which gives a property on
return, for every input of the kind that the statement describes,
makes Simplify's function give that property on return. The first two
are of an `Apply_cont` (the section "Apply_cont: the way down and the
way up"); the third is of the way down of a `Switch` (the section "The
way down of a Switch"), with two lemmas of the model. Two more are of
the way up of an `Apply_cont` where arguments are dropped or a
shortcut is followed, with three theorems on the premises about `good`
of the way down (the section "Apply_cont: arguments dropped and
shortcuts"). One is of the way up of a `Switch` (the section "The way
up of a Switch"). One theorem is of a loop of `Join_points.v`, which
is no function on expressions and has the form of the theorems of the
primitives (the section "The equations on the parameters at a use").
One is of the definition of the parameters of a continuation in an
environment, in the form of the theorems of the primitives (the
section "The parameters of a continuation, defined"). Sixteen files of
the model are about the RUN of the defining expression of a primitive,
for the theorems that carry a result to its `Let` (the section "The
model's statements about a primitive, said of its run"): twelve say
the model's statements about a primitive of that run, and four are
about the runs of the load and of the store of a field of a block.

`FooSpec.v` has the statements, and the definitions that they need;
`FooProofs.v` has the proofs. A `Spec` file is to be reviewed. Of a
`Proofs` file only this is to be read: that each theorem has the statement
of its name. NOT EVERY `.v` FILE OF THE FOLDER IS OF ONE OF THE TWO
KINDS: twenty-five have a name that ends neither `Spec.v` nor
`Proofs.v`. `SimplifyTactics.v` has lemmas of the monad's rules, two
lemmas about the group `makers`, and tactics, and no statement;
`SimplifyDefineVariableLemmas.v` has one lemma about the text of
`define_variable0`, and no statement. The other twenty-three, by the
ends of their names: six `Instances.v` or `Instance.v`
(`FlambdaModelCallsInstances.v`, `FlambdaModelExitsInstances.v`,
`FlambdaModelParamsDroppedInstances.v`,
`FlambdaModelParamsKeptInstances.v`,
`FlambdaModelPrimitivesInstances.v`,
`FlambdaModelUnsignedCompareInstance.v`); three `Lemmas.v`
(`SimplifyIntArithTaggedBindsFullyLemmas.v`,
`SimplifyIntCompTaggedBindsFullyLemmas.v`,
`SimplifyPhysEqualBindsFullyLemmas.v`); six `Example.v`
(`SimplifyBindingFullyJointExample.v`,
`SimplifyBindingJointExample.v`,
`SimplifyNamedReifyBindsJointExample.v`,
`SimplifyPhysEqualJointExample.v`, `SimplifyReifyBindsJointExample.v`,
`SimplifyStatesJointExample.v`); two `Check.v`
(`SimplifyDeclCallsCheck.v`, `SimplifyTextValuesCheck.v`); and
`BindingToyModel.v`, `BindingToyModelX2.v`, `ReifyToyModel.v`,
`SimplifyCallSites.v`, `SimplifyCodesDecl.v` and
`SimplifyListTactics.v`. Each of the twenty-five begins, after its
notice, with a comment on what it holds. Twenty of them have theorems
or lemmas; the target `make against-model` prints the theorems of the
files `FooProofs.v` and none of theirs. One file named `Spec.v` has
proofs as well as statements: `SimplifyCodesSpec.v` (seven theorems
and three lemmas).

COUNTS MADE AGAIN. The counts explicitly attributed here to checker
version 21, in the tester's table of reach or its separate reification
measures, are reported with matching values by recorded runs of checker
versions 20 and 21. This concerns the selected counts matched to those
records; it does not say that every count in these files was made again.

The reported settings are 1021 .fl units under
middle_end/flambda2/tests, of which 975 are simplified, with a separate
process for each unit and each of four sets of flags: default, -O3,
-nway, and -nway -O3. The reported setting for the ordinary
premise-check cap is 60 checked calls per row in a unit. The separate M1
to M5 reification measures are not subject to that per-row cap. The work
limit is 33000 per unit, adding one plus the number of names for each
typing environment read into the model. Counts of calls seen, checked
and measured are distinct. No elapsed-time stop was reported in these
eight runs; the checker still has an elapsed-time stopping condition.
This is not a claim about every future execution.

The original matching searched numbers written with two to six digits,
with separately checked sums. The reification measures named below,
including the M4 split, were matched separately. This is not an
exhaustive search. NOT COVERED unless separately identified here:
single-digit counts, unmatched or unversioned counts, tests on inputs
built by hand, comparisons of the text at real calls, and unchecked
numbers derived from other counts. Other observations retain their
original attribution unless explicitly updated.

A count with no reported failure means no selected check reported a
failure; partial and undecided checks do not count as failures. It does
not mean that every premise holds. Agreement of reported counts does not
establish the globally quantified claims of a theorem or validate the
words surrounding a count.

## What is here

| theorem | statement | says |
|---|---|---|
| `op_lhs_unknown_sound` | `op_lhs_unknown_statement` | SOUNDNESS OF THE COVERED ANSWERS of the ported `op_lhs_unknown` of `Int_ops_for_binary_arith`, at the tagged immediates, for the model's `eval_int_arith` |
| `op_rhs_unknown_sound` | `op_rhs_unknown_statement` | the same for `op_rhs_unknown` |
| `contracts_have_a_model` | `contracts_have_a_model_statement` | the four contracts below are together no contradiction |
| `tagged_op_lhs_unknown_sound` and thirteen more (the section "The seven kinds of integer") | `tagged_op_lhs_unknown_statement`, .. | the same soundness, for each of the SEVEN tables that the port has, at the width of any kind of integer of the model |
| `tagged_statements_agree` | `tagged_statements_agree_statement` | the statements of the first two theorems follow from those of two of the fourteen |
| `invalid_only_where_no_result` and three more (the section "Where the ported Simplify answers Invalid") | `invalid_only_where_no_result_statement`, .. | where the ported `simplify` of the tagged immediates answers Invalid for an operation whose right argument is known, the model's operation has no result |
| `term_invalid_right_known` and five more (the section "The model's term where the ported Simplify answers Invalid") | `term_invalid_right_known_statement`, .. | in that case, and where a prover answers that a type has no tagged immediate: a `Let` of the model is equivalent to `Invalid`, the fourth conclusion of the model's `let_int_arith_tagged_statement`, under a reading of types and of typing environments that the reader gives; and, of the port alone, that `simplify` answers Invalid where a prover does. REACH OF `term_invalid_left_prover` and `term_invalid_right_prover`: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes the premise `invalid_has_none` (coverage and conditions: the alias of the tagged 1 and the empty environment, related at the statement's chosen numbering index), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `term_other_side_right_known` and one more (the section "The model's term where the port's table answers The_other_side") | `term_other_side_right_known_statement`, .. | where one argument has known numbers, the other is not known, and each call of the port's table on a known number, if it returns, returns `The_other_side`: a `Let` of the model REFINES the `Let` of the other argument, the second and the third conclusions of the model's `let_int_arith_tagged_statement`, under a reading of types and of typing environments that the reader gives. THEY SAY NOTHING OF WHAT `simplify` RETURNS |
| `check_of_one_simple` and six more (the section "What the ported Simplify returns where its table answers The_other_side") | `check_of_one_simple_statement`, .. | for ONE known number: if the ported `simplify` returns, its result is the term of the other argument, under four new claims about declared functions; and that answer together with the model's refinement, for every two simples of the model that a relation of the reader relates to the two arguments |
| `term_exactly_right_known` and one more (the section "The model's term where the port's table answers Exactly") | `term_exactly_right_known_statement`, .. | where one argument has known numbers, the other is not known, and each call of the port's table on a known number, if it returns, returns `Exactly` a number that reads as one integer `result`: a `Let` of the model REFINES the `Let` of the constant `result`, the first conclusion of the model's `let_int_arith_tagged_statement`, under a reading of types and of typing environments that the reader gives. THEY SAY NOTHING OF WHAT `simplify` RETURNS, and no constant of the compiler is read |
| `length_claim_follows` and one more (the section "Two claims about OCaml's List follow from two contracts of the port") | `length_claim_follows_statement`, .. | the two claims about the declared `List.length` and `List.filter_map`, which five theorems of the section "What the ported Simplify returns where its table answers The_other_side" have as premises, follow from two contracts of the port's `../contracts/List.v`: each says that the declared function runs as a text, the function of this tree's `stdlib/list.ml` in the port's monad. NOTHING OF THE MODEL |
| `check_of_one_number` (the section "What the port's check returns on the set of the one number") | `check_of_one_number_statement` | ABOUT THE PORT ALONE: for every relation `num_simple` that the reader gives between a number and a simple, the port's check of the possible results, on the set of the one element `Exactly i`, if it returns, returns the term of a simple that the relation relates to `i`; under the two contracts of `../contracts/List.v`, the two claims on the makers and three new claims about declared functions. NOTHING OF THE MODEL IS NAMED |
| `gives_exactly_right_known` and three more (the section "What the ported Simplify returns where its table answers Exactly") | `gives_exactly_right_known_statement`, .. | for ONE known number of which the port's table answers `Exactly`: if the ported `simplify` returns, its result is the term of a simple that a relation of the reader relates to a number of such an answer, under the seven premises of `check_of_one_number` and NO NEW CLAIM ABOUT THE COMPILER; and that answer together with the model's refinement to the `Let` of the constant, where the simple reads as that constant UNDER A LAW BETWEEN RELATIONS OF THE READER THAT NOTHING SUPPLIES (`constants_read_as_constants`) |
| `gives_number_both_known` (the section "What the ported Simplify returns where both arguments have one known number") | `gives_number_both_known_statement` | ABOUT THE PORT ALONE: where EACH argument has ONE known number, each `cardinal`, if it returns, returns at most 10, and the call of the port's own operation on the two numbers, if it returns, returns a number that has a property that the reader chooses: if the ported `simplify` returns, its result is the term of a simple that a relation of the reader relates to a number that has the property; under the seven premises of `check_of_one_number`, the rule of the fold twice and ONE NEW CLAIM ABOUT TWO DECLARED FUNCTIONS (`cross_product_of_one_number_each`). NOTHING OF THE MODEL IS NAMED, and nothing is said of what that number is for the model's operation |
| `op_of_two_numbers_sound` and two more (the section "The port's operation on two known numbers against the model's operation") | `op_of_two_numbers_statement`, .. | FOR A MACHINE WIDTH THAT IS EQUAL TO THE PORT'S DECLARED MAKER OF THE 64-BIT ONE, under TEN NEW CLAIMS ABOUT TEN DECLARED FUNCTIONS of the numbers. On two compatible numbers whose readings are in the range of the model's tagged immediates: where the port's own operation answers a number, every result of the model's `eval_int_arith` on what the two read as is what that number reads as. On two compatible numbers, with no premise on the range: where the operation answers a number, a `Let` of the model refines the `Let` of the constant that the number reads as, where, for the type of each argument, no number is possible in the model but what its number reads as. Nothing of what `simplify` returns |
| `both_of_two_numbers` and one more (the section "What the ported Simplify returns where both arguments have one known number, together with the model's refinement") | `both_of_two_numbers_statement`, .. | BOTH TOGETHER, FOR A MACHINE WIDTH THAT IS EQUAL TO THE PORT'S DECLARED MAKER OF THE 64-BIT ONE, where EACH argument has ONE known number, UNDER THE FULL PREMISES OF THE RESPECTIVE STATEMENT: if the ported `simplify` returns, THERE IS AN INTEGER such that its result is the term of a simple that reads, under a reading that the reader gives, as the model's constant of the tagged immediate of that integer, AND the model's `Let` of the operation on two arguments of the model refines the `Let` of that constant. NO NEW CLAIM ABOUT THE COMPILER, but each statement has, as premises that are not proved: the seven premises of `check_of_one_number`, the claim `cross_product_of_one_number_each`, the rule of the fold twice, the TEN CLAIMS of the row above, the clause of the prover twice (`known_result_covers`), and THE LAW `constants_read_as_constants` BETWEEN RELATIONS OF THE READER, WHICH NOTHING SUPPLIES. THAT LIST IS NOT THE WHOLE OF WHAT A STATEMENT HAS: each has also the premises that select the case (those on the two `cardinal` among them), that the two numbers are compatible, the readings of the typing environment and of the two types, and the model's premises (that the two arguments of the model have, in the environment that is read, the two types that are read, and that the types of that environment are well formed); the section has them. The first is for every operation, where the call of the port's own operation on the two numbers, if it returns, returns a number; the second is for the six operations that are no division and no remainder, without that premise. HERE THE EQUATION ALSO SAYS, with a premise of the case, that a call of `DE.machine_width` that returns, returns the maker |
| `outcome_right_is_the_models` (the section "A direct proof: the interface") | `outcome_right_is_the_models_statement` | ABOUT THE MODEL ALONE: `outcome_right` of `SimplifyOutcomeSpec.v`, which says what an outcome of the model says of a defining expression, branch for branch, says the same as the model's `outcome_sound`, which the model has in a file of proofs |
| `int_arith_prim_identities` and one more (the same section) | `int_arith_prim_identities_statement`, .. | ABOUT THE MODEL ALONE, by the owner of the model's statements: on the four lines of Simplify's tables that make another primitive, what the model's operation is (a negation is the subtraction from zero; `Xor` with -1 is the unary `Not`); and four conclusions in the form of the model's `let_int_arith_tagged_statement`: where the operation has no result but the negation, or the complement, of an argument, the `Let` refines the `Let` of that primitive |
| `int_arith_tagged_these_typed` (the same section) | `int_arith_tagged_these_typed_statement` | ABOUT THE MODEL ALONE, by the same owner: every value of the arithmetic of tagged immediates satisfies the type of the tagged immediates of a list, for any list that has every result |
| `simplify_arith_tagged_right` (the section "The arithmetic of tagged immediates is right") | `simplify_arith_tagged_right_statement` | THE WHOLE FUNCTION `Binary_int_arith_tagged_immediate.simplify`, FOR ANY SETS OF KNOWN NUMBERS AND EVERY ANSWER OF THE TWO PROVERS, FOR THE 64-BIT WIDTH ONLY: under the readings and five groups of contracts, if the inputs read as the model's, the numbers that the two provers answer fit, the environment is not bottom, the variable of the result is fresh and `simplify` returns, its result reads as a decision that is right of the model's term of the operation. It does not say that `simplify` returns (it does not, where an assertion of its text that a set of known numbers is not empty fails), nor what the caller does with the result. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `num_minus_one` of `numbers`; `make_constant_of_number` and `make_zero` of `makers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `simplify_phys_equal_right` (the section "Physical equality is right") | `simplify_phys_equal_right_statement` | THE WHOLE FUNCTION `simplify_phys_equal`, FOR BOTH ANSWERS OF THE PROVER: under the readings, the group `makers` and four fields in two new groups (`accumulator`, `physical_equality`), if the inputs read as the model's, the two types are not both the alias type of the poison constant of one kind, the environment is not bottom, the variable of the result is fresh and the function returns, its result reads as a decision that is right of the model's physical equality of the two arguments. Where a run of the model's term has no value (two immutable allocated values; null or poison against anything) nothing is asked of the decision. It does not say that the function returns, nor what the caller does with the result. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_bool_constant` of `physical_equality`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `simplify_tag_immediate_right`, `simplify_box_number_right`, `simplify_is_int_right`, `simplify_get_tag_right` (the section "Four unary primitives are right outside relations") | the statement of each, of the same name with `_statement` | FOUR WHOLE FUNCTIONS OF `Simplify_unary_primitive`: under the readings, the group `makers` and the new groups `unary_makers` and `unary_provers` (and `accumulator` for the last two), if the inputs read as the model's, the environment is not bottom, the variable of the result is fresh and the function returns, its result reads as a decision that is right of the model's term of the primitive, OR IT IS A RELATIONAL CASE, WHICH IS NOT COVERED AND WHICH THE CONCLUSION SHOWS (`kept_type_not_read`: the term is kept and nothing is said of the type that the variable gets): `Is_int` with `variant_only`, and `Get_tag` where the prover does not prove an immediate. REACH OF `simplify_is_int_right` and `simplify_get_tag_right`: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `prove_is_int_proved` of `unary_provers` (coverage and conditions: the alias of the null constant and the empty environment), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. REACH OF `simplify_tag_immediate_right` and `simplify_box_number_right`: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `is_int_proved_value`, `is_int_proved_typed` (the same section) | `is_int_proved_value_statement`, .. | ABOUT THE MODEL ALONE, by the owner of the model's statements: where the model's prover proves a boolean of `Is_int` without `variant_only`, every value of the primitive is that boolean as a naked immediate, and so has the type of that one number |
| `simplify_simple_right`, `simplify_simples_right` (the section "The simples of a term are read right") | `simplify_simple_right_statement`, `simplify_simples_right_statement` | THE WHOLE FUNCTIONS `simplify_simple` AND `simplify_simples` OF `Simplify_simple`: under the readings and the groups `accumulator` and `simples`, if the accumulator and the simple read as the model's, the model's environment has the simple (NOT COVERED: a name that the model's environment has not, as a symbol of another compilation unit that only a term names) and the function returns, the type and the simple returned read as the type and the canonical element that the model's `Typing_env.type_simple_in_term_exn` answers at the same name mode; at the normal mode, for a simple that is bound at it (A PREMISE FROM THE CALLER: Simplify does not test it), that is the model's `argument_type` and `canonical_in_terms`. The second says it of a list. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `type_simple_in_term` of `simples` (coverage and conditions: the simple that reads as the tagged 0 and the empty environment, with the outer kind of a type preserved), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `simplify_comp_tagged_right` (the section "The comparison of tagged immediates is right") | `simplify_comp_tagged_right_statement` | THE WHOLE FUNCTION `Binary_int_comp_tagged_immediate.simplify`, BOTH FORMS OF A COMPARISON (one that yields a boolean; one that behaves as the compare functions do), FOR EVERY ANSWER OF THE TWO PROVERS, FOR THE 64-BIT WIDTH ONLY: under the readings, seven groups of contracts and ALL THE PREMISES OF THE STATEMENT (the inputs read as the model's, the numbers that the two provers answer fit, the environment is not bottom, the variable of the result is fresh; and four premises of the model that the reading of the inputs does not give: the type of each argument is the type that the environment answers for it, and it and the types of the environment are well formed), if `simplify` returns, its result reads as a decision that is right of the model's term of the comparison. Where the term stays, the list of the type of its variable COVERS the results of the comparison and may have more. It does not say that `simplify` returns (it does not, where an assertion of its text that a set of known numbers is not empty fails), nor what the caller does with the result. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `int_comp_values` and three more (the same section) | `int_comp_values_statement`, .. | ABOUT THE MODEL ALONE, by the owner of the model's statements: what the comparison of two integers can be (0 or 1 where it yields a boolean; -1, 0 or 1 where it behaves as the compare functions do); and three conclusions over the numbers that the two arguments of a comparison of tagged immediates may be: no pair, the `Let` is equivalent to Invalid; one result on every pair, the `Let` refines the `Let` of that naked immediate; a list that has the result of every pair, every value of the comparison satisfies the type of the naked immediates of the list |
| `unsigned_compare_by_signs` (the same section) | `unsigned_compare_by_signs_statement` | ABOUT THE MODEL ALONE, by the owner of the model's statements: on two integers in the range of the tagged immediates, the model's comparison as unsigned, where it behaves as the compare functions do, is 1 where only the first is negative, -1 where only the second is, and the comparison as signed otherwise. No proof of this folder uses it: it is the arithmetic behind the evidence of the field `compare_unsigned` |
| `opaque_identity_right`, `string_length_right`, `unary_int_arith_right` and the seven `int_arith_*_right`, the seven `int_conv_*_right`, `reinterp_tagged_int64_right` (the section "The unary primitives that record a kind, and the dispatcher") | the statement of each, of the same name with `_statement` | WHOLE FUNCTIONS OF `Simplify_unary_primitive` THAT KEEP THE TERM AND GIVE ITS VARIABLE THE TYPE OF ITS KIND: under the readings and the groups that each statement shows, if the inputs read as the model's, the environment is not bottom, the variable of the result is fresh and the function returns, its result reads as a decision that is right of the model's term of the primitive, OR ONE OF THREE PARTS THAT ARE NOT COVERED holds, which the conclusion shows: Simplify computed from what the prover knew and nothing is said of the type (`computed_type_not_read`); the result is Invalid and that it is right is not shown (`invalid_not_shown`); the term became its argument (`argument_not_shown`). THESE DISJUNCTIONS DO NOT SAY WHEN THE RIGHT DECISION HOLDS: the next row does. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `unary_int_arith_unknown`, the seven `int_arith_*_unknown`, `string_length_unknown`, the seven `int_conv_*_unknown`, `reinterp_tagged_int64_unknown` (the same section) | the statement of each, of the same name with `_statement` | THE SAME FUNCTIONS, WITH NO DISJUNCTION: if, beside the premises of the row above, on every typing environment that the run's own accumulator answers, the prover that the function asks answers `Need_meet` wherever it returns, from any state (`need_meet_answered` of the prover's call, under `if_returns` of the getter: not a fact seen in one run, and no claim about the prover), and for `Num_conv` the test of the two kinds answers that they differ (`kinds_differ`), then the result reads as a decision that is right. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `unary_primitive_right` (the same section) | `unary_primitive_right_statement` | THE DISPATCHER `simplify_unary_primitive`, CASE BY CASE (`unary_answer`): for a primitive that a theorem of this folder covers, the conclusion of that theorem. FOR EVERY OTHER PRIMITIVE IT SAYS NOTHING: its conclusion there is `not_covered`, which is `True`, with the reason named (through the meet; the model has not the primitive; a lemma of the model is missing; no value in the model's machine; a reading not given). REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `prove_is_int_proved` of `unary_provers` (coverage and conditions: the alias of the null constant and the empty environment), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `binary_primitive_right` (the section "The dispatcher of the binary primitives") | `binary_primitive_right_statement` | THE DISPATCHER `simplify_binary_primitive`: under the readings, the ten groups of contracts of the three theorems that it uses (premises of every case) and ALL THE PREMISES OF THE STATEMENT, if it returns, its result has `binary_answer` of the primitive: for the arithmetic of two tagged immediates, for their comparison in both forms and for physical equality, the conclusion of the theorem of the function that it calls (the result reads as a decision that is right of the model's term of the primitive); FOR EVERY OTHER PRIMITIVE NOTHING, with the reason named. Of the premises that are not groups, each covered case has those of its own theorem only. It does not cover `recover_comparison_primitive` answering a primitive (a premise, for physical equality and for the comparison that yields a boolean). It does not say that the dispatcher returns. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `add_variable_starts` (the section "The binding of the variable of a result") | `add_variable_starts_statement` | `DA.add_variable`, WHERE SIMPLIFY GIVES THE VARIABLE OF A `Let` ITS TYPE: under the readings, two claims of text, the group `definitions`, the shared group `environments` and ALL THE PREMISES OF THE STATEMENT, if it returns, the accumulator returned reads as SOME environment that follows the `Let` (the model's `let_starts`): from a start under the environment given, where the defining expression has run in range to a value of the kind of the `Let`, a run starts under it with the variable bound to the value. IT DOES NOT SAY WHICH ENVIRONMENT OF THE MODEL THAT IS. The premises that no claim gives are shown: the environment and the type fit (shown, not discharged); what the equation answers keeps the environment (a nest of premises on what the calls return); the static environment is valid; the tags; every value of the defining expression has the type; the variable is fresh and at the normal mode. It does not say that `DA.add_variable` returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `add_variable_starts_fully` (the section "The binding of the variable of a result, with every list of outer places kept") | `add_variable_starts_fully_statement` | `DA.add_variable`, AS `add_variable_starts` AND MORE: under the readings, the claims and ALL THE PREMISES of that statement, and no other claim, if it returns, the record of the uses of continuations of the accumulator returned is that of the accumulator given, and the accumulator returned reads as ONE environment that keeps the environment given (`typing_env_kept`: it fits, and it knows every name that the one given knows), under which the variable may occur in terms (`in_scope_in_terms`), and that follows the `Let` at the two properties of the valuation with a list of outer places kept, FOR EVERY LIST THAT THE ENVIRONMENT GIVEN KNOWS (`let_starts_all`, `outers_known`). IT DOES NOT SAY WHICH ENVIRONMENT OF THE MODEL THAT IS, nor that `DA.add_variable` returns. The statement of `add_variable_starts` follows from it. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `add_variable_keeps_terms` (the section "The binding of the variable of a result, with what may occur in terms") | `add_variable_keeps_terms_statement` | `DA.add_variable`, AS `add_variable_starts_fully` AND ONE THING MORE: under the readings, the claims and ALL THE PREMISES of that statement, and no other claim, if it returns, the record of the uses of continuations of the accumulator returned is that of the accumulator given, and the accumulator returned reads as ONE environment that keeps the one given (`typing_env_kept`), UNDER WHICH EVERY SIMPLE THAT MAY OCCUR IN TERMS UNDER THE ENVIRONMENT GIVEN MAY OCCUR IN TERMS (`terms_kept`), under which the variable may occur in terms, and that follows the `Let` at the two properties of the valuation with a list of outer places kept, for every list that the environment given knows (`let_starts_all`). It does not say which environment of the model that is, nor that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `binds_premises_split` (the section "A witness for the premises on the model's side") | `binds_premises_split_statement` | THE PREMISES ON THE BINDING ARE OF TWO SIDES: `binds_premises` is equivalent to `binds_calls_side` (what the calls return: the variable reads at the normal mode; the nest `binding_keeps`) together with `binds_model_side` (the model alone: the environment has not the variable, is well formed and fits; `good_valid`; `good_kept_by_binding`). No claim is used |
| `property_side_holds` (the same section) | `property_side_holds_statement` | A STATEMENT ABOUT THE MODEL ALONE: with the property `valid_with_tags` before and after the `Let` (the static environment is valid, and no name under a `Get_tag` relation holds an immediate), the premises `good_valid` and `good_kept_by_binding` hold of EVERY environment, variable, kind and defining expression |
| `constant_side` (the same section) | `constant_side_statement` | A STATEMENT ABOUT THE MODEL ALONE: under every environment whose types are well formed, every constant has the side of an argument (`argument_side`: the environment has it at the normal mode; `argument_typed`; `well_formed_input`; the kind) with the type of that one constant, at the kind of the constant |
| `model_side_at_start` (the same section) | `model_side_at_start_statement` | THE FIRST CLOSED INSTANCE, about the model alone: of the environment that knows nothing, with any variable for the result, two tagged immediates and any constant as arguments, the premises on the model's side HOLD TOGETHER (`binds_model_side` with the property; `argument_side` of each argument; the types of the environment are well formed; not two poisons of one kind), and a start exists. IT DOES NOT SAY THAT THEY HOLD OF AN ENVIRONMENT THAT SIMPLIFY BUILDS |
| `model_side_with_a_variable` (the same section) | `model_side_with_a_variable_statement` | THE SECOND CLOSED INSTANCE: the same of the environment in which one variable is defined, of the kind of values and at the normal mode, with that variable and a tagged immediate as arguments, any constant, and another variable for the result; a start exists with the variable bound to any value of that kind |
| `simplify_comp_tagged_binds` (the section "The binary primitives, for the `Let`") | `simplify_comp_tagged_binds_statement` | THE COMPARISON OF TAGGED IMMEDIATES, the function of `simplify_comp_tagged_right`, WITH THE CONCLUSION THAT THE MODEL'S RULES FOR A `Let` TAKE (`result_binds`): under the readings, twelve groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, either the result is Invalid and the comparison has no value, or the result has a term that reads as SOME term of the model, the comparison runs as that term, and the accumulator of the result reads as SOME environment that follows the `Let` (`let_starts`: from a start, where the comparison has run in range to a value of the kind, a run starts under it with the variable bound to the value). And the result does not ask for reification (`does_not_reify`). It does not say which term an Ok result has (a result with a term), that the function returns, nor which numbers the type of the variable has. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `simplify_arith_tagged_binds` (the same section) | `simplify_arith_tagged_binds_statement` | THE ARITHMETIC OF TAGGED IMMEDIATES, the function of `simplify_arith_tagged_right`, with the same form of conclusion, at the kind of the values: under the readings, eleven groups of contracts and ALL THE PREMISES OF THE STATEMENT. It does not say which term an Ok result has. TWO PREMISES THAT THE FIRST STATEMENT HAS NOT: the type of each argument is of the kind of the values. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `num_minus_one` of `numbers`; `make_constant_of_number` and `make_zero` of `makers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `simplify_phys_equal_binds` (the same section) | `simplify_phys_equal_binds_statement` | PHYSICAL EQUALITY, the function of `simplify_phys_equal_right`, with the same form of conclusion, at the kind of the naked immediates: under the readings, nine groups of contracts and ALL THE PREMISES OF THE STATEMENT, for both answers of the prover. It does not say which term an Ok result has, nor that the result is not Invalid. NOT COVERED, as in the first statement: two arguments that are both the poison constant of one kind. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_bool_constant` of `physical_equality`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `binary_primitive_binds` (the same section) | `binary_primitive_binds_statement` | THE DISPATCHER OF THE BINARY PRIMITIVES, the function of `binary_primitive_right`, with the same form of conclusion BY THE PRIMITIVE (`binary_binds_answer`, a table): the arithmetic and the comparison of tagged immediates and physical equality have the conclusion of their theorem of this form; EVERY OTHER PRIMITIVE IS NOT COVERED, and nothing is said of it. Under the readings, seventeen groups of contracts, the premises of every case and those of the one case (`binary_binds_premises`). NOT COVERED: `recover_comparison_primitive` answering a primitive. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `simplify_prim_binary_binds` (the section "`simplify_primitive`, at a binary primitive") | `simplify_prim_binary_binds_statement` | `simplify_primitive` OF SIMPLIFY AT A BINARY PRIMITIVE, the function that calls the dispatcher of `binary_primitive_binds`: under the readings, twenty groups of claims (the seventeen of the dispatcher, `simples`, and two new ones), THE FOUR PREMISES OF THE THEOREM `arg_kind_mismatch_answer` (three contracts of the kit and the group `writes_no_reference`) and ALL THE PREMISES OF THE STATEMENT, if it returns, its result has the conclusion of the dispatcher's table (`binary_binds_answer`) for the model's term of the primitive ON THE ARGUMENTS THAT THE TERM HAS, not on their canonical elements. Where the type of an argument is not of the kind that the primitive takes and the checks of kinds are off, the result is Invalid and the primitive has no value; where they are on, the compiler stops with a fatal error and nothing is said. NOT COVERED: a primitive that the common subexpressions have; a variable of the result at another name mode than the normal one; a primitive that the table does not cover. It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `simplify_named_binary_binds` (the section "`simplify_named`, at a binary primitive") | `simplify_named_binary_binds_statement` | `simplify_named` OF SIMPLIFY WHERE THE DEFINING EXPRESSION IS A BINARY PRIMITIVE and the pattern binds one variable at the normal name mode: under the readings, the groups and the premises of `simplify_prim_binary_binds`, the group `library`, two new groups of claims and ALL THE PREMISES OF THE STATEMENT, if it returns and the primitive reads, the answer is not Rewritten; it is Invalid, and the primitive has no value; or it is a result of which `bindings_to_place`, if it returns, returns ONE binding, which keeps the pattern given, with a term that reads as some term of the model that the primitive runs as, and of which `dacc`, if it returns, returns an accumulator that reads as SOME environment that follows the `Let` (`let_starts`: from a good start, where the primitive has run in range to a value of the kind, a run starts under it with the variable bound to the value). The model's term is the primitive ON THE ARGUMENTS THAT THE TERM HAS. NOT COVERED: a defining expression that is no binary primitive; a pattern at another name mode; reification; what `simplify_prim_binary_binds` does not cover. It does not say that the function returns, nor which operations it counts as removed. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `never_runs_no_value` (the section "What `simplify_named` gives a `Let`, in the forms that a `Let` takes") | `never_runs_no_value_statement` | NOT OF A RUN OF SIMPLIFY, and under no claim: a defining expression of the model that never runs under an environment (`never_runs`) has, from no start under it, a value of the kind in range (`named_no_value`), at every property of the valuation and every kind |
| `runs_as_named_as` (the same section) | `runs_as_named_as_statement` | NOT OF A RUN OF SIMPLIFY, and under no claim: where a defining expression runs as another under an environment (`runs_as`), the other does as it does from a start, where it has run in range to a value of the kind (`named_as`, the premise of the model's rules for a `Let` that is rebuilt), at every property of the valuation and every kind |
| `no_value_goes_wrong` (the same section) | `no_value_goes_wrong_statement` | NOT OF A RUN OF SIMPLIFY, and under no claim: a `Let` whose defining expression has `named_no_value` goes wrong from every start under the environment whose static code is closed and that is in range (`goes_wrong_from`; nothing is said of another start), whatever its variable and its body. It is the model's `let_wrong`, with its premise under the name |
| `named_binds_as_itself` (the same section) | `named_binds_as_itself_statement` | NOT OF A RUN OF SIMPLIFY, and under no claim: an answer of `simplify_named` of which `named_binds` holds (the conclusion of `simplify_named_binary_binds`) has `named_binds_as` at the reading of a term of `SimplifyResultBindsSpec.v`: it is not Rewritten; it is Invalid, and the defining expression has, from no start, a value of the kind; or it is a result of which `bindings_to_place`, if it returns, returns ONE binding, which keeps the pattern with a term that reads as some term that does as the defining expression does. WHAT `named_binds` SAYS OF THE ACCUMULATOR OF A RESULT IS NOT IN `named_binds_as`. The converse is not said |
| `named_binds_fully_gives_as` (the section "What a result gives a `Let`, with more") | `named_binds_fully_gives_as_statement` | NOT OF A RUN OF SIMPLIFY, and under no claim: an answer of `simplify_named` of which `named_binds_fully` holds (the form with more: the free names of the binding kept read as the free variables of the model's term; the accumulator of the result keeps the one given under a relation `kept`, and reads as ONE environment that keeps the environment before, with what may occur in terms, and follows the `Let` with every list of outer places kept) has `named_binds_as`, at every reading of the term kept and every relation `kept`. The converse is not said |
| `arith_tagged_binds_fully` (the section "The binary primitives, for the `Let`, with more") | `arith_tagged_binds_fully_statement` | THE ARITHMETIC OF TAGGED IMMEDIATES, AS `simplify_arith_tagged_binds` WITH ANOTHER CONCLUSION: under the readings, the groups of claims and the premises of that statement, word for word, with the reading of the sets of names, ONE NEW CLAIM (`result_names`: the free names of the term that `SPR.create` keeps, for the terms that these functions keep) and ONE PREMISE on the relation `kept` (`kept_by_add_variable`), if the function returns, the result has `result_binds_fully` and does not ask for reification. Of a result that is not Invalid: the term kept does as the primitive does from a start (`named_as`); its free names read as the free variables of the model's term; the accumulator of the result keeps the one given under `kept`, and reads as ONE environment that keeps the environment before (`typing_env_kept`), with what may occur in terms (`terms_kept`), and follows the `Let` with a list of outer places kept, for every list that the environment before knows. Of an Invalid result: the primitive has, from no start, a value of the kind (`named_no_value`). The landed statement does not follow from this one, nor this one from it. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `num_minus_one` of `numbers`; `make_constant_of_number` and `make_zero` of `makers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `comp_tagged_binds_fully` (the same section) | `comp_tagged_binds_fully_statement` | THE COMPARISON OF TAGGED IMMEDIATES, AS `simplify_comp_tagged_binds` WITH THAT CONCLUSION: the readings, the groups and the premises of that statement, word for word, with the same three things more, and `result_binds_fully` in the place of `result_binds`. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `phys_equal_binds_fully` (the same section) | `phys_equal_binds_fully_statement` | PHYSICAL EQUALITY, AS `simplify_phys_equal_binds` WITH THAT CONCLUSION: the readings, the groups and the premises of that statement, word for word, with the same three things more, and `result_binds_fully` in the place of `result_binds`. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_bool_constant` of `physical_equality`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `binary_primitive_binds_fully` (the same section) | `binary_primitive_binds_fully_statement` | THE DISPATCHER OF THE BINARY PRIMITIVES, AS `binary_primitive_binds` WITH THAT CONCLUSION, in the cases of the three families: the readings, the groups and the premises of that statement, word for word, with the same three things more, and `result_binds_fully` in the place of `result_binds` in its table. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `prim_binary_binds_fully` (the section "`simplify_primitive` and `simplify_named` at a binary primitive, with more") | `prim_binary_binds_fully_statement` | `simplify_primitive` AT A BINARY PRIMITIVE, AS `simplify_prim_binary_binds` WITH ANOTHER CONCLUSION: under the readings, the groups and the premises of that statement, word for word, with the reading of the sets of names, the claim `result_names` and FOUR PREMISES on the relation `kept` (it is transitive; `DA.add_variable`, `DA.map_denv` with every function that keeps the typing environment, and `DA.merge_debuginfo_rewrite` keep it), if it returns, the answer has the table of `binary_binds_fully_answer`: `result_binds_fully` of the model's term on the two arguments, the accumulator given being the one that the function was given. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `named_binary_binds_fully` (the same section) | `named_binary_binds_fully_statement` | `simplify_named` WHERE THE DEFINING EXPRESSION IS A BINARY PRIMITIVE, AS `simplify_named_binary_binds` WITH ANOTHER CONCLUSION: under the readings, the groups and the premises of that statement, word for word, with the same reading, claim and four premises more, if it returns and the primitive reads, the answer has `named_binds_fully` at the reading of a term of `SimplifyResultBindsSpec.v`. So it gives a `Let` what it takes of what is kept (`named_binds_as`) and what it asks of the accumulator of a result (`binding_after`). Of a primitive that does not read nothing is said. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `try_to_reify_keeps` (the section "Reification, where it keeps the term") | `try_to_reify_keeps_statement` | ABOUT THE TEXT OF SIMPLIFY ALONE, the function `try_to_reify` of `lifting/Reification.v`: under the premise `reify_keeps`, if it returns, it returns the term given, as a result that is Ok, and the accumulator given. No group of contracts, no reading, nothing of the model. The premise is a nest on the declared calls of the text: of what `T.reify` answers at its call it asks `Cannot_reify`, or a `Lift` where the name mode is not the normal one or lifting is not allowed, or a `Simple` of which `Simple.equal` answers true with the variable; an answer that is Invalid is shut out. NOT COVERED: a constant that is lifted, a term that becomes another `Simple`, Invalid. It does not say that the declared `try_to_reify`, which `simplify_named` calls, runs as this text. REACH: reach not shown (counted on runs of the compiler's Simplify: at 2482 of 6295 calls of `try_to_reify` at the default flags the answer of `T.reify` in that run was one that the premise lets through; the premise is of every fuel and state and of every two functions that have its two predicates, which a run does not decide, and it was checked at no call) |
| `found_type_holds` (the section "Reification, for the `Let`") | `found_type_holds_statement` | ABOUT THE MODEL ALONE: in a valuation that satisfies an environment strictly, the value of a variable has the type that the environment finds for it (`Typing_env.find`), at whatever kind it is asked |
| `found_type_well_formed` (the same section) | `found_type_well_formed_statement` | ABOUT THE MODEL ALONE: the type that an environment whose types are well formed finds for a variable is an input that reification may be asked about (`well_formed_input`) |
| `reified_simple_does_as` (the same section) | `reified_simple_does_as_statement` | ABOUT THE MODEL ALONE: where an environment follows a `Let` (`let_starts`), and the type that it finds for the variable of the `Let` has only the value of a `Simple` (`only_value_of`) that is not the variable and may occur in terms under it, the `Simple` does as the defining expression does (`named_as`), IF THE DEFINING EXPRESSION IS NO PRIMITIVE OF THE HEAP (`named_changes_heap`) |
| `reified_invalid_no_value` (the same section) | `reified_invalid_no_value_statement` | ABOUT THE MODEL ALONE: where that type has no value (`no_value_of`): from a start under the environment of the `Let` (`starts good`), no run of the defining expression that is in range (`named_run_in_range`: of the variables, the static environment, the heap before, the value and the heap after) gives a value of the kind. It is the premise of the model's rule for a `Let` that goes wrong |
| `equation_keeps_start` (the same section) | `equation_keeps_start_statement` | ABOUT THE MODEL ALONE: a start under an environment is a start under another in which the same simples may occur in terms, with a valuation that keeps what the first knew (`extended_from`), satisfies the other strictly and has the property |
| `let_starts_after_alias` (the same section) | `let_starts_after_alias_statement` | ABOUT THE MODEL ALONE: the environment after an equation that makes the variable of a `Let` an alias of a `Simple` follows the `Let`, where the environment before it does, the type found for the variable has only the value of the `Simple`, the equation loses no valuation and keeps the simples that may occur in terms, and the property of the valuation is kept (`good_kept_by_equation`). It does not say that an equation is so: the claims about the compiler's `add_equation` do |
| `try_to_reify_binds` (the section "Reification, for the `Let`") | `try_to_reify_binds_statement` | THE FUNCTION `try_to_reify` OF THE TEXT OF SIMPLIFY (`lifting/Reification.v`), FOR EVERY ANSWER OF `T.reify` BUT A CONSTANT THAT IS LIFTED, with what the pair returned gives EVERY `Let` THAT THE ENVIRONMENT OF THE ACCUMULATOR GIVEN FOLLOWS (`let_starts`; that environment is the one after the binding): under the readings, four groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, either the result is Invalid and, from a start under the environment of the `Let` (`starts good`), no run of its defining expression that is in range (`named_run_in_range`) gives a value of the kind; or the pair is the pair given; or the term is a simple that reads as a simple of the model and THERE IS ONE ENVIRONMENT that the accumulator returned reads as, which keeps the one given (`typing_env_kept`), with the record of the uses of continuations kept, and such that, of every such `Let`: IF THE DEFINING EXPRESSION IS NO PRIMITIVE OF THE HEAP, the simple does as it does (`named_as`), and, if the property of the valuation after the `Let` is valid and kept by an equation, that environment follows the `Let`. It does not say which of the last two holds of a term. THE PREMISES: a nest on what the declared calls return (`reify_binds_asks`: of an answer `Lift`, that nothing is lifted; of another simple, that the equation keeps the environment); the accumulator and the variable read; and, AS PREMISES THAT THIS THEOREM TAKES AND DOES NOT SHOW, that the variable may occur in terms under the environment of the accumulator, which fits. NOT COVERED: a constant that is lifted; a valuation that satisfies the environment only with the names that hold poison exempted (the statement is of strict satisfaction). It does not say that the declared `try_to_reify`, which `simplify_named` calls, runs as this text. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `reify_simple_reads` with `reify_simple_only_value` of `reification` (coverage and conditions: the two types of the witness, with no variables, symbols or aliases, for naked 0 and tagged 0, covered faithfully, and one model environment for both that is well formed and strictly satisfiable); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. It also assumes `simples_equal` of `reification` for every pair of simples; that field fails under the separate two-poison coverage and native-history conditions of the entry "THE EQUALITY OF SIMPLES THAT READ AS POISON". This is an additional reason for its existing coverage category, not another counted statement. ON RUNS: reach not shown (counted on runs of the compiler's Simplify: at 5370 of 6295 calls of `try_to_reify` at the default flags the answer of `T.reify` in that run was one that the premise on the calls lets through; the premises were checked at no call) |
| `reify_conditions_hold` (the same section) | `reify_conditions_hold_statement` | ABOUT THE MODEL ALONE, A WITNESS: a closed instance (a `Let` of the sum of the tagged immediates 3 and 4, in the environment that knows nothing; after the binding, the variable with the type of the one tagged immediate 7 that is no alias) in which the six things that the theorem asks of the model, in its premises and inside its conclusion, hold together: the environment after follows the `Let`; the variable may occur in terms under it; it fits; the sum is no primitive of the heap; the property of the valuation is valid and kept by an equation. It is no theorem about Simplify |
| `reify_answer_in_the_instance` (the same section) | `reify_answer_in_the_instance_statement` | ABOUT THE MODEL ALONE, A WITNESS: in the same instance, what the theorem gets from the claims about `TE.find` and `T.reify`, as facts of the model: the environment after finds that type for the variable; THE MODEL'S OWN TEXT OF REIFICATION ANSWERS THE `Simple` THAT IS THE CONSTANT 7; that constant may occur in terms, is of the kind of the type, is the only value of the type, and is not the variable |
| `sum_runs_from_a_start` (the same section) | `sum_runs_from_a_start_statement` | ABOUT THE MODEL ALONE, A WITNESS: a start exists under the environment that knows nothing, with the property of the instance, and the sum runs in range to the tagged immediate 7, a value of the kind of the values, and leaves the heap and the record as they came |
| `named_primitive_keeps_fully` (the section "`simplify_named`, at a primitive of any arity, with more") | `named_primitive_keeps_fully_statement` | THE FUNCTION `simplify_named` OF THE TEXT OF SIMPLIFY (`Simplify_named.v`) AT A PRIMITIVE OF ANY ARITY, where the pattern binds one variable at the normal name mode, WITH `simplify_primitive` TAKEN AS A DECLARED CALL: what its result is, is a premise (`primitive_calls`: `result_binds_fully` at a reading that is given, and that the result does not ask for reification or reifies by keeping, `reifies_by_keeping`). Under the readings, six groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, the answer is not rewritten and is `named_binds_fully` at that reading: Invalid, and from a start no run in range of the defining expression gives a value of the kind; or a result of which, if the getter of the bindings returns, it returns one binding with a term that reads as a term that does as the defining expression does and whose free names read, and, if the getter of the accumulator returns, it returns one that keeps the accumulator given (under the relation `kept` that the statement is of) and reads as one environment that keeps the environment given, under which what may occur in terms still may, and that follows the `Let` with a list of outer places kept, for every list that the environment given knows. IT COVERS the flag `try_reify` of the result false, and the flag true where the text of `try_to_reify` returns the term and the accumulator given (the theorem of the section "Reification, where it keeps the term", under the claim that the declared function runs as its text). NOT COVERED: reification that answers another simple or Invalid; a constant that is lifted; a rewritten result; another name mode. REACH: reach not shown (no run was looked at for this statement; its premise is of what declared calls return at every fuel and in every state) |
| `simplify_mutable_load_binds` (the section "The load and the store of a field of a block, for the `Let`") | `simplify_mutable_load_binds_statement` | A LOAD MARKED MUTABLE, the function `simplify_mutable_block_load`, WITH THE CONCLUSION THAT THE MODEL'S RULES FOR A `Let` TAKE, in the form `result_binds_as`: under the readings, six groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, either the result is Invalid and the model's load has no value, or the result has a term that reads as SOME term of the model, the load runs as that term, and the accumulator of the result reads as SOME environment that follows the `Let` (`let_starts`: from a start, where the load has run in range to a value of the kind of the values, a run starts under it with the variable bound to the value). And the result does not ask for reification (`does_not_reify`). It does not say which term an Ok result has (a result with a term), when the result is Invalid, that the function returns, nor anything of the value that is loaded but its kind. NOT COVERED: a load of a block of floats or of a mixed block. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `result_binds_as_itself` (the same section) | `result_binds_as_itself_statement` | `result_binds` is `result_binds_as` at the reading of a term that it has (`result_term_reads`): the two differ in the reading of the term of an Ok result and in nothing else. No claim about the compiler |
| `simplify_block_set_binds` (the same section) | `simplify_block_set_binds_statement` | A STORE TO A FIELD OF A BLOCK, the function `simplify_block_set`, with the same form of conclusion, at the kind of the values: under the readings, five groups of contracts and ALL THE PREMISES OF THE STATEMENT. It does not say which term an Ok result has, nor that the result is not Invalid, and it has no formula of the heap after the store: `runs_as` says that the store given and the term of the result leave the same heap after, and not which. NOT COVERED: a store into a block of floats or into a mixed block, and a store whose mark does not read. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `load_runs_from_a_start` (the same section) | `load_runs_from_a_start_statement` | ABOUT THE MODEL ALONE, A WITNESS: a closed instance (one variable defined in the environment, bound to a location of a heap of one mutable block) in which the premises of what the first theorem concludes of an Ok result hold together: a start with a property that says what `binds_premises` asks of it, a state that satisfies the environment strictly, a run in range of a load to a value of the kind of the values. It is no theorem about Simplify |
| `store_runs_from_a_start` (the same section) | `store_runs_from_a_start_statement` | ABOUT THE MODEL ALONE, A WITNESS: the same instance, with a store that runs in range to unit, and the heap after |
| `opaque_identity_binds`, `unary_int_arith_binds` and the seven `int_arith_*_binds`, `string_length_binds`, the seven `int_conv_*_binds`, `reinterp_tagged_int64_binds` (the section "The unary primitives, for the `Let`") | the statement of each, of the same name with `_statement` | EIGHTEEN FUNCTIONS OF `Simplify_unary_primitive` THAT KEEP THE TERM AND GIVE ITS VARIABLE THE UNKNOWN TYPE OF A KIND, the functions of `opaque_identity_right` and of the seventeen `..._unknown`, WITH THE CONCLUSION THAT THE MODEL'S RULES FOR A `Let` TAKE: under the readings, the groups of the first statements, the group `unary_binders`, `result_flags`, the four groups of the binding and ALL THE PREMISES OF THE STATEMENT (those of the first one, with `binds_premises` in the place of the premises on the bottom environment and on the type of the variable), if it returns, the result is Invalid and the primitive never runs, or it has SOME term that reads as a term that runs as the primitive, and its accumulator reads as SOME environment under which a run starts, from a good start, after a run of the primitive in range that succeeds with a value of the kind of the model's primitive, with the variable bound to it (`result_binds`); and the result does not ask for reification (`does_not_reify`). THAT THE TERM IS KEPT, AS IT IS, IS WHAT THE TEXT DOES, and not what `result_binds` says. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `simplify_tag_immediate_binds`, `simplify_box_number_binds`, `simplify_is_int_binds` (the same section) | the statement of each, of the same name with `_statement` | THREE FUNCTIONS OF `simplify_tag_immediate_right`, `simplify_box_number_right` AND `simplify_is_int_right` (without `variant_only`), with the same form of conclusion: the type of the argument by `argument_typed`; for `Tag_immediate` and `Box_number` the type of the argument is of the kind of the number, and the conclusion is `result_binds` only (the text sets their flag true; the statement says nothing of the flag); for `Is_int`, both answers of the prover, and `does_not_reify` too. REACH OF `simplify_is_int_binds`: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `prove_is_int_proved` of `unary_provers` (coverage and conditions: the alias of the null constant and the empty environment); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. REACH OF `simplify_tag_immediate_binds` and `simplify_box_number_binds`: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `unary_int_arith_cases` and the seven `int_arith_*_cases`, `string_length_cases`, the seven `int_conv_*_cases`, `reinterp_tagged_int64_cases`, `simplify_is_int_cases` (the same section) | the statement of each, of the same name with `_statement` | THE SAME FUNCTIONS FOR EVERY ANSWER OF THE PROVER, with no premise on it, the functions of the seventeen `..._right` with a disjunction and of `simplify_is_int_right`: `result_binds` and `does_not_reify`, OR one of the NOT COVERED parts of the first statements, shown in the conclusion and unchanged (`computed_type_not_read`, `invalid_not_shown`, `argument_not_shown`, `kept_type_not_read`), of which NOTHING IS SAID of the `Let`. REACH OF `simplify_is_int_cases`: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `prove_is_int_proved` of `unary_provers` (coverage and conditions: the alias of the null constant and the empty environment); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. REACH OF THE OTHER STATEMENTS OF THIS ROW: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: each of them assumes `add_variable_no_singleton_answer` of `unary_makers` (coverage and conditions: the whole tagged type whose inner naked-immediate alias holds tagged 0, and the public accumulator read as the empty nonbottom model environment, with the chosen variable given no type); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `simplify_get_tag_cases` (the same section) | `simplify_get_tag_cases_statement` | THE FUNCTION OF `simplify_get_tag_right`: if it returns, `result_binds` and `does_not_reify`, or `kept_type_not_read` (the relational case, NOT COVERED). In the text the first part is the Invalid result where the prover proves the argument an immediate, shown by the model's `get_tag_of_immediate_runs`; that it is Invalid there is the text's construction, not what the statement says. It has no premise on the binding. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `prove_is_int_proved` of `unary_provers` (coverage and conditions: the alias of the null constant and the empty environment), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `arg_kind_mismatch_answer` (the section "The answer of the test of the kinds") | `arg_kind_mismatch_answer_statement` | `arg_kind_mismatch` OF `Simplify_primitive` ANSWERS BY THE TESTS OF THE KINDS: under three contracts of `contracts/` (`mk_ref_holds`, `set_holds`, `iter_is_its_text`) and the group `writes_no_reference`, if it returns true, some test of the list returned that the two kinds differ; if it returns false, every test returned that they are equal. A test is `kind_tested`: some run of `T.kind` returned a kind, and some run of `K.equal` of it and of the kind taken returned the answer |
| `refines_from_unit` (the section "The model's rules for exits") | `refines_from_unit_statement` | THE TOP, for any property `good` of valuations: if a run of the source unit starts under the environment that knows nothing with a valuation that is `good`, the numbers of the source unit are in range (`numbers_in_range source = true`) and the target is `expr_refines_from good` of the source under that environment, then the target unit refines the source unit, each run from the same imports (`unit_refines`, the model's refinement of two units). It says nothing of Simplify |
| `refines_from_always_unit` (the same section) | `refines_from_always_unit_statement` | the same with the property that every valuation has: the premise on the start is proved, and one premise on the unit is left, `numbers_in_range source = true` |
| `refines_from_tags_unit` (the same section) | `refines_from_tags_unit_statement` | the same with the property of the tags (`with_tags good_always`: no name under a `Get_tag` relation of the environment holds an immediate), which the environment that knows nothing has: the same one premise on the unit |
| `starts_always`, `starts_parts`, `starts_satisfies`, `starts_value`, `starts_weaker`, `within_parts`, `with_tags_parts`, `start_in_range_alone`, `start_in_range_parts`, `named_run_in_range_parts`, `block_tag_in_range` (the same section) | the statement of each name | WHAT A START IS, stated so that no proof unfolds it: `starts` is its four parts, and with the property that every valuation has it is the model's strict satisfaction of the environment by the machine; a variable that may occur in terms has one value in the machine and in the valuation; `start_in_range` is the model's `state_in_range` of the term run alone; the tag of a block that a name holds at a start in range is a tag |
| `expr_refines_from_always`, `rebuilt_same_refines` (the same section) | the statement of each name | AT THE ANSWERS THAT LEAVE AS THE TERM DOES the judgement of the way up is a refinement: `rebuilt_under good tenv answers_same e e'` of two terms whose code is closed gives `expr_refines_from good tenv e e'`, refinement from every continuation environment; with the property that every valuation has, that is the model's refinement under a typing environment from the states whose static code is closed and that are in range |
| `exits_shown_included`, `apply_cont_exits_shown`, `apply_cont_exits_shown_other`, `apply_cont_exits_admit`, `apply_cont_rebuilt`, `apply_cont_rebuilt_same` (the same section) | the statement of each name | AN `Apply_cont`: it leaves by its continuation only, and that exit is its own use (the environment where it is, and its arguments); the list of uses may be made longer; an application that the model's `application_admits` accepts admits the environment of the handler; any term that ends as the answers say of that one exit is a rebuilding of it, and it is a rebuilding of itself where the answers leave its continuation as it is |
| `answers_same_avoid`, `answers_same_stable`, `answers_same_at_avoid`, `answers_same_at_stable`, `answers_dropping_none`, `answers_dropping_avoid`, `answers_dropping_stable` (the same section) | the statement of each name | THE TWO PROPERTIES OF ANSWERS that the rules of a `Let_cont` and of a `Let` ask (`answers_avoid`, `answers_stable`) hold of the answers that leave as the term does, and are kept by the answers that leave one continuation as it is and by the answers that drop the arguments of one continuation; with no mask, dropping changes nothing |
| `let_cont_rebuilt`, `let_cont_exits_shown`, `apply_cont_dropping_rebuilt`, `let_cont_dropping_rebuilt` (the same section) | the statement of each name | A NON-RECURSIVE `Let_cont`: the body rebuilt with the exits by its continuation left as they are, and the handler rebuilt under an environment that every exit of the body by that continuation admits, give a rebuilding of the `Let_cont`; its exits by a continuation are among those of the body and those of the handler; the same where the handler loses parameters that it does not use and each application of the continuation loses the arguments at their places |
| `wrong_rebuilt`, `wrong_exits_shown`, `invalid_wrong`, `let_wrong`, `switch_wrong` (the same section) | the statement of each name | A TERM THAT GOES WRONG from every start (`goes_wrong_from`): any term is a rebuilding of it and it has no exit to show; `Invalid` is one, a `Let` whose defining expression has no value of the kind is one, and a `Switch` none of whose arms is taken is one |
| `named_as_same`, `named_as_canonical`, `let_rebuilt`, `let_rebuilt_unused`, `let_exits_shown` (the same section) | the statement of each name | A `Let`: kept, with a defining expression that does as its own does (`named_as`; itself, or a `Simple` become its canonical element) and a body rebuilt under an environment that follows the `Let` (`let_starts`); removed, if the rebuilt body does not use the variable and the defining expression changes no heap; and the exits of the body are those of the `Let` |
| `good_always_follows`, `within_follows`, `let_starts_declared`, `let_starts_typed`, `let_starts_simple`, `let_starts_named_as`, `good_follows_named_as` (the same section) | the statement of each name | HOW THE ENVIRONMENT FOLLOWS A `Let`, in the three ways of the model (the variable defined at its kind; defined with a type that every value of the defining expression has; made equal to a `Simple`), each with the valuation said, so that a property of valuations is kept (`good_follows`); and what follows the `Let` of one defining expression follows the `Let` of another that does as it does |
| `simple_as_same`, `simple_as_canonical`, `arm_starts_as`, `arm_not_taken_as`, `switch_exits_shown`, `switch_rebuilt`, `switch_rebuilt_one`, `switch_known_rebuilt`, `switch_known_exits_shown`, `arm_not_taken_known`, `arm_starts_same`, `arm_starts_alias` (the same section) | the statement of each name | A `Switch`, each arm under an environment of its own (`arm_starts`) or not taken (`arm_not_taken`): kept, with arms removed; become one term; and, where the scrutinee is known to be a constant, its arm for that constant. Two environments of an arm are given: the one of the `Switch`, and that one with a `Simple` that has the value of the scrutinee made equal to the discriminant |
| `tags_blocks`, `tags_create`, `tags_defined`, `tags_params`, `tags_typed`, `tags_aliased`, `get_tag_no_immediate`, `tags_follow_declared`, `tags_follow_typed`, `tags_follow_simple`, `tags_follow_get_tag`, `let_starts_get_tag` (the same section) | the statement of each name | A TAG IS THE TAG OF NO IMMEDIATE (`tags_of_blocks` of FlambdaModelTagsSpec.v, the valuations of which the claims about the compiler's meet are made): the steps of an environment keep it, the three ways of a `Let` keep it, the run of `Get_tag` gives it, and it gives, for a name whose type says that it is the tag of another name, that the other holds a block of that tag. `let_starts_get_tag` is the whole rule of the `Let` of `Get_tag`; ONE PREMISE OF IT IS ABOUT THE RUN: the name holds no location of the heap |
| `params_dropped_refines`, `params_dropped_refines_under` (the same section) | the statement of each name, in `FlambdaModelParamsDroppedSpec.v` | PARAMETERS THAT A HANDLER DOES NOT USE, REMOVED WITH THEIR ARGUMENTS, as a relation between two whole terms (`params_dropped`: each rule is one local step; an unused `Let` whose defining expression changes no heap may go too): a term is refined by every term that it is so related to with no mask in scope, under all environments and under a typing environment. It is a refinement only: an argument that is removed is no longer evaluated. The rules for exits use three definitions of that file (`dropped`, `mask_fits`, `metadata_kept`) and not the relation |
| `starts_defined`, `terms_kept_in_scope`, `starts_extended`, `arm_starts_extended`, `let_starts_agreeing`, `let_starts_extended`, `within_defined`, `within_extended` (the same section) | the statement of each name | A START UNDER AN ENVIRONMENT THAT IS NOT NAMED: one of which is known only that the same `Simple`s may occur in terms and that a valuation has become one that keeps what the environment given knew and satisfies the new one strictly (the form of the claims about an equation and a meet of the compiler). They give `let_starts` and `arm_starts` for such an environment, and keep what an outer place knew (`within`) where the environment given knows every variable that the outer one knows |
| `answers_forwarded_avoid`, `answers_forwarded_stable`, `apply_cont_forwarded_rebuilt`, `let_cont_forwarded_rebuilt`, `rebuilt_target_as` (the same section) | the statement of each name | THE SHORTCUT: a non-recursive `Let_cont` whose REBUILT handler is one `Apply_cont`. An application of its continuation is rebuilt to the application of the handler with the arguments put for the parameters (`FlambdaForwardSpec.forwarded_keeping`), and the `Let_cont` is gone: the rebuilt body, whose exits by the continuation go where that application goes (`answers_forwarded`), is a rebuilding of the `Let_cont`, UNDER THE PREMISES of `let_cont_forwarded_rebuilt` (the paragraph "THE SHORTCUT" has them all). The answers so made keep the two properties of answers UNDER PREMISES: `answers_avoid k`, if the answers given have it AND THE CONTINUATION OF THE TARGET IS NOT `k` (`answers_forwarded_avoid`); `answers_stable` for bound variables, if the answers given have it AND NO BOUND VARIABLE IS AN ARGUMENT OF THE TARGET (`answers_forwarded_stable`). A rebuilding stays one where the rebuilt term is put for another that ends as it does from every start of the judgement (`rebuilt_target_as`) |
| `known_in_range_parts`, `with_range_parts`, `range_create`, `refines_from_range_unit`, `refines_from_range_tags_unit`, `range_defined`, `range_params`, `range_typed`, `range_aliased`, `range_extended`, `range_follows`, `range_follow_declared`, `range_follow_typed`, `range_follow_simple`, `exit_in_range` (the same section) | the statement of each name | THE RANGE OF A VALUATION (`known_in_range`: the static environment is in range, which is of the numbers of every code that it binds and of what every symbol is bound to (`statics_in_range`), and every variable that the environment knows has in the valuation a value in range; `with_range`: that, with another property). EACH RULE UNDER ITS PREMISES: the environment that knows nothing has it IF THE STATIC ENVIRONMENT IS IN RANGE (`range_create`: premise `statics_in_range statics`, which is of the numbers of the code that it binds and of what the symbols are bound to), which the imports of a unit are, as they bind no code, so that the refinement of two units follows from the judgement with it (premise `numbers_in_range source = true`, as for the other forms of the top); a variable defined keeps it if its value is in range, parameters bound keep it if their values are; a name given a type and two `Simple`s made equal keep it; the three ways of a `Let` keep it (the value that the defining expression gave is in range by `named_run_in_range`); an environment that is not named keeps it IF IT KNOWS NO VARIABLE THAT THE ENVIRONMENT GIVEN DID NOT; and the world of an exit from a start in range is in range: its values, its static environment and its heap. `known_in_range` IS NOT the join's `run_with_values` (the paragraph "THE RANGE OF A VALUATION" says what it gives of it) |
| `rebuilt_answers_at_exits`, `leaves_by_free`, `handler_start_parts`, `answers_through_avoid`, `answers_through_stable`, `apply_cont_through_rebuilt`, `apply_cont_inlined_rebuilt`, `apply_cont_inlined_id_rebuilt`, `let_cont_through_rebuilt`, `let_cont_through_exits_shown` (the same section) | the statement of each name | A HANDLER PUT WHERE ITS ONE APPLICATION IS: a non-recursive `Let_cont` whose continuation is applied, the handler rebuilt under the environment of that application and put there, the `Let_cont` gone. The four rules that take `application_starts` take it WITH ITS HYPOTHESIS THAT THE VALUES OF THE ARGUMENTS ARE IN RANGE: they ask of the environment of the handler a start only where those values are in range. The body rebuilt under `answers_through` (an exit by the continuation is answered as the handler, started by the machine on the values of the exit, leaves; UNDER TWO GUARDS, where one fails the answers permit any ending) is a rebuilding of the `Let_cont` IF THE CODE OF THE BODY IS CLOSED; the application is rebuilt to any term that ends as the rebuilt handler does with the parameters bound, UNDER THE PREMISES of `apply_cont_through_rebuilt`; to a term of the form `let_params` over the parameters that a mask keeps, UNDER THOSE of `apply_cont_inlined_rebuilt` (among them: no parameter is free in any argument); and to that form where a parameter without a `Let` may be its own argument, UNDER THOSE of `apply_cont_inlined_id_rebuilt` (among them: the parameters are distinct, and no parameter that has a `Let` is free in an argument that has one). The new answers keep the two properties of answers UNDER PREMISES (`answers_avoid k` if the answers given have it, the code of the handler is closed and `k` is not free in the handler; `answers_stable` if the answers given have it and no bound variable is free in the handler with its parameters). On the way down every exit of the `Let_cont` is COVERED by the uses of the body with those of the handler, UNDER THE PREMISES of `let_cont_through_exits_shown`. Two general statements: a term whose code is closed, run from closed static code, leaves by no continuation that is not free in it; and the judgement of the way up reads the answers at the exits of the term only. That the term of a rule is the one that Simplify makes is proved by none of them |
| `answers_same_among_avoid`, `answers_same_among_stable`, `exits_admit_outside_here`, `exits_admit_outside_none`, `handlers_rebuilt_in_order`, `let_cont_rec_rebuilt`, `let_cont_rec_exits_shown` (the same section) | the statement of each name | A RECURSIVE `Let_cont` OF WHICH EACH HANDLER HAS ONE ENVIRONMENT OR NONE (`target k`, one function fixed in a rule), and each handler that has an environment is kept, with its continuation, its parameters and its metadata, and rebuilt under it. `target` MAY GIVE NONE ONLY WHERE NO ENTRY THAT THE RULES COUNT REACHES THE HANDLER; that a handler has an environment says nothing of whether a run enters it. ON THE WAY UP (`let_cont_rec_rebuilt`), UNDER ALL ITS PREMISES: the code of the two terms is closed; the rebuilt handlers bind nothing static if the handlers bind nothing static; the rebuilt group binds no continuation that the group does not; the answers have `answers_avoid k` at each continuation `k` that the REBUILT group binds, and `answers_stable params` at each handler that has an environment; EVERY ENTRY INTO A HANDLER STARTS A RUN UNDER THE ENVIRONMENT OF THAT HANDLER (`entries_admit`: an entry from the body, and one from each handler that has an environment; into a handler that has none there is no such entry); the body is rebuilt with the exits by the group left as they are (`answers_same_among`); and each handler that has an environment has, in the rebuilt group, a handler of the same continuation, parameters and metadata that is a rebuilding of it under that environment (`handlers_rebuilt`). THEN the rebuilt group around the rebuilt body is a rebuilding of the `Let_cont`. Of a handler that has no environment no rebuilding is asked (it may stay, change or go); the premises on the whole rebuilt group stand. ON THE WAY DOWN (`let_cont_rec_exits_shown`) every exit of the `Let_cont` is COVERED by one list of uses that covers the exits of the body and those of each handler that has an environment, UNDER ITS PREMISES (the code closed; `entries_admit`). `entries_admit` IS A PREMISE: nothing here proves it of an environment that Simplify makes. The small statements: `answers_same_among` keeps the two properties of answers; `exits_admit_outside` with nothing bound follows from `exits_admit`, and with no environment from a way down that records no use; two groups given handler by handler in the same order give `handlers_rebuilt` and the premise on the continuations bound. That the term of a rule is the one that Simplify makes is proved by none of them. CLOSED INSTANCES of the seven, with all their premises proved together: `FlambdaModelExitsInstances.v` |
| `answers_same_fail_any`, `answers_same_at_fail_any`, `answers_same_among_fail_any`, `answers_dropping_fail_any`, `answers_through_fail_any`, `answers_any_at_fail_any`, `answers_any_at_avoid`, `answers_any_at_stable`, `answers_closed_fail_any`, `answers_closed_avoid`, `answers_closed_stable`, `answers_closed_permits`, `answers_closed_same`, `answers_closed_least`, `rebuilt_answers_weaker`, `rebuilt_closed`, `apply_cont_any_rebuilt`, `let_cont_invalid_rebuilt`, `let_cont_forwarded_closed` (the same section) | the statement of each name | AN EXIT AT WHICH EVERY ENDING IS PERMITTED, for a continuation that is unreachable on the way up. `answers_any_at k after` permits every ending at the exits by `k`. A THIRD PROPERTY OF ANSWERS, `answers_fail_any`: where they permit `Fails` at an exit they permit every ending there. IT IS A PREMISE where a rule needs it, and not the reading of answers: the answers of the top have it, the forms keep it but `answers_forwarded`, and `answers_closed after` (`after`, and every ending where `after` permits `Fails`) is the least answers that permit what `after` permits and have it. A rebuilding under some answers is one under weaker answers (`rebuilt_answers_weaker`, UNDER ITS PREMISE on the two answers at the exits of the term), so under their closure (`rebuilt_closed`). THE LEAF `apply_cont_any_rebuilt`: where the answers permit every ending at the exits by the continuation of an `Apply_cont`, any term is a rebuilding of it. `let_cont_invalid_rebuilt`, A `Let_cont` GONE, UNDER ALL ITS PREMISES: the code of the body is closed; `answers_fail_any after`; `answers_stable params after`; every exit of the body by `k` admits the environment of the handler (`exits_admit`); the handler is rebuilt to `Invalid` under that environment; the body is rebuilt under `answers_any_at k after`. THEN the rebuilt body is a rebuilding of the `Let_cont`. No `answers_avoid` is asked. `let_cont_forwarded_closed`, UNDER ALL ITS PREMISES: those of `let_cont_forwarded_rebuilt` with the body rebuilt under the closure of `answers_forwarded`, and `answers_fail_any after`. NO COMMITTED DEFINITION OR RULE CHANGES. That the upwards environment of Simplify is read with `answers_any_at`, and that the term of a rule is the one that Simplify makes, is proved by none of them. CLOSED INSTANCES, with all the premises of each: `FlambdaModelExitsInstances.v` |
| `answers_kept_at_parts`, `answers_kept_at_avoid`, `answers_kept_at_stable`, `answers_kept_at_fail_any`, `answers_kept_at_permits`, `rebuilt_kept_at`, `let_cont_kept_rebuilt` (the same section) | the statement of each name | A CONTINUATION THAT STAYS, WHERE ITS HANDLER ACCEPTS THE VALUES OF AN EXIT OR NOT. `accepts metadata w`: the values of the exit are of the kinds that the handler gives its parameters and of what it states of them (the test of the machine before it binds them). `answers_kept_at k metadata mask after`: at an exit by `k`, where the handler accepts the values, the rebuilt term leaves by `k` with the values that the mask keeps; WHERE IT DOES NOT, EVERY ENDING IS PERMITTED (the `Let_cont` of `k` goes wrong there); at the other exits, `after`. The committed form of a `Let_cont` that stays (`answers_dropping k mask (answers_same_at k after)`) asks the values kept AT EVERY exit by `k`; it permits no more than this one (`answers_kept_at_permits`), so a rebuilding under it is one under this one (`rebuilt_kept_at`), and the committed rules of an `Apply_cont` serve as they are. The form keeps the three properties of answers. `let_cont_kept_rebuilt`, UNDER ALL ITS PREMISES, which are those of `let_cont_dropping_rebuilt` with the body rebuilt under this form: the code of the body and that of the rebuilt body are closed; `answers_avoid k after`; `answers_stable params after`; the mask fits the rebuilt handler (`mask_fits`) and the metadata are kept by it (`metadata_kept`); every exit of the body by `k` admits the environment of the handler (`exits_admit`); the body is rebuilt under `answers_kept_at k metadata mask after`; the handler is rebuilt under that environment. THEN the `Let_cont` of the rebuilt handler, with the parameters that the mask keeps, around the rebuilt body is a rebuilding of the `Let_cont`. NO COMMITTED DEFINITION OR RULE CHANGES. That a term of Simplify is read with this form is proved by none of them. CLOSED INSTANCES, with all the premises of each: `FlambdaModelExitsInstances.v` |
| `exits_admit_none`, `let_cont_no_use_rebuilt`, `rebuilt_let_cont_jump`, `rebuilt_let_cont_unused` (the same section) | the statement of each name | A NON-RECURSIVE `Let_cont` THAT IS NOT MADE AGAIN, three results. `let_cont_no_use_rebuilt`, NO USE, UNDER ALL ITS PREMISES: the code of the body is closed; the body has no exit by `k` that the handler accepts (`exits_shown` with no use); the body is rebuilt under `answers_any_at k after`. THEN the rebuilt body is a rebuilding of the `Let_cont`; nothing is asked of the handler, and neither `answers_fail_any` nor `answers_stable` of the answers. `exits_admit_none`: a term with no such exit admits any environment for a handler, with any property. `rebuilt_let_cont_jump`: a term that is rebuilt to a `Let_cont` whose handler has no parameter (`hm_params_kinds metadata = []`) around ONE APPLICATION OF ITS CONTINUATION, with no argument and no trap action, is rebuilt to the handler. `rebuilt_let_cont_unused`: a term that is rebuilt to a `Let_cont` around a body whose code is closed and IN WHICH THE CONTINUATION IS NOT FREE is rebuilt to that body. NOT COVERED by that last rule: a rebuilt body in which the continuation is named by a trap action only (it is free there in the model; by the account, Simplify's count leaves such uses out). That the term of a rule is the one that Simplify makes is proved by none of them. CLOSED INSTANCES, with all the premises of each: `FlambdaModelExitsInstances.v` |
| `refines_from_start_unit`, `imports_statics_valid`, `refines_from_valid_unit`, `refines_from_valid_tags_unit`, `expr_refines_from_stronger`, `rebuilt_under_stronger`, `exits_shown_stronger` (the same section) | the statement of each name | THE TOP FROM ANOTHER ENVIRONMENT, AND A JUDGEMENT AT A STRONGER PROPERTY. `refines_from_start_unit`: `refines_from_unit` at ANY environment, UNDER ALL ITS PREMISES: a run of the source unit from its imports starts under that environment with a valuation that is `good` (THE START IS A PREMISE; the environment may know the symbols that the unit imports); `numbers_in_range source = true`; and the judgement `expr_refines_from good` of the two units under that environment. `imports_statics_valid`: what the imports of a unit bind the symbols to is valid (`FlambdaClosuresSpec.statics_valid`). So, from the environment that knows nothing, two forms of the top more, with the property that the static environment is valid: with the tags (`refines_from_valid_tags_unit`), and with the tags and the range (`refines_from_valid_unit`); each has the one premise `numbers_in_range source = true` beside the judgement. A JUDGEMENT AT A PROPERTY IS ONE AT A STRONGER PROPERTY, UNDER ITS PREMISE that the stronger gives the weaker at the environment of the judgement: `expr_refines_from_stronger`, `rebuilt_under_stronger`. FOR THE WAY DOWN THAT IS NOT ENOUGH, the uses have to show the stronger property: `exits_shown_stronger` has a second premise, that at each use of the list a start with the weaker property, whose variables and static environment are in range, gives SOME start with the stronger from the same variables. Nothing here gives that premise of a property and an environment of Simplify. CLOSED INSTANCES, with all the premises of each: `FlambdaModelExitsInstances.v` |
| `apply_cont_answers_at`, `answers_mapped_avoid`, `answers_mapped_stable`, `answers_mapped_fail_any`, `apply_cont_mapped_rebuilt`, `apply_cont_reordered_rebuilt`, `answers_first_free_avoid`, `answers_first_free_stable`, `answers_first_free_fail_any`, `apply_cont_first_rebuilt` (the same section) | the statement of each name | AN `Apply_cont`: THE ANSWERS AT ITS OWN EXITS, AND ITS VALUES MAPPED. `apply_cont_answers_at`: an `Apply_cont` is judged by the answers at the exits by its continuation only; answers that say the same there may be put for others. `answers_mapped k g after`: what `after` says, of an exit by `k`, of that exit with its values mapped by `g`. `apply_cont_mapped_rebuilt`, THE LEAF, UNDER ALL ITS PREMISES: from every start of the judgement, new arguments have the values of the arguments of the application mapped by `g`; the numbers of the application with the new arguments are in range where those of the application are; and the application with the new arguments is rebuilt to a term under `after`. THEN that term is a rebuilding of the application under `answers_mapped`. `answers_reordered k inv used after` is that form at the map that puts the values that a first mask keeps before those that a second keeps, and `apply_cont_reordered_rebuilt` is its leaf, with one premise (the application with its arguments so put is rebuilt under `after`). `answers_first_free k after`: what `after` says, of an exit by `k`, of that exit with SOME first value. `apply_cont_first_rebuilt`, UNDER ALL ITS PREMISES: the arguments after the first have the values of those of the application (`simple_as`); and `after` permits, at an exit by `k` whose first value is the constant, that the rebuilt term leaves with that exit. THEN the application with the constant for its first argument is a rebuilding of the application under `answers_first_free k after`. The two forms keep the three properties of answers. WHAT THE TWO FORMS ARE FOR is an account of Simplify that the writer of the rules was given and read; of the lines of the compiler that the account names, and of Simplify's Rocq text, the writer of the rules read none (the paragraph says it); that an entry of Simplify's upwards environment, or its accumulator, reads as one of them is proved by none of these. NOT COVERED: a rewrite with extra parameters. CLOSED INSTANCES, with all the premises of each: `FlambdaModelExitsInstances.v` |
| `within_all_nil`, `within_all_cons`, `within_all_parts`, `outers_known_parts`, `outers_known_nil`, `outers_known_cons`, `outers_known_here`, `outers_known_more`, `within_all_follows`, `within_all_defined`, `within_all_extended`, `exits_shown_all_here`, `exits_shown_all_within` (the same section) | the statement of each name | WHAT A LIST OF OUTER PLACES KNEW, for a way down that says the exits of each term with every outer place kept. `within_all good outers` is `within` once for each pair (an environment, variables) of the list, that of the first pair outermost: the valuation is `good` and, for each pair, it satisfies the environment strictly and gives its variables of terms the values that the variables of the pair give them (`within_all_parts`). `outers_known tenv outers`, THE LISTS THAT THE PROPERTY IS KEPT FOR: each environment of the list is well formed, and `tenv` knows every variable that it knows. The list of no place is one; one more place may be put in front, UNDER THOSE TWO PREMISES of it (`outers_known_cons`; the environment itself, if it is well formed: `outers_known_here`); and a list known to an environment is known to one that knows every variable that the first knows (`outers_known_more`). THE PROPERTY IS KEPT where the committed rules keep `within`, once for each place, EACH UNDER ITS PREMISES: it follows a `Let` (`within_all_follows`: the list is known to the environment, the environment does not know the variable of the `Let`, and the property given follows the `Let`); it is kept where a variable is bound that the environment does not know (`within_all_defined`); and where the valuation has become one that keeps what the environment knew, as at the answer of an equation or of a meet (`within_all_extended`). `exits_shown_all good tenv e k metadata uses`: `exits_shown` at `within_all good outers`, for every list known to `tenv`. It gives `exits_shown` at `good` (`exits_shown_all_here`) and, where `tenv` is well formed, the exits seen from every start of the term at the property with any known list kept (`exits_shown_all_within`): what the committed rules of a `Let_cont` ask of the body. NOTHING HERE IS A NEW RULE OF A TERM: the committed rules, which hold of every property, are used at `within_all good outers`. That a way down of Simplify has this form is proved by none of them. CLOSED INSTANCES, with all the premises of each: `FlambdaModelExitsInstances.v` |
| `quiet_keeps_statics`, `apply_leaves_by`, `apply_returns_kinds` (the same section; in `FlambdaModelCallsSpec.v`, the proofs in `FlambdaModelCallsProofs.v`) | the statement of each name | WHAT THE MODEL'S MACHINE DOES AT A CALL: THREE FACTS OF THE MODEL ALONE. `quiet_keeps_statics`, UNDER ITS PREMISE (the term binds nothing static, `binds_statics`): at every exit of the term run alone the static environment is that of the start. A call is such a term, whatever code it runs: the machine has no step for a call of code whose body binds something static. `apply_leaves_by`, UNDER ITS PREMISE (the static code is closed): a call run alone leaves by its return continuation or by its exception continuation. `apply_returns_kinds`, UNDER ALL ITS PREMISES (the static code is closed; the two continuations of the call differ): the values of an exit of the call by its return continuation are of the kinds of its return arity, unarized. It is of every exit of the whole run of the call, through the calls that an over-application makes; the model had it of one step. NOT SAID: anything of the values of an exit by the exception continuation (the machine lets code raise any number of values of any kinds), and anything of what a return arity states beyond kinds (the machine does not test it). CLOSED INSTANCES, with all the premises of each: `FlambdaModelCallsInstances.v` |
| `apply_exits_shown`, `apply_exits_shown_other`, `results_start_declared`, `declared_knows`, `good_declares_always`, `good_declares_within_all`, `good_declares_tags`, `good_declares_range` (the same section and files) | the statement of each name | THE WAY DOWN OF A CALL. The values of an exit of a call are not arguments that the term names: they are what the model's machine makes of the call: what the code that runs returns or raises or, where the call is a partial application, the value of the partial application, with no code run (after what the code raises, the exception continuation is given the values of the extra arguments of the call, which the term does name; no rule here uses that the last values of such an exit are those). `results_start good tenv metadata tenv' results`: THE ENVIRONMENT `tenv'` AND THE `Simple`s `results` FOLLOW A CALL under `tenv`, for a handler with this metadata: from a start under `tenv` whose variables are in range, and for ANY values in range of the kinds that the handler gives its parameters and of what it states of them, a run starts under `tenv'`, with the same static environment and variables in range, in which `results` hold those values. `apply_exits_shown`, UNDER ITS PREMISE (`results_start`): the exits of a call by a continuation, ANY continuation, WHOSE VALUES THE HANDLER ACCEPTS (the exits that `exits_shown` is about: values of the kinds that the handler gives its parameters and of what it states of them), are shown by the one use `(tenv', results)`; it is the same rule for the return continuation and for the exception continuation, and for a call of any kind. `apply_exits_shown_other`, UNDER ITS PREMISES (the continuation is neither of the two of the call): no use. `results_start_declared`, UNDER ALL ITS PREMISES (the environment has the model's invariant; the variables are all different and the environment knows none of them; their kinds are those that the handler gives its parameters; the property of valuations follows their definition, `good_declares`): the environment with those variables defined at those kinds, and the variables, follow the call. `declared_knows`: the environment with parameters defined knows every name that the environment knows, at any name mode (so a list of outer places that is known to the environment of the call is known to the environment of the use). `good_declares good tenv params`: from a start under `tenv`, the property holds, under the environment with the parameters defined, of the valuation with the parameters bound to values in range of their kinds. Four rules give it: for the property that every valuation has; for a property with a list of outer places kept (`within_all`), UNDER ITS PREMISES (the list is known to the environment, `outers_known`; the environment knows none of the variables; the property inside has it); for a property with the tags (`with_tags`), UNDER ITS PREMISES (the invariant; the variables different and not known; the property inside has it); for a property with the range (`with_range`), where the property inside has it. TWO RULES GIVE `results_start`: `results_start_declared`, for the environment that defines the variables at their kinds and knows nothing more of them; and `results_start_bound` (the row of the environment of parameters), for such an environment in which variables are then given types of what the HANDLER states of its parameters. NO RULE HERE GIVES IT FOR A USE WHOSE TYPES SAY MORE THAN THE HANDLER STATES: `results_start` is a condition on runs and may hold of such an environment (the paragraphs say which calls that leaves out, by the accounts). FOR SUCH A USE THE EXITS OF THE CALL ARE SHOWN UNDER A PREMISE ABOUT ITS RUNS (`exits_shown_accepted`, its own row), which no rule here gives. That a use that Simplify records reads as the use of `apply_exits_shown` is proved by none of these. CLOSED INSTANCES, with all the premises of each: `FlambdaModelCallsInstances.v` |
| `call_as_same`, `call_as_trans`, `call_as_simples`, `apply_rebuilt_as` (the same section and files) | the statement of each name | THE WAY UP OF A CALL THAT IS KEPT, ITS TWO CONTINUATIONS LEFT AS THEY ARE. `call_as good tenv ap ap'`: from a start under `tenv` where the call `ap` has a step, the call `ap'` has the same step. It holds of a call and itself (`call_as_same`) and of two in a row (`call_as_trans`). `call_as_simples`, UNDER ALL ITS PREMISES (the call has a callee; the new callee, and each new argument, has from every start the value of the one that it replaces, `simple_as`): the call with its callee and its arguments so replaced (the model's `with_callee_and_args`) does as the call does. `apply_rebuilt_as`, UNDER ALL ITS PREMISES (`call_as`; and the answers permit, at every exit of the first call from a start that the judgement counts, that the rebuilt term leaves as the term does, with the same world): the second call is a rebuilding of the first under those answers. The premise on the answers is one direction, and is asked of no other exit. `call_as` IS AN EQUALITY OF STEPS OF THE MACHINE, NOT OF THE TWO CALLS AS THEY ARE WRITTEN, and it asks nothing where the first call has no step. The rules that give it are for a call and itself, for two in a row, for the callee and the arguments replaced, and for the kind made direct at the code of the closure that the callee is (`call_as_direct`, its own row); each leaves the two continuations as they are. A CALL WHOSE CONTINUATIONS ARE NOT LEFT AS THEY ARE HAS ITS OWN RULES, in the two rows after this one: two other continuations; a new continuation whose handler gives what the call returns to the return continuation. NO RULE HERE IS FOR a call whose exception continuation has gained extra arguments, nor for a kind changed in another way, nor for a direct call that names other code than the code of the closure that its callee is. A call that is inlined is not a call that is kept. HOW MANY CALLS OF A PROGRAM THE RULES OF THE WAY UP REACH HAS NOT BEEN COUNTED BY THE WRITER OF THE RULES. That the call that Simplify makes on the way up is the second call of a rule is proved by none of these. CLOSED INSTANCES, with all the premises of each: `FlambdaModelCallsInstances.v` |
| `with_continuations_same`, `world_renamed_parts`, `apply_renamed_rebuilt` (the same section; in `FlambdaModelCallsSpec.v`, the proofs in `FlambdaModelCallsProofs.v`) | the statement of each name | THE WAY UP OF A CALL WHOSE TWO CONTINUATIONS BECOME TWO OTHERS. `with_continuations ap k exn`: the call with `k` for its return continuation and `exn` for its exception continuation, and nothing else changed; with its own two it is the call (`with_continuations_same`). `world_renamed ap k' exn' w`: the world of an exit of the call, as the call with the continuations `k'` and `exn'` leaves it: by `k'` where the call leaves by its return continuation, by `exn'` where it leaves by its exception continuation, and the world itself at any other exit; the values, the static environment, the heap and the reads are those of the exit. `world_renamed_parts` states those three cases. `apply_renamed_rebuilt`, UNDER ALL ITS PREMISES (the two continuations of the call differ; the second call does as the call with the two other continuations does, `call_as`; the answers permit, at every exit of the call from a start that the judgement counts, that the rebuilt term leaves with the world so renamed): the second call is a rebuilding of the call under those answers. The premise on the answers is one direction, and is asked of no other exit. WHICH ANSWERS PERMIT IT IS NOT SAID BY THIS RULE: the answers of the top (`answers_same`) permit, at an exit, only that the rebuilt term leaves with the world of that exit, by the same continuation. That the two continuations that Simplify gives a call are `k'` and `exn'` of this rule, and that the answers where it does so permit the renamed world, is proved by none of these. CLOSED INSTANCES, with all the premises of each: `FlambdaModelCallsInstances.v` |
| `returns_accepted_kinds`, `returns_accepted_kept_at`, `apply_under_new_rebuilt` (the same section and files) | the statement of each name | THE WAY UP OF A CALL PUT UNDER A NEW CONTINUATION. `call_under_new ap k' ys metadata`: the `Let_cont` that binds the new continuation `k'` to a handler with the parameters `ys` and this metadata, which applies the return continuation of the call to `ys` (`forwarding_handler`), around the call with `k'` for its return continuation. `returns_accepted good tenv after ap metadata`: at every exit of the call by its return continuation, from a start that the judgement counts, a handler with this metadata accepts the values (`accepts`: they are of the kinds that it gives its parameters and of what it states of them), or the answers permit every ending. `apply_under_new_rebuilt`, UNDER ALL ITS PREMISES (the two continuations of the call differ; `k'` is not its exception continuation; the parameters `ys` are all different, and as many as the kinds of the metadata; `returns_accepted`; a term is a rebuilding of the call under the new continuation, under the answers): that term is a rebuilding of the call, under the same answers. WHY `returns_accepted` IS A PREMISE: the model's machine has no step where a handler is given values that it does not accept, and it does not test, where code returns, what a return arity states beyond kinds; so under a handler that states more than kinds the call under the new continuation may go wrong where the call does not. Two rules give the premise. `returns_accepted_kinds`, UNDER ALL ITS PREMISES (the two continuations of the call differ; the kinds of the metadata are those of the return arity of the call, unarized; the metadata states nothing beyond kinds): by `apply_returns_kinds`. `returns_accepted_kept_at`, UNDER ITS PREMISE (a second handler accepts no value that this one does not): for the answers of a continuation that stays with that second handler (`answers_kept_at` at the return continuation of the call, with any mask), which permit every ending where that handler does not accept the values. NO RULE HERE GIVES `returns_accepted` OTHERWISE FOR A HANDLER THAT STATES MORE THAN KINDS. `call_under_new` gives the parameters to the return continuation as they are; the rules of an `Apply_cont` and of a `Let_cont` of `FlambdaModelExitsSpec.v` are for the rebuilding of it. That the wrapper that Simplify makes around a call is a rebuilding of `call_under_new` is proved by none of these. CLOSED INSTANCES, with all the premises of each: `FlambdaModelCallsInstances.v` |
| `params_start_declared`, `declared_in_scope`, `good_typed_always`, `good_typed_within_all`, `good_typed_tags`, `good_typed_range`, `params_start_equation`, `results_start_bound`, `apply_exits_admit`, `fresh_params_exist` (the same section and files) | the statement of each name | THE ENVIRONMENT OF PARAMETERS BOUND TO WHAT A CALL GIVES, WITH TYPES OF WHAT THE HANDLER STATES. `params_start good good' tenv metadata params target`: THE ENVIRONMENT `target` FOLLOWS THE BINDING OF THE PARAMETERS, for a handler with this metadata: from a start under `tenv`, with the parameters bound to ANY values in range of the kinds that the handler gives them and of what it states of them, a run starts under `target`, with the same static environment and a valuation that has `good'`. `params_start_declared`, UNDER ALL ITS PREMISES (those of `results_start_declared`: the environment has the model's invariant; the variables are all different and the environment knows none of them; their kinds are those that the handler gives its parameters; `good_declares`): the environment with the parameters defined at their kinds follows it. `declared_in_scope`, UNDER ALL ITS PREMISES (the invariant; the variables all different and not known): each variable so defined may occur in terms under that environment. `params_start_equation`, UNDER ALL ITS PREMISES (an environment follows the binding; the parameters are all different; the variable is the parameter at a position at which the metadata has a kind and an entry of what the handler states; the variable, and every variable free in the type, may occur in terms under the environment; EVERY VALUE OF THAT KIND THAT IS OF WHAT THE HANDLER STATES AT THAT POSITION HAS THE TYPE, under any valuation; the property of valuations follows the equation, `good_typed`): the environment with the variable given that type (`Typing_env.replace_equation`) follows the binding. The type is a parameter of the rule. `good_typed good good' tenv x ty`: where `good` holds of a valuation under the environment, and the value that the valuation has for `x` has the type, `good'` holds of that valuation under the environment with the equation. Four rules give it: for the property that every valuation has; for a property with a list of outer places kept (`within_all`), where the property inside has it; for a property with the tags (`with_tags`), UNDER ITS PREMISES (under every valuation, no name under a `Get_tag` relation in the type holds an immediate, `type_tags_of_blocks`; the property inside has it); for a property with the range (`with_range`), where the property inside has it. `results_start_bound`, UNDER ALL ITS PREMISES (the parameters are all different, and as many as the kinds of the metadata; `params_start`, with one property for both places): the environment, with the parameters as the `Simple`s, follows the call (`results_start`, the premise of `apply_exits_shown`). `apply_exits_admit`, UNDER ITS PREMISE (`params_start`): the exits of a call by a continuation, ANY continuation, admit the environment for a handler with those parameters and that metadata (`exits_admit`, a premise of the rules of a `Let_cont` of `FlambdaModelExitsSpec.v`). `fresh_params_exist`: for any environment and any list of kinds there are variables of those kinds, all different, that the environment does not know. WHAT THE TYPES MAY SAY IS WHAT THE HANDLER STATES OF ITS PARAMETERS, AND NO MORE: NO RULE HERE GIVES `params_start` OR `results_start` FOR A USE WHOSE TYPES SAY MORE THAN THAT. The model has no type of a subkind that says something (its `unknown_with_subkind` takes a kind), so no rule here names the type that Simplify gives a value. That a use that Simplify records reads as the use of a rule is proved by none of these. CLOSED INSTANCES, with all the premises of each: `FlambdaModelCallsInstances.v` |
| `call_as_direct` (the same section and files) | its statement | A CALL MADE DIRECT. `call_as_direct`, UNDER ALL ITS PREMISES (the call has a callee; from every start under the environment, a value of the callee is a closure of the code `c`): the call with its kind made `Direct c` (the model's `with_call_kind`) does as the call does (`call_as`), whatever the kind of the call is. With `apply_rebuilt_as` it is a rebuilding of the call. It is one way: where the call has a step. The model has it of a call of unknown arity, as an equivalence: of two states (`apply_indirect_known_statement` of its `semantics/FlambdaApplySpec.v`), and of two terms under an environment of whose callee's type the prover proves an entry (`apply_direct_proved_statement` of its `simplify/FlambdaSimplifyApplySpec.v`, after which this statement is written; `callee_code_proved_statement` of that file gives the premise here from such an answer of the prover). WHAT IT DOES NOT SAY: ANYTHING OF A CALL OF A CLOSURE WHOSE CODE SIMPLIFY REBUILDS UNDER A NEW CODE ID. The rule is for the code of the closure that the callee is, and for no newer version of it: on the model's machine a direct call of a closure of other code than the code named has no step. So `call_as` fails of a call and the direct call of a newer version of the code of its callee WHERE THERE IS A START under the environment at which the call has a step and its callee is a closure of the older code: there the second call has not that step. Of the starts at which the call has no step `call_as` asks nothing. The model states that replacement of another machine (`semantics/FlambdaCodeAgeCallsSpec.v`), which no rule here is about. HOW MANY DIRECT CALLS OF A PROGRAM NAME THE CODE OF THE CLOSURE THAT THEIR CALLEE IS HAS NOT BEEN COUNTED BY THE WRITER OF THE RULES. That the code id that Simplify gives a call is `c` of this rule is proved by none of these. CLOSED INSTANCES, with all the premises: `FlambdaModelCallsInstances.v` |
| `exits_shown_accepted` (the same section and files) | its statement | A USE WHOSE TYPES SAY MORE THAN THE HANDLER STATES, UNDER A PREMISE ABOUT THE RUNS. `exits_shown_accepted`, UNDER ALL ITS PREMISES (every exit of the term by the continuation, from a start that the judgement counts, that a handler with the metadata `metadata` accepts is accepted by a handler with `metadata'`; the uses show the exits of the term by that continuation for a handler with `metadata'`): the uses show them for a handler with `metadata`. It is for any term. FOR A CALL: `metadata` is the handler's; `metadata'` states what the types of the use say; `params_start_declared`, `params_start_equation`, `results_start_bound` and `apply_exits_shown`, taken at `metadata'`, give the second premise; the first says that what the call gives the continuation, where the handler accepts it, is of what `metadata'` states. NO RULE HERE GIVES THE FIRST PREMISE OF A CALL: the model's machine tests neither what a return arity states beyond kinds nor what is raised. THE RULE DECIDES NOTHING ABOUT WHAT CODE RETURNS OR RAISES: where the premise fails of some run, the rule says nothing. That the exits of a call that Simplify keeps are of what its use states is proved by none of these. CLOSED INSTANCES, with all the premises: `FlambdaModelCallsInstances.v` (of an application of a continuation to a constant, not of a call) |
| `target_valued_in_range` (the section "The range of the valuation of the target of a join") | `target_valued_in_range_statement`, in `FlambdaModelJoinTargetRangeSpec.v` | OF THE MODEL ONLY, AND OF NO JOIN BY NAME: for one use of a join, a valuation of that use and a second valuation. UNDER SEVEN PREMISES the second valuation gives every variable that the target knows a value in range (`valued_in_range`, the second part of `known_in_range` of the rules for exits). THREE OF THE PREMISES ARE OWED BY WHO USES THE THEOREM: the use knows every variable that the source knows; every variable that the target knows is known to the source or has a definition in the analysis (it FAILS where the target knows a variable that the source does not know and that has no definition in the analysis; IT FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no file of this folder: the join brings into the target, under its own name, a variable that the uses know, every use on some instances and one use of two on others, and that the source does not know, and the analysis has no definition for it; whether a meet of the last phase of a join can define such a variable too is not known here; a closed instance at which it fails is the row of `use_witness_not_in_range`: its target is CHOSEN, and the contract of a join is proved of it; no join is computed there); a constant that a definition has at this use is in range. A CLOSED INSTANCE HAS THE THREE WITH NOTHING TO SHOW: the row of `joined_in_range_witnessed` (its source and its target know no variable, and its analysis has no definition). Nothing of the static environment, and nothing of the names under a relation of the tag |
| `target_valued_in_range_at_use` (the section "The range of the valuation of the target of a join, at one use") | `target_valued_in_range_at_use_statement`, in `FlambdaModelJoinTargetRangeUseSpec.v` | OF THE MODEL ONLY, AND OF NO JOIN BY NAME: the conclusion of `target_valued_in_range` (a second valuation gives every variable that the target knows a value in range), for one use, WITH TWO PREMISES CHANGED. The second has one case more: every variable that the target knows is known to the source, OR TO THIS USE, or has a definition in the analysis. The last asks that the second valuation gives the variables that THE USE knows what the first gives them (in the place of the variables that the source knows). So it speaks of a join that brings a variable in (a variable that the target knows, that the source does not know and that the analysis has no definition for), AT A USE THAT KNOWS EVERY SUCH VARIABLE. THREE OF THE PREMISES ARE OWED BY WHO USES THE THEOREM: the use knows every variable that the source knows; the second (IT FAILS AT A USE THAT DOES NOT KNOW ONE OF THE VARIABLES BROUGHT IN; on instances of the model's own join, computed and not proved, in no file of this folder, one use of two knows such a variable; ITS REACH IS NOT COUNTED); a constant that a definition has at this use is in range. A CLOSED INSTANCE HAS THE THREE AT EVERY USE THAT IS NOT BOTTOM: the row of `in_range_use_witnessed`, of a target that is CHOSEN and knows a variable brought in, with the analysis that has no definition; no join is computed there. Nothing of the static environment, and nothing of the names under a relation of the tag |
| `tags_instance_target`, `tags_do_not_pass_join` (the section "A witness: the property of the tags does not pass a join of the model") | the statement of each name, in `FlambdaModelTagsJoinInstanceSpec.v` | A WITNESS, NOT A RESULT ABOUT SIMPLIFY: one join that the model's functions compute (`model_join`, the model's counterpart of the compiler's n-way join, with `compiler_choices`), of three uses of a parameter that is an immediate at one and a block at the two others. The target has, in the extension for blocks of the type of the parameter, "a variable is the tag of the parameter". OF THE VALUATION OF THE FIRST USE THAT THE SPEC FILE WRITES, IN WHICH THE PARAMETER HOLDS AN IMMEDIATE (a valuation; no term is stepped and no run is observed): the valuation of the use has `tags_of_blocks` at the use, the valuation of the target has all that the contract of a join says of it, and NO valuation that agrees with the valuation of the use on what the use knows has `tags_of_blocks` at the target. So `tags_of_blocks` is not kept by every join. It is one join of the model: nothing is said of the compiler's join, nor of another join |
| `type_tags_give_tags_read`, `tags_give_tags_read`, `type_tags_read_agreeing`, `tags_read_agreeing`, `tags_read_blocks`, `tags_read_create`, `tags_read_defined`, `tags_read_params`, `tags_read_typed`, `tags_read_aliased` (the section "The property of the tags as the meaning of types reads a type") | the statement of each name, in `FlambdaModelTagsReadSpec.v` | Of the model only. `tags_read`: each name of an environment that has a value has it of its type in this sense: a `Get_tag` relation is on a name that holds no immediate, asked only where the value is in the part of the type that has the relation (the recursion of `type_satisfied`). The old property `tags_of_blocks` gives it, of a type and of an environment; it depends on the valuation only through the variables that the type mentions and, of an environment that is well formed, through those that the environment knows; with strict satisfaction it gives what the Switch on a tag takes (`tags_blocks` with this property); the five steps of an environment keep it (the statements of `tags_create`, `tags_defined`, `tags_params`, `tags_typed`, `tags_aliased` with this property; the one of a name given a type asks the new type of the value of the name). NOT HERE: that a join or a meet keeps it (the two rows below) |
| `tags_read_kept_by_meet_not_proved`: STATED, NOT PROVED. A DEFINITION, NOT A THEOREM | the definition of that name, in `FlambdaModelTagsReadSpec.v` | STATED, NOT PROVED: no theorem has it. It says: an equation added by the model's meet (`model_add_equation`) keeps `tags_read`, of a valuation that satisfies what the meet answers and has the property before, where the type added has the property of the value of the name. What is known: one closed instance of its premises with its conclusion is proved (`tags_read_meet_witness`, in the unit of the witnesses, in this range); a test outside this tree, WHICH IS NOT A PROOF, with the test function that is proved to decide the property (the unit after this one), found no failure on 28 meets that the model's functions compute, in 18098 cases that it enumerated; 12 of the 28 meets (4430 cases) were seen to need the join inside the meet. What a case is (some valuations are counted more than once), what the test checks of a case (some of the premises, not all) and how the need of the join was seen are said in the section of the witnesses, in this range. Why it is not proved: it is about what the model's meet does on values, and the model has not shown that its meet is right on values. A unit that needs the property after a meet carries `tags_read` of the new environment as a premise of its own. WHAT THAT PREMISE LEAVES OUT, as far as is known: the model's file of the meaning of types says (`types/grammar/FlambdaTypeMeaningSpec.v`, its head at `Get_tag`) that the compiler's unboxing records the relation of a parameter that may be an immediate, and passes the tag 0 on the paths where it is one; on such a path `tags_read` is false by its definition, as `tags_of_blocks` is, so a unit that carries it says nothing of those paths |
| `tags_read_kept_by_join_not_proved`: STATED, NOT PROVED. A DEFINITION, NOT A THEOREM | the definition of that name, in `FlambdaModelTagsReadSpec.v` | STATED, NOT PROVED: no theorem has it. It says: the model's join (`model_join`, the model's counterpart of the compiler's n-way join, and no other join) keeps `tags_read`, where the valuation of a use satisfies the use and the source and has the property at both, and the valuation of the target has what the contract of the join says. What is known: one closed instance of its premises with its conclusion is proved, on the join at which `tags_of_blocks` fails (`tags_read_join_witness`, in the unit of the witnesses, in this range); the premise at the source excludes a valuation of a second join, at which a use has lost a relation of the source (`tags_read_at_lost_instance`, the same unit; that theorem does not say that the property fails at the target for that valuation); the same test outside this tree, WHICH IS NOT A PROOF, found no failure on 20 joins that the model's functions compute, in 12519 cases that it enumerated (a use, a valuation of it and a valuation of the target; some are counted more than once, and the test checks some of the premises, not all: the section of the witnesses, in this range, says which). The contract of a join of environments is not seen to give the property. A unit that needs the property at the target of a join carries `tags_read` of the target as a premise of its own. WHAT THAT PREMISE LEAVES OUT, as far as is known: the model's file of the meaning of types says (`types/grammar/FlambdaTypeMeaningSpec.v`, its head at `Get_tag`) that the compiler's unboxing records the relation of a parameter that may be an immediate, and passes the tag 0 on the paths where it is one; on such a path `tags_read` is false by its definition, as `tags_of_blocks` is, so a unit that carries it says nothing of those paths. Nothing is said of the compiler's binary join |
| `type_tags_read_b_iff`, `tags_read_b_iff` (the section "A test that decides the property of the tags") | the statement of each name, in `FlambdaModelTagsReadTestSpec.v` | Of the model only. The property `tags_read` as functions that answer a boolean (`type_tags_read_b` of a type and a value, `tags_read_b` of an environment), written beside the model's test of the meaning of types (`type_satisfied_b`). The test of a type answers `true` exactly when the type has the property of the value; the same of an environment. So an answer `false` says that the property fails of that valuation, in the model's terms; it says nothing of whether the compiler makes that environment or that valuation |
| `tags_read_join_witness`, `tags_read_at_lost_instance`, `tags_read_meet_witness` (the section "Witnesses: the property of the tags on two joins and a meet of the model") | the statement of each name, in `FlambdaModelTagsReadInstancesSpec.v` | WITNESSES, NOT RESULTS ABOUT SIMPLIFY: two joins and one meet that the model's functions compute (`model_join` and `model_add_equation`, the model's counterparts of the compiler's n-way join and of its meet, with the compiler's choices), and valuations that the Spec file writes (no term is stepped and no run is observed). On the join at which `tags_of_blocks` fails, the premises of the definition `tags_read_kept_by_join_not_proved` hold together, each as it is written there, and its conclusion with them: `tags_read` holds at the use, at the source and at the target, and `tags_of_blocks` fails at the target. On a join where a use has lost a relation of the source, a valuation in which the name of the relation holds an immediate has not `tags_read` at the source (so the premise at the source leaves it out), and one in which it holds a block has it at the use, the source and the target. On a meet that copies the type of a name, with its extension, into the extension of a case of the type of another name, the premises of `tags_read_kept_by_meet_not_proved` hold together, with its conclusion. THE TWO DEFINITIONS STAY STATED, NOT PROVED: an instance shows that their premises can hold together and that they are true there; it does not show them. Nothing is said of the compiler's join or meet |
| `simplify_apply_cont_down` (the section "Apply_cont: the way down and the way up") | `simplify_apply_cont_down_statement` | THE WAY DOWN `simplify_apply_cont`: under the readings, the groups of contracts and ALL the premises that it shows, a `down_to_up` that gives `Q` on return for every accumulator whose uses of each continuation `k` read as new ones before the old, the new ones showing the exits of the model's `Apply_cont` by `k` (`exits_shown`), and for data that describe the `Apply_cont`, makes `simplify_apply_cont` give `Q` on return. The exits shown are those of runs that start with `good`, with closed static code, in range, and with values of the kinds and subkinds of the handler's parameters. It does not say that `down_to_up` is called, nor that `simplify_apply_cont` returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `type_simple_in_term` of `simples` (coverage and conditions: the simple that reads as the tagged 0 and the empty environment, with the outer kind of a type preserved); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `simplify_apply_cont_within` (the section "Apply_cont: the way down and the way up") | `simplify_apply_cont_within_statement` (`SimplifyApplyContWithinSpec.v`) | THE WAY DOWN, EVERY OUTER PLACE KEPT: as `simplify_apply_cont_down`, with its premises and those on `kept`, but the continuation is told that the new uses of each continuation show its exits at `within_all good outers` for every list `outers` that the environment knows (`exits_shown_all`), that the environment of each use keeps the environment of the call (the form's `uses_know`: the model's `typing_env_kept`, and the simples bound at the normal mode), and that a relation `kept` between accumulators (any, transitive and kept by the two calls on the accumulator) holds from the accumulator given to the one handed on. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `type_simple_in_term` of `simples` (coverage and conditions: the simple that reads as the tagged 0 and the empty environment, with the outer kind of a type preserved); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. ON RUNS: reach not shown |
| `rebuild_apply_cont_up` (the same section) | `rebuild_apply_cont_up_statement` | THE WAY UP `rebuild_apply_cont`, under ALL the premises that it shows: the `Apply_cont` has no trap action, the use is not specialised, the continuation has no shortcut, no rewrite and no handler inlined in place, and stays or is unreachable. An `after_rebuild` that gives `Q` on return for every rebuilt term accepted by `rebuilt_under`, relative to the answers that the accumulator reads as and to starts in range, makes `rebuild_apply_cont` give `Q` on return. It does not say that `after_rebuild` is called, nor that the function returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `rebuild_apply_cont_dropping` (the section "Apply_cont: arguments dropped and shortcuts") | `rebuild_apply_cont_dropping_statement` | THE WAY UP `rebuild_apply_cont` WHERE THE CONTINUATION'S REWRITE DROPS ARGUMENTS, under ALL the premises that it shows (no trap action, no specialised use, no shortcut, no handler inlined in place, a rewrite that reads as a mask): an `after_rebuild` that gives `Q` on return for every rebuilt term accepted by `rebuilt_under` under `answers_dropping k (Some mask) after` makes `rebuild_apply_cont` give `Q` on return. It does not say that `after_rebuild` is called, nor that the function returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `rebuild_apply_cont_forwarded` (the same section) | `rebuild_apply_cont_forwarded_statement` | THE WAY UP `rebuild_apply_cont` WHERE A SHORTCUT IS RECORDED FOR THE CONTINUATION (a reading of the recorded data), WHICH HAS NO REWRITE: SO NOT THE CONTINUATION OF A `Let_cont` WHOSE HANDLER IS REBUILT, for which a rewrite is recorded before the shortcut; on that path, the only one that records a shortcut, these premises are not met together, and the tester's witness is on states that it built, under ALL the premises that it shows (no trap action, no specialised use, no rewrite, distinct parameters, the continuation of the target stays): an `after_rebuild` that gives `Q` on return for every rebuilt term accepted by `rebuilt_under` under `answers_forwarded k params target after` makes `rebuild_apply_cont` give `Q` on return. It does not say what the rebuilt term is, that `after_rebuild` is called, nor that the function returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `valid_with_tags_meet_valued` (the same section) | `valid_with_tags_meet_valued_statement` | THE FIRST PREMISE ON `good` of the way down holds of `with_tags` of a valid static environment |
| `valid_with_tags_kept_by_meets` (the same section) | `valid_with_tags_kept_by_meets_statement` | THE SECOND PREMISE ON `good` of the way down holds of the same property |
| `always_tags_kept_by_meets` (the same section) | `always_tags_kept_by_meets_statement` | THE SECOND PREMISE ON `good` holds of `with_tags good_always` (the first does not: the claims of a meet ask a valid static environment) |
| `rebuild_apply_cont_inlined` (the section "Apply_cont: a handler inlined at its one use") | `rebuild_apply_cont_inlined_statement` | THE WAY UP `rebuild_apply_cont` WHERE THE CONTINUATION IS `Linearly_used_and_inlinable` AND HAS NO REWRITE (SO NOT THE CONTINUATION OF A `Let_cont` WHOSE HANDLER IS REBUILT, for which a rewrite is recorded before the entry; on that path, the only one that records the entry, these premises are not met together). PATH LIMITATION: reaches no term that Simplify makes, under ALL the premises that it shows (no trap action, no specialised use, no shortcut, no rewrite, an accumulator that rebuilds terms, distinct parameters, no parameter with a `Let` free in an argument with one, the rebuilt handler a rebuilding of the model's handler from a start that the application gives): an `after_rebuild` that gives `Q` on return for every rebuilt term that is `let_params` over the parameters that `own_mask` keeps around the rebuilt handler and is accepted by `rebuilt_under` under `answers_through k params metadata handler after` makes `rebuild_apply_cont` give `Q` on return. It does not say that `after_rebuild` is called, nor that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `simple_equal` of `inline_terms` for every pair of simples. At 64 bits, two poisons of kind Value made with different strings in one ordinary returning public-call history have distinct identifiers. If the fixed reading covers both at the comparison state as `Const (Poison Value)`, the field fails. The history starts at a valid initialized constant table with fewer than 2^30 entries (an empty table suffices). A reading outside this coverage is not classified by this entry. The conditional theorem remains proved; this is not a demonstrated failing compilation. See the entry "THE EQUALITY OF SIMPLES THAT READ AS POISON" (the section "Claims that do not hold of the compiler"). COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. This earlier witness is not the one by which the statement is now counted. |
| `inline_instance` (the same section) | `inline_instance_statement` | A WITNESS: the premises of `rebuild_apply_cont_inlined` said of the model's terms, environments and answers hold together of one instance with one parameter and a constant argument (any `good`, any `tenv`); not a run of Simplify |
| `rebuild_apply_cont_trap` (the section "Apply_cont: a trap action") | `rebuild_apply_cont_trap_statement` | THE MODEL'S MACHINE DOES NOT EXECUTE TRAP ACTIONS AND HAS NO STACK OF EXCEPTION HANDLERS, SO THIS THEOREM SHOWS NOTHING OF WHETHER THE TRAP ACTION THAT SIMPLIFY KEEPS OR CLEARS IS THE RIGHT ONE FOR THAT STACK. THE WAY UP `rebuild_apply_cont` OF AN APPLICATION THAT MAY HAVE A TRAP ACTION, kept or cleared by `clear_demoted_trap_action`, under ALL the premises that it shows (not a raise in the compiler's sense, no specialised use, no shortcut, no rewrite, no handler inlined in place): an `after_rebuild` that gives `Q` on return for every rebuilt term accepted by `rebuilt_under` under `after` makes `rebuild_apply_cont` give `Q` on return. It does not say that `after_rebuild` is called, nor that the function returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `rebuild_ac_dropped_forwarded` (the section "Apply_cont: a rewrite, then a shortcut or an inlined handler") | `rebuild_ac_dropped_forwarded_statement` | THE WAY UP `rebuild_apply_cont` WHERE THE CONTINUATION HAS A REWRITE THAT READS AS A MASK AND A SHORTCUT IS RECORDED FOR IT, the case of the continuation of a `Let_cont` whose handler was rebuilt to one application, under ALL the premises that it shows (no trap action, no specialised use, distinct parameters, the continuation of the target stays): an `after_rebuild` that gives `Q` on return for every rebuilt term accepted by `rebuilt_under` under `answers_dropping k (Some mask) (answers_forwarded k params target after)` makes `rebuild_apply_cont` give `Q` on return. REACH: reach not shown. It does not say what the rebuilt term is, that `after_rebuild` is called, nor that the function returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `rebuild_ac_dropped_inlined` (the same section) | `rebuild_ac_dropped_inlined_statement` | THE WAY UP `rebuild_apply_cont` WHERE THE CONTINUATION HAS A REWRITE THAT READS AS A MASK AND IS `Linearly_used_and_inlinable` WITH THE PARAMETERS KEPT, the case of the continuation of a `Let_cont` whose handler is inlined at its one use, under ALL the premises that it shows (those of `rebuild_apply_cont_inlined` with the rewrite in the place of "no rewrite", the arguments read through the mask): an `after_rebuild` that gives `Q` on return for every rebuilt term that is `let_params` over the parameters that `own_mask` keeps of the kept arguments around the rebuilt handler and is accepted by `rebuilt_under` under `answers_dropping k (Some mask) (answers_through k params metadata handler after)` makes `rebuild_apply_cont` give `Q` on return. ON RUNS: reach not shown. It does not say that `after_rebuild` is called, nor that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `simple_equal` of `inline_terms` for every pair of simples. At 64 bits, two poisons of kind Value made with different strings in one ordinary returning public-call history have distinct identifiers. If the fixed reading covers both at the comparison state as `Const (Poison Value)`, the field fails. The history starts at a valid initialized constant table with fewer than 2^30 entries (an empty table suffices). A reading outside this coverage is not classified by this entry. The conditional theorem remains proved; this is not a demonstrated failing compilation. See the entry "THE EQUALITY OF SIMPLES THAT READ AS POISON" (the section "Claims that do not hold of the compiler"). COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. This earlier witness is not the one by which the statement is now counted. |
| `relates_answers`, `relates_dropping`, `relates_forwarded`, `relates_through`, `rebuilt_weaker`, `relates_kept_at`, `relates_kept_at_dropping` (the section "The relation of the way up") | `relates_answers_statement` and the others of `SimplifyExprUpRelationSpec.v` | BRIDGES: where the upwards accumulator is related to `after` by `uacc_relates`, the answers under which each theorem of the way up of an `Apply_cont` with no rewrite or with a rewrite and no shortcut concludes are weaker than `after`, so its `rebuilt_under` gives `rebuilt_under` under `after` (the model's `rebuilt_answers_weaker`; for the units with no rewrite, with the landed laws of the maps of continuations); and where a continuation stays, `after` says at its exits what the model's `answers_kept_at` says |
| `relates_dropped_forwarded` (the same section) | `relates_dropped_forwarded_statement` | A BRIDGE: under `uacc_relates` (whose clauses of a rewrite give that the dropped parameters are not free in the target's arguments), a rewrite that reads as a mask, a shortcut with the kept parameters and the NAMED PREMISE that the lengths match, the judgement of `rebuild_ac_dropped_forwarded` gives `rebuilt_under` under `after` |
| `relates_dropped_inlined` (the same section) | `relates_dropped_inlined_statement` | A BRIDGE: the same for `rebuild_ac_dropped_inlined`, with `mask_fits` read from the relation and the NAMED PREMISES distinct parameters, `metadata_kept` and the lengths |
| `simplify_switch_down` (the section "The way down of a Switch") | `simplify_switch_down_statement` | THE WAY DOWN OF A [Switch], `simplify_switch`: under all the premises (the readings, the groups of the way down of an [Apply_cont], the shared group `environments`, the new group `switches`, the readings of the accumulator, the [Switch], the uses and the arities, and the premises shown), a `down_to_up` that gives Q on return for every accumulator whose uses show the exits of the model's [Switch] (of starts with `good`, closed static code, in range, and values of the kinds and subkinds of the parameters) and for data that describe it makes `simplify_switch` give Q on return. The data: a [Switch] on the canonical element with arms of the source, each with an environment that follows the [Switch] into it, the arms left out not taken (an arm kept may still be unreachable); or the [Apply_cont] of one arm, the others not taken (at most one arm may be taken). It is not a theorem that `down_to_up` is called, how often or in which order. The premises allow a [Switch] on the tag of a block that has no identity; no instance of a whole run of the compiler is given. It does not cover a start in which a name under a `Get_tag` relation holds an immediate, a block that has an identity, an environment in which no meet may be made or a type has an extension, a scrutinee that is not a naked immediate. A premise about the run (`arms_run_ok`) is asked of a family of accumulators, more than one run shows. It does not say that `simplify_switch` returns, nor the way up. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `type_simple_in_term` of `simples` (coverage and conditions: the simple that reads as the tagged 0 and the empty environment, with the outer kind of a type preserved); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `simplify_switch_down_within` (the section "The way down of a Switch") | `simplify_switch_down_within_statement` | THE WAY DOWN OF A [Switch], THE EXITS WITH EVERY LIST OF OUTER PLACES KEPT, AND WHAT IS KEPT OF THE ACCUMULATOR: the premises of `simplify_switch_down`, and premises on a relation `kept` between accumulators: reflexive, transitive, kept by every `DA.record_continuation_use` and `DA.map_flow_acc`, by `DA.with_denv` at the environment that the meet of an arm answers (`arm_env_kept`), and, only where `decide_continuation_specialization` answers `Specialized`, by the three calls of that branch (`specialized_kept`); `fun _ _ => True` has them all. `down_to_up` is told more of the new uses of each continuation: they show the exits of the [Switch] at `within_all good outers` for every list `outers` that `tenv` knows (the model's `exits_shown_all`; with no place it is the `exits_shown` of `simplify_switch_down`), the environment of each keeps `tenv` (`uses_know` of the forms file `SimplifyExprFormsSpec.v`: the model's `typing_env_kept`, and every simple that may occur in terms under `tenv` may occur in terms under it), and `kept dacc dacc'` holds. That is what the step of a [Let_cont] asks of its body. Under all its stated premises, Q holds if `simplify_switch` returns; it is not a theorem that `down_to_up` is called. With the relation of the step of a [Let_cont] it does not cover the branch that specializes (that branch sets the answer about lifting to `Lifting_out_of`). REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `type_simple_in_term` of `simples` (coverage and conditions: the simple that reads as the tagged 0 and the empty environment, with the outer kind of a type preserved); `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fail separately or cannot hold together, as specified in their respective entries (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. ON RUNS: reach not shown. On runs of Simplify on the tree's test units (a count outside this tree: the tester's table of reach, version 7, at the default flags, 975 units simplified), the premises of `simplify_switch_down` that a run decides hold together on 1036 of the 1116 calls of `simplify_switch`; `arms_run_ok` is decided by no run there, nor are `good_meet_valued` and `good_kept_by_meets` of the model's `good`, nor the premises on `kept`; on the 36 calls whose environment does not read, the reading of the accumulator fails and `typing_env_fits`, `no_extensions`, the scrutinee and the arguments of the arms are not decided; and `arity_recorded_as` and `uses_read` are decided only in part. Everything that `simplify_switch_down` does not cover or say, this does not cover or say. |
| `rebuild_switch_up` (the section "The way up of a Switch") | `rebuild_switch_up_statement` | THE WAY UP OF A [Switch], `rebuild_switch`, STATED AGAIN: the premise `arms_not_merged` goes, `arms_not_single` and `merge_fails` come, and `arms_not_merged_covered` shows that the old premise gives the two new ones, so every run the first statement covered the second covers UNDER THE WIDER CONTRACTS (the group `lists` and five more fields of `switches_up`). It is not a theorem that `after_rebuild` is called. Under all the premises (the readings, the groups of the way up of an [Apply_cont], the group `switches`, the new group `switches_up`, the data of the way down read as describing the model's [Switch], the accumulator read as `after` and its free names as `names`, and the premises shown), an `after_rebuild` that gives Q on return for every rebuilt term that reads as a right rebuilding of the [Switch] under `tenv` and `after` (`rebuilt_under`, of starts with `good`, closed static code and in range) and for every accumulator with the upwards environment and the creation accumulator of the one given and the free names `names` and those of the term makes `rebuild_switch` give Q on return. REACH: reach not shown. It does not cover an arm whose continuation has a rewrite, and Simplify records a rewrite for every continuation whose [Let_cont] handler it rebuilds: an arm can be covered only where it goes to the return or exception continuation of a function or of the unit, and then subject to all the other premises. Nor does it cover an arm with a trap action, an arm whose use is specialised or whose continuation has a shortcut, a rewrite or a handler to inline, a goto to a handler that is one [Apply_cont], a merge that succeeds (`merge_fails`, a premise about the data of this run, of the answers of the calls on any run), arms rebuilt to one [Apply_cont] (`arms_not_single`), an accumulator that does not rebuild terms (a premise about this run's accumulator, read through the text of `UA.are_rebuilding_terms`). It does not say that `rebuild_switch` returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `arms_not_merged_covered` (the same section) | `arms_not_merged_covered_statement` | THE OLD PREMISE GIVES THE TWO NEW ONES: for the data of a [Switch] and an accumulator, `arms_not_merged` (the premise of the statement as first committed: no arm stays, or two that stay go to two continuations) gives `arms_not_single` and `merge_fails`. So every run that the first statement of `rebuild_switch_up` covered, the second covers, under the wider contracts. A theorem about premises: it says nothing of a run. REACH: reach not shown. |
| `distinct_vars_merge_fails` (the section "The merge of the arms of a Switch") | `distinct_vars_merge_fails_statement` | A SUFFICIENT CONDITION FOR `merge_fails`, the premise of `rebuild_switch_up`: under the readings, the group `switches` and the new group `merges`, where two arms of the data stay and their arguments at one place read as two distinct variables of the model, `recognize_mergeable_argument` answers `None` at that place wherever it returns. It says nothing of constants or symbols, nor of one variable in two arms. |
| `rebuild_switch_merged` (the same section) | `rebuild_switch_merged_statement` | THE ARMS MERGED INTO ONE [Apply_cont]: under the premises of `rebuild_switch_up` but `arms_not_single` and `merge_fails`, and with `all_stay` (every arm stays), `one_continuation` (the data has an arm, and all go to one continuation) and `merge_invariant` (a premise about the data of this run, in the nested form of `merge_fails`: every argument of the merge is answered as an invariant simple that has, from every start of each arm's environment, the value of that arm's argument) and the new group `merges_up`, `rebuild_switch` gives Q on return (the proof rebuilds one [Apply_cont] of the continuation with the invariant simples; the statement says only Q). An arm whose continuation has a rewrite is left out, and Simplify records a rewrite for every continuation whose [Let_cont] handler it rebuilds: an arm can be covered only where it goes to the return or exception continuation of a function or of the unit, and then subject to all the other premises. REACH: reach not shown. It is not a theorem that `after_rebuild` is called. As first landed it took `merges_up X`, which no compiler satisfies; it now takes `merges_up R X U`. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `rebuild_switch_stay` (the same section) | `rebuild_switch_stay_statement` | EVERY ARM STAYS: under the premises of `rebuild_switch_up` with `all_stay` in the place of `arms_not_single`, and the group `merges_up`, `rebuild_switch` gives Q on return (the proof rebuilds [Invalid] where no arm is rebuilt, a [Switch], or one [Apply_cont] where `EB.create_switch` finds one arm or [Apply_cont]s that compare equal in all the arms; the statement says only Q). An arm whose continuation has a rewrite is left out, and Simplify records a rewrite for every continuation whose [Let_cont] handler it rebuilds: an arm can be covered only where it goes to the return or exception continuation of a function or of the unit, and then subject to all the other premises. REACH: reach not shown. It is not a theorem that `after_rebuild` is called. As first landed it took `merges_up X`, which no compiler satisfies; it now takes `merges_up R X U`. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `rebuild_switch_kept` (the section "The way up of a Switch with a mask rewrite") | `rebuild_switch_kept_statement` | THE WAY UP OF A [Switch] WHOSE ARMS' CONTINUATIONS MAY HAVE A REWRITE THAT READS AS A MASK: each arm's continuation stays or is unreachable, with no rewrite or with one that reads as a mask of the length of the arm's arguments (`arm_up_kept_ok`), and the merge of the arguments that the rewrites keep fails (`merge_fails_kept`). It is not a theorem that `after_rebuild` is called. Under all the premises (the readings, the groups of the way up of an [Apply_cont], of a [Switch] and of the rewrites, the new group `kepts`, the data of the way down read as describing the model's [Switch], the accumulator read through the relation `uacc_relates` as `after` and its free names as `names`), an `after_rebuild` that gives Q on return for every rebuilt term that reads as a right rebuilding of the [Switch] under `tenv` and `after` and for every accumulator with the upwards environment and the creation accumulator of the one given and the free names `names` and those of the term makes `rebuild_switch` give Q on return. As first landed it took `merges_up X`, which no compiler satisfies; it now takes `merges_up R X U`. REACH: reach not shown. On runs of Simplify on the tree's test units (a count outside this tree: the tester's table of reach, version 10, row rebuild_switch_kept, at the default flags, 975 units simplified), the premises that a run decides hold together on 324 of the 925 calls of `rebuild_switch` (5 of them with a mask that drops an argument); `uacc_relates` and the model's premises in `switch_data_described` (`arm_starts`, `arm_not_taken`) are decided by no run there, and `merge_fails_kept`, the readings of the environments of all but three arms and `uacc_names` only in part. Not covered: a rewrite with extra parameters or extra arguments, a shortcut, a specialised use, a handler to inline, a goto to a handler that is one [Apply_cont], a trap action, a merge that succeeds, an accumulator that does not rebuild terms. It does not say that `rebuild_switch` returns. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which the compiler returns, at a store that is well typed and whose table entry for a handle of an auxiliary simple holds a bare constant. The fixed reading reads that handle as a variable, and gives the readings of structure, of names and of substitution that the witness needs. No history of the compiler's public calls is shown to make that particular store; a reading that refuses flagged simples excludes it. This does not say that no history of public calls can give a witness against the claim. The formal statement has no explicit guard requiring an admitted public-call history. |
| `let_down_step` (the section "The way down of a `Let`") | `let_down_step_statement` | THE WAY DOWN OF A `Let`, `simplify_expr` at a term that is a `Let`, in the form of the statements on expressions (`down_step`), OF EVERY DEFINING EXPRESSION: under the readings, the group `texts`, two new groups of claims, the premises on the reading of a `Let` and of the uses, three premises on the relation `kept` (reflexive, transitive, kept by the calls of a `Let` on the accumulator) and where what the `Let` asks of its run holds (`let_asks`: what `simplify_named` returns keeps a term that does as the defining expression does, or is Invalid and the defining expression has, from no start, a value of the kind; after a result, the uses and `kept` are kept, and the accumulator that goes to the body reads as ONE environment that keeps the environment given, with what may occur in terms, and follows the `Let` with every list of outer places kept), if `simplify_expr` at every fuel below goes down rightly at the covered terms, then at this fuel it goes down rightly at the covered terms that are a `Let`. It does not say that `simplify_expr` returns, nor that `down_to_up` is called. NOT COVERED: an answer Rewritten; a pattern that is not one variable. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: Under a faithful reading of the Let, of its variables as different, and of the free names of the body answered, `let_descr` and `let_opens` cannot hold together for the opening shown. A finite history of public calls makes the counter and the stamp of that opening, and it needs 2^63 - 1 temporary creations with resets between them; such a history is not counted as one that a run can perform. The formal statement has no explicit guard requiring an admitted public-call history. |
| `let_binary_down_step` (the same section) | `let_binary_down_step_statement` | THE SAME AT THE `Let`s OF A BINARY PRIMITIVE of the model on two simples, at the kind of its results, WITH NO PREMISE ON WHAT `simplify_named` RETURNS: under the groups of `named_binary_binds_fully`, the three groups of this unit and three more premises on `kept`, where what `Let.defining_expr` returns is a primitive that reads on two simples that read and has the two nests `primitive_premises`, and where the body has what it asks under every environment that the accumulator that goes to it reads as and that keeps the environment given, with what may occur in terms, and follows the `Let`. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes `make_constant_of_number` and `make_zero` of `makers`; `make_naked_constant` of `result_makers`; `make_bool_constant` of `physical_equality`; `num_minus_one` of `numbers`, which cannot all hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `opening_of_a_let` (the section "A witness for premises of the way down of a `Let`") | `opening_of_a_let_statement` | A WITNESS, NOT A RESULT ABOUT SIMPLIFY: a `Let` that stores the variable 1, whose body applies a continuation to it, and the `Let` of the variable 2 with the body on the variable 2, are variants, for every kind, defining expression and continuation |
| `uses_read_reads_the_record` (the same section) | `uses_read_reads_the_record_statement` | A WITNESS: the reading `uses_read` of `SimplifyExprReadingsSpec.v` reads the record of the uses of the accumulator and nothing else of it |
| `after_a_let` (the same section) | `after_a_let_statement` | A WITNESS, of the model alone: under the environment that knows nothing, with the property that every valuation has, the environment with one variable defined at the kind of values follows the `Let` of that variable with every list of outer places kept, keeps the environment that knows nothing (`typing_env_kept`), and what may occur in terms under that one may occur in terms under it |
| `kept_can_hold` (the same section) | `kept_can_hold_statement` | A WITNESS: the relation that holds of every two accumulators has the six premises that the two statements of the way down ask of `kept` |
| `add_equations_on_params` (the section "The equations on the parameters at a use") | `add_equations_on_params_statement` | THE LOOP `add_equations_on_params` of `Join_points.v`, which gives each parameter of a continuation, in the environment of a use, the type of its argument met with the unknown type of its subkind: under the readings, the two groups of contracts `environments` and `parameters` and ALL THE PREMISES OF THE STATEMENT, if it returns, the environment returned reads as an environment of the model that keeps the one given, lets the same simples occur in terms, and has `equations_added`: a valuation of which four things are supposed (a valid static environment; strict satisfaction of the environment given; no name under a `Get_tag` relation holds an immediate; each parameter holds the value of its argument, of its kind and of its subkind) gives one that agrees with it on what was known and satisfies the environment returned strictly. It does not say that the loop returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `define_parameters` (the section "The parameters of a continuation, defined") | `define_parameters_statement` | `DE.define_parameters` of Simplify, for either value of its flag `extra`: under the readings, the five groups of contracts `definitions`, `parameters`, `parameter_variables`, `denv_texts` and `folds`, and ALL THE PREMISES OF THE STATEMENT, if it returns, the typing environment of the environment returned reads as an environment of the model that has `params_defined`: it keeps the one given; the names that it knows are those of the one given and the parameters; the simples that may occur in terms are those that could and the parameters; and a valuation that satisfies the one given strictly, with the parameters bound to values of their kinds, satisfies it strictly. It does not say that the function returns |
| `join_guarantees_on_all_runs`, `join_guarantees_on_where_read`, `join_guarantees_on_fewer_runs`, `join_guarantees_on_in_machine`, `model_join_with_guarantees_on` (the section "The model's join for runs, and the exits of a body at a join") | the statement of each name, in `FlambdaModelJoinOnRunsSpec.v` | ABOUT THE MODEL ALONE: THE CONTRACT OF A JOIN OF TYPING ENVIRONMENTS, WITH THE RUNS AS A PARAMETER (`join_guarantees_on`: the model's contract, with its part about a use said only of the valuations that have a property `run`). With every run it is the model's strict contract; with the runs that have the values that the join reads it is the contract that the model states for the compiler's join; it holds of fewer runs; UNDER ALL THE PREMISES of `join_guarantees_on_in_machine` (among them `terms_in_scope_at_uses`: a variable that may occur in terms in the source may occur in terms at each use; and the machine binds the variables of the use in terms and agrees with the valuation on them), a machine that satisfies a use and the source through a valuation that has the property satisfies the target. And THE TRANSCRIBED JOIN (the model's text of the compiler's N-WAY join; the compiler's default is the BINARY join, of which the model has no text) WITH A MEET THAT IS GIVEN has it for the runs `run_with_values`, UNDER THE PREMISES of `model_join_with_guarantees_on` (among them: each use knows the variables of the source and no other, and the answer passes the test `kept_defined_at_uses_b`). It is not of the model's join with the model's meet, nor of the compiler's join |
| `let_cont_handler_joined_on`, `let_cont_handler_joined_under` (the same section) | the statement of each name, in `FlambdaModelJoinOnRunsSpec.v` | ABOUT THE MODEL ALONE, UNDER ALL THE PREMISES of each statement: the handler of a non-recursive `Let_cont` whose body is one application or one `Switch` may be rewritten under the target of a join that has the contract for some runs, of the environments that the model makes for the applications (`handler_env`, `use_env`), if the runs of the handler have the property (`runs_had`) and the handler is refined under the target; in `let_cont_handler_joined_on` all of it is from the states that have a predicate which a step keeps (`kept_by_step`), the refinement of the handler too. It is the model's `let_cont_handler_joined`, stated again for the contract on runs |
| `join_guarantees_on_at_source`, `joined_exits_admit`, `target_good_always`, `within_target_good`, `handler_env_source_shown`, `use_env_uses_shown`, `joined_exits_admit_of_use_env` (the same section) | the statement of each name, in `FlambdaModelJoinExitsSpec.v` | ABOUT THE MODEL ALONE: THE EXITS OF ANY BODY BY A CONTINUATION GIVE ITS HANDLER THE TARGET OF A JOIN that has the contract for some runs (`joined_exits_admit`, with the conclusion `exits_admit` of the rules for exits: it is of the exits that `exits_admit` covers, from a start under the environment of the `Let_cont` with the static code closed (`static_code_closed`) and the start in range, by that continuation, with values of the kinds and subkinds of the handler, to which the parameters are bound), UNDER SEVEN PREMISES: the exits are shown of the applications recorded; the source of the join is shown and mentions only variables that each application's environment knows, or parameters; each use is shown of its application, through a valuation that agrees with the valuation of the application on what the application knew and on the parameters (`use_shown`); the join has the contract; the valuations of the uses have the property of the runs (`good_runs`); and what the contract gives of the valuation of the target gives the property of the handler (`target_good`, A PREMISE: the contract gives no more than satisfaction, agreement and the definitions of the analysis). The environments that the model makes are shown so |
| `source_shown_target_shown`, `unjoined_exits_admit`, `application_admits_starts` (the same section) | the statement of each name, in `FlambdaModelJoinExitsSpec.v` | ABOUT THE MODEL ALONE: NO JOIN. Several applications and an environment for the handler that holds where the environment of the `Let_cont` holds, with the parameters bound to values in range (`target_shown`): every exit of the body by the continuation that `exits_admit` covers starts the handler under it (`unjoined_exits_admit`, under all its premises). And one application whose handler is put in its place: what the model states of one application gives `application_starts` of the rules for exits |
| `known_in_range_run`, `good_runs_in_range` (the same section) | the statement of each name, in `FlambdaModelJoinExitsSpec.v` | ABOUT THE MODEL ALONE: a valuation that is in range where a use knows (`known_in_range`), under a valid static environment, has `run_with_values`, the property of the runs for which the transcribed join is proved; so the premise `good_runs` is had for those runs where the property of the valuation of a use gives the two |
| `add_equations_on_params_names` (the section "The environment of a use") | `add_equations_on_params_names_statement` | A SECOND STATEMENT OF THE LOOP `add_equations_on_params` of `Join_points.v`: under the premises of the first (`add_equations_on_params`) and ONE MORE THING ASKED OF THE CALLS OF THE LOOP (`loop_adds_no_name`: the environment that each meet and each equation answers knows no name that the one given did not), if it returns, the environment returned reads as one that has `equations_added` and KNOWS NO NAME THAT THE ONE GIVEN DID NOT. It does not say that the loop returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `compute_use_env_with_ids` (the same section) | `compute_use_env_with_ids_statement` | `compute_use_env_with_ids` of `Join_points.v`, which makes the environment of a use of a continuation: under the readings, eight groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, the typing environment of the environment returned reads as an environment of the model that has `use_made`: it keeps the environment of the use; the names that it knows are those of that environment and the parameters, and no other; and it is shown of the use (`use_shown` of `FlambdaModelJoinExitsSpec.v`), with the property `use_good` of the valuation. It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `add_parameters_unknown_types` (the section "The parameters at the unknown types of their subkinds") | `add_parameters_unknown_types_statement` | `DE.add_parameters_with_unknown_types` of Simplify, called with neither of its optional arguments, for either value of its flag `extra`: under the readings, six groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, the typing environment of the environment returned reads as an environment of the model that has `params_typed`: it keeps the one given; the names that it knows are those of the one given and the parameters, AND NO OTHER; the simples that may occur in terms are those that could and the parameters; and a valuation that satisfies the one given strictly, under a valid static environment and with the tags, with the parameters bound to values of their kinds and subkinds, gives a valuation that agrees with it, parameters bound, on what the environment returned knows, and satisfies that environment strictly, with the tags. It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `compute_handler_env_no_join` (the section "The environment of a handler, where no join is made") | `compute_handler_env_no_join_statement` | `compute_handler_env` of `Join_points.v`, WHERE THE CONTINUATION HAS TWO USES OR MORE AND THE FLAG OF THE JOIN AT JOIN POINTS IS OFF IN EVERY STATE (a premise that holds of no compiler in which some state has the flag set): under the readings, nine groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, the result says that it is not the case of one inlinable use, has the extra parameters and arguments given, and the typing environment of its environment for the handler reads as an environment of the model that has `handler_made`: it keeps the environment of the fork; the names that it knows are those of that environment and the parameters, and no other; and it is SHOWN AS A TARGET (`target_shown` of `FlambdaModelJoinExitsSpec.v`): where a valuation that has `use_good` at the environment of the fork (the static environment valid; the tags; the WHOLE static environment in range, and what the environment knows) satisfies that environment through the variables of the machine, those variables, with the parameters bound to values in range, of the kinds and subkinds, satisfy it through a valuation that has `use_good` at it. NOT COVERED: extra parameters from an earlier pass; constants lifted after the fork WHERE ADDING THEM LOSES A PREVIOUS READING (on some return of the call which adds them, the typing environment returned does not read as each environment of the model that the one before the call read as; one way: an addition that keeps every earlier reading is not excluded by this, subject to all the other premises); EVERY COMPILER IN WHICH SOME STATE HAS THE FLAG SET, whatever the flags of a run are. It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes the premise `join_flag_off`, which does not hold of the compiler, with no condition on the reading (the section "Claims that do not hold of the compiler"). |
| `compute_handler_env_one_use` (the section "The environment of a handler, for one inlinable use") | `compute_handler_env_one_use_statement` | `compute_handler_env` of `Join_points.v`, WHERE THE CONTINUATION IS NOT RECURSIVE AND HAS ONE USE, WHICH IS INLINABLE: under the readings, twelve groups of contracts and ALL THE PREMISES OF THE STATEMENT, if it returns, the result says that it is the case of one inlinable use, has the extra parameters and arguments given, and the typing environment of its environment for the handler reads as an environment of the model that has `one_use_made`: it keeps the environment of the use; the names that it knows are those of that environment and the parameters, and no other; and THE APPLICATION STARTS THE HANDLER UNDER IT (`application_starts` of `FlambdaModelExitsSpec.v`), where a run starts at the use with a valuation that is `good`, and the arguments have values in range, of the kinds and subkinds, the variables of the use with the parameters bound to those values start a run under it, with a valuation that has `use_good` (the static environment valid; the tags; the WHOLE static environment in range, and what the environment knows). NOT COVERED: extra parameters from an earlier pass; constants lifted after the fork WHERE ADDING THEM LOSES A PREVIOUS READING (on some return of the call which adds them, the typing environment returned does not read as each environment of the model that the one before the call read as; one way: an addition that keeps every earlier reading is not excluded by this, subject to all the other premises). It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `handler_env_made_of_one_use` (the section "The environment of a handler, for one inlinable use") | `handler_env_made_of_one_use_statement` | `compute_handler_env` of `Join_points.v`, WHERE THE CONTINUATION IS NOT RECURSIVE AND HAS ONE USE, WHICH IS INLINABLE: THE CASE, THE GROUPS AND EVERY PREMISE OF `compute_handler_env_one_use_statement`, AND A CONCLUSION THAT SAYS MORE: if it returns, the result says that it is the case of one inlinable use, has the extra parameters and arguments given, and the typing environment of its environment for the handler reads as an environment of the model that has `use_made` (`SimplifyJoinUseEnvSpec.v`): it keeps the environment of the use; the names that it knows are those of that environment and the parameters, and no other; and IT IS SHOWN OF THE USE (`use_shown` of `FlambdaModelJoinExitsSpec.v`): where a run starts at the use with a valuation that is `good`, and the arguments have values in range, of the kinds and subkinds, there is a valuation that AGREES WITH THE VALUATION OF THE USE, with the parameters bound to those values, on what the environment of the use knows and on the parameters, satisfies the environment strictly and has `use_good`. NOT COVERED, as in the row of `compute_handler_env_one_use`: extra parameters from an earlier pass; constants lifted after the fork WHERE ADDING THEM LOSES A PREVIOUS READING (one way: an addition that keeps every earlier reading is not excluded by this, subject to all the other premises). It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `join_points_join` (the section "The join at a join point") | `join_points_join_statement` | `join` of `Join_points.v`, which `compute_handler_env` calls where a join of typing environments makes the environment of a handler. UNDER FOUR PREMISES FOR THE CHOSEN READINGS AND ARGUMENTS (`no_extra_params`, `extra_args_ok`, `cse_join_nothing`, `join_answers`; their return requirements range over every fuel and every state, subject to the guards and choices in their definitions; if one premise fails, the theorem cannot be applied at that instance, which does not rule out other instances): under the readings, eight groups of contracts and ALL THE PREMISES OF THE STATEMENT, FOR EVERY PROPERTY `shown` of environments of the model (also one that no environment has), if the join of typing environments, wherever it returns on the typing environment of the fork and those of the uses, answers an environment that reads as one of the model with `shown`, then, if `join` returns, it returns no analysis, the extra parameters and arguments that it was given, and an environment whose typing environment reads as one of the model with `shown`. IT SAYS NOTHING OF WHAT A JOIN OF TYPING ENVIRONMENTS ANSWERS: it says that the typing environment of what `join` gives the handler reads as an environment with `shown`; it does not say that it is the answer itself, and it says nothing of the other fields. It does not say that the function returns |
| `compute_handler_env_at_fork` (the section "The environment of a handler, made from the environment of the fork") | `compute_handler_env_at_fork_statement` | `compute_handler_env` of `Join_points.v`, IN EVERY CASE BUT THE ONE INLINABLE USE OF A CONTINUATION THAT IS NOT RECURSIVE, BY CASES ON WHAT THE FLAG OF THE JOIN AT JOIN POINTS READS AS: the statement has no premise that the flag has one value. Under the readings, sixteen groups of contracts and ALL THE PREMISES OF THE STATEMENT, FOR EVERY RELATION `joined` between a source, the environments of the uses and an answer (also one that nothing has): if it returns, the result says that it is not the case of one inlinable use, has the extra parameters and arguments given, and the typing environment of the environment for the handler reads as a target of the model of which ONE OF TWO THINGS HOLDS: there are two uses or more and the target has `handler_made` (no join: the parameters at the unknown types of their subkinds); OR there are a source, which is the environment of the fork with the parameters defined (`params_defined`), and an environment for each use, made of its application (`use_made`), and `joined` holds of them and the target. WHICH OF THE TWO IS NOT SAID. IT SAYS NOTHING OF WHAT A JOIN ANSWERS. NOT COVERED, where a join is made or may be: a use whose arguments have types that are not aliases, AS THE USE THAT A CALL RECORDS FOR ITS EXCEPTION CONTINUATION HAS, AND FOR ITS RETURN CONTINUATION WHERE THE RESULT TYPES OF THE CALLEE ARE NOT KNOWN; what the theorem of `join` does not cover. In every case: a parameter whose kind with a subkind does not read as one of the model; lifted constants whose addition loses a reading of the environment; extra parameters. It does not say that the function returns. REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of `environments` (coverage and conditions: the input environment, which fits, with its one variable in its own cache, the name and the type of the equation, and a faithful reading of the modes of the environment answered), which fails as specified in its entry (the section "Claims that do not hold of the compiler"). A reading outside an entry's coverage and conditions is not classified by that entry; another entry may still apply. |
| `target_good_run_parts`, `target_good_run_witnessed` (the section "The model's join for runs, and the exits of a body at a join") | the statement of each name, in `FlambdaModelJoinExitsWitnessSpec.v` | ABOUT THE MODEL ALONE: A WITNESS OF THE HYPOTHESES OF A PREMISE, AND NO RULE. The premise `target_good` of `joined_exits_admit` is, word for word, "of every use and valuations of which twelve things hold (`target_good_run`), the valuation of the target has the property" (`target_good_run_parts`). OF THE FIRST USE OF ONE JOIN THAT THE MODEL'S FUNCTIONS COMPUTE (the model's join is the text of the compiler's N-WAY join, not of the BINARY join that the compiler runs by default), AND OF VALUATIONS THAT ARE WRITTEN OUT, THE TWELVE HOLD TOGETHER (`target_good_run_witnessed`): three uses of a parameter, the valuation of the first use; the application is taken to be the use itself, with no argument and no parameter; the static environment is empty. NO TERM IS RUN, in the model or in the compiler. The static environment is valid and in range, the valuation of the target is in range where the target knows, and IT HAS NOT THE TAGS: so it is no witness of `target_good` itself, and a `target_good` that concluded the tags is false of these valuations. It does not witness the six other premises of `joined_exits_admit` with this one; `join_guarantees_on` is proved of no closed join that learns something |
| `joined_in_range_exits_admit` (the section "The model's join for runs, and the exits of a body at a join") | `joined_in_range_exits_admit_statement`, in `FlambdaModelJoinInRangeSpec.v` | ABOUT THE MODEL ALONE: ONE RULE FOR THE EXITS OF A BODY AT A JOIN, FOR VALUATIONS IN RANGE, put together from `joined_exits_admit`, `good_runs_in_range` and `target_valued_in_range`. UNDER ALL THE PREMISES, OF THE EXITS THAT `exits_admit` SPEAKS OF AND NO OTHER (a run of the body from a start that has the property, in range, that leaves by the continuation with values of the kinds and subkinds of the handler, the parameters bound): a run starts under the target of the join with a valuation that has `valid_in_range_with extra`: the static environment is valid; the whole static environment is in range and every variable that the target knows has a value in range; and `extra` holds. THE PREMISES THAT ARE LEFT: the exits are shown of the applications; the source and the uses are shown of them, with a property of the valuation of a use that gives valid statics and the range; THE JOIN HAS THE CONTRACT on the runs with values (proved of no closed join that learns something); `answer_in_range` (each use knows what the source knows; every variable that the target knows is known to the source or has a definition: IT FAILS WHERE THE TARGET KNOWS A VARIABLE THAT THE SOURCE DOES NOT KNOW AND THAT HAS NO DEFINITION IN THE ANALYSIS: IT FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no file of this folder (the join brings into the target, under its own name, a variable that the uses know, every use on some instances and one use of two on others, and that the source does not know, and the analysis has no definition for it); under the flag of the n-way join, which is not the compiler's default, the compiler's join of the uses of a continuation defines in its result a variable of the environments joined at 502 of 2516 joins at the default flags and at 724 of 3133 at `-O3` (a count outside this tree of what that join defines, not of whether the analysis has a definition; the section says more); whether a meet of the last phase of a join can define such a variable too is not known here; a closed instance at which it fails is the row of `use_witness_not_in_range`: its target is CHOSEN, and the contract of a join is proved of it; no join is computed there; the analysis describes the uses; the definitions are kept and their constants in range); and `target_good` at `extra` (discharged by a theorem for the property that every valuation has; for the tags, shown by no file here). A CLOSED WITNESS THAT THE PREMISES HOLD TOGETHER, WITH A TARGET THAT LEARNS NOTHING, is the next row; none with a join that learns something is provided |
| `joined_in_range_witnessed` (the same section) | `joined_in_range_witnessed_statement`, in `FlambdaModelJoinInRangeWitnessSpec.v` | ABOUT THE MODEL ALONE, A CLOSED INSTANCE: THE EIGHT PREMISES OF `joined_in_range_exits_admit_statement` HOLD TOGETHER of the environment that knows nothing, the term that applies one continuation to no argument, a handler with no parameter, one application, and the inputs of a join whose source and one use are that environment, WITH A TARGET AND AN ANALYSIS THAT ARE CHOSEN (the target is the source; the analysis says nothing): the contract of a join is proved of them directly, and no function that computes a join is called; the property of the valuations is that the static environment is valid and in range. THAT TARGET LEARNS NOTHING, and the environment knows no variable: it is no witness with a join that defines a variable, with a parameter, or with a name known. No term of the compiler is run |
| `joined_in_range_run` (the same section) | `joined_in_range_run_statement`, in the same file | OF THE SAME WITNESS: a run of the term, from the empty static environment, no variable, the empty heap and no read, with a valuation that has the property, LEAVES BY THE CONTINUATION, and every premise of `exits_admit` about that run holds: so the conclusion of the rule says something of the instance |
| `in_range_witness_admits` (the same section) | `in_range_witness_admits_statement`, in the same file | OF THE SAME WITNESS: what the rule gives of it (`exits_admit` at the target, which is the source) |
| `joined_in_range_use_admit` (the section "The model's join for runs, and the exits of a body at a join") | `joined_in_range_use_admit_statement`, in `FlambdaModelJoinInRangeUseSpec.v` | ABOUT THE MODEL ALONE: THE RULE OF `joined_in_range_exits_admit` WITH A PREMISE ON THE ANSWER OF THE JOIN THAT ASKS LESS: `answer_in_range_at_uses` in the place of `answer_in_range`; the conclusion and the seven other premises are those of that row, word for word. THE NEW PREMISE: the analysis describes the uses; and, OF EACH USE THAT IS NOT BOTTOM: it knows every variable that the source knows; every variable that the target knows is known to the source, OR TO THAT USE, or has a definition in the analysis; the definitions are kept there and their constants are in range. So the rule speaks of a join that brings into its target, under its own name, a variable that every use that is not bottom knows. IT SAYS NOTHING WHERE A USE THAT IS NOT BOTTOM DOES NOT KNOW A VARIABLE BROUGHT IN THAT HAS NO DEFINITION (the model's own join does that on instances, computed and not proved, in no file of this folder). THE JOIN HAS THE CONTRACT stays a premise, proved of no closed join that learns something. NOTHING WAS COUNTED OF THIS STATEMENT: the premises on the join are shown of no join of the compiler; what was counted at the compiler's n-way join, of things that correspond to three of the things asked of each use, is in the paragraph of the rule. A CLOSED WITNESS OF THE EIGHT PREMISES, WITH A TARGET CHOSEN THAT KNOWS A VARIABLE OF THE USE, is the row of `in_range_use_witnessed` |
| `in_range_gives_at_uses` (the same section) | `in_range_gives_at_uses_statement`, in the same file | ABOUT THE MODEL ALONE: `answer_in_range` gives `answer_in_range_at_uses`. So the rule of the row above says no less than `joined_in_range_exits_admit` |
| `in_range_use_witnessed` (the same section) | `in_range_use_witnessed_statement`, in `FlambdaModelJoinInRangeUseWitnessSpec.v` | ABOUT THE MODEL ALONE, A CLOSED INSTANCE: THE EIGHT PREMISES OF `joined_in_range_use_admit_statement` HOLD TOGETHER of the term, the handler, the application and the property of the witness of `joined_in_range_witnessed`, and of the inputs of a join whose source is the environment that knows nothing and whose ONE USE IS THAT ENVIRONMENT WITH ONE VARIABLE DEFINED (at the kind of values, at the name mode of the variables that may occur in types only, with the unknown type), WITH A TARGET AND AN ANALYSIS THAT ARE CHOSEN: the target is the use, and the analysis says nothing. The contract of a join is proved of them directly. NO FUNCTION THAT COMPUTES A JOIN IS CALLED, AND THE MODEL'S OWN JOIN DOES NOT ANSWER THAT TARGET ON THOSE INPUTS (computed and not proved, in no file of this folder: it answers a target that does not know the variable). THE USE IS NOT THE ENVIRONMENT OF THE APPLICATION, and no term binds the variable. The target has no equation: IT LEARNS NOTHING. No term of the compiler is run |
| `use_witness_inputs_fit` (the same section) | `use_witness_inputs_fit_statement`, in the same file | OF THE SAME WITNESS: its inputs are inputs of which the model's contract of a join of environments speaks: they are well formed (`join_inputs_well_formed`, with the variable of the use as the one variable to avoid), and the use is kinded |
| `use_witness_not_in_range` (the same section) | `use_witness_not_in_range_statement`, in the same file | OF THE SAME WITNESS: `answer_in_range` IS FALSE of its target and its analysis (the target knows the variable, the source does not, and the analysis has no definition), which have the contract of a join. So the contract does not give `answer_in_range`, and `joined_in_range_exits_admit` says nothing of this instance |
| `in_range_use_witness_admits` (the same section) | `in_range_use_witness_admits_statement`, in the same file | OF THE SAME WITNESS: what the rule gives of it (`exits_admit` at the target, which is the use). The term and the start are those of `joined_in_range_run`, which names no join: a run of the term leaves by the continuation |
| `runs_as_simple` and sixteen more (the section "The model's statements about a primitive, said of its run") | `runs_as_simple_statement`, .. | ABOUT THE MODEL ALONE, by the owner of the model's statements: what the model's statements about the `Let` of a primitive say, said of the RUN of the primitive, in every state that satisfies the environment strictly. Three forms (`never_runs`: it has no value; `runs_as`: where it runs, another defining expression runs to the same value, heap and record; `runs_typed`: every value of it satisfies a type) and the type of an argument as Simplify has it where it simplifies a primitive (`argument_typed`: the type that the environment answers for the argument, or for a `Simple` of which the argument is the canonical element). In those forms: a primitive at the canonical elements of its arguments; the arithmetic of two tagged immediates (each under its own condition on every result that the two arguments may give: it runs as a constant, as an argument, or it has no value; it runs as the negation or the complement of an argument; every value has the type of a list that has every result; and, with no condition, every value is a tagged immediate); their comparison (each under its own condition: no pair of numbers that the arguments may be, it has no value; one result on every pair, it runs as that constant; every value has the type of a list that has the result of every pair); physical equality of which the model's prover proves a boolean (it runs as that boolean for `Phys_eq`, its negation for `Phys_neq`). No statement says that one of the conditions holds. The two statements about the `Let` follow from the first two forms. Proofs of this folder about Simplify apply them: `SimplifyBindingProofs.v`, `SimplifyIntArithTaggedBindsProofs.v`, `SimplifyIntCompTaggedBindsProofs.v`, `SimplifyPhysEqualBindsProofs.v`, `SimplifyPrimitiveBinaryBindsProofs.v` and `SimplifyUnaryBindsProofs.v` each apply one or more of the seventeen |
| `result_types_fit`, `this_const_fits` (the same section) | `result_types_fit_statement`, .. | ABOUT THE MODEL ALONE, by the same owner: the types that Simplify gives the result of a primitive of tagged immediates (the tagged immediates of a list, the naked immediates of a list, every tagged immediate) and the alias type of a constant fit every environment (`type_fits`, which the model's statements about the meet ask of a type that is given to a name) |
| `argument_typed_kinded` and two more (the same section) | `argument_typed_kinded_statement`, .. | ABOUT THE MODEL ALONE, by the same owner: in an environment that fits (`typing_env_fits`, what the model's statements about the meet ask of an environment), an argument so typed is of the kind of its type, its type fits the environment, and so does the alias type of the argument at that kind. The first theorem has for premises what is needed of that: the environment passes the model's test of well-formedness, and two `Simple`s that its aliases make equal are of one kind (`aliases_kinded`). The test of well-formedness alone does not give the three facts |
| `kind_mismatch_never_runs` (the same section) | `kind_mismatch_never_runs_statement` | ABOUT THE MODEL ALONE, by the same owner: a primitive that is not one of the heap, whose arguments so typed are not of the kinds that the primitive takes, or not as many as it takes, has no value in a state that satisfies the environment strictly. Of a primitive of regions it is true and says nothing of Simplify: the model's machine gives none of them a value |
| `canonical_may_occur` and four more (the same section) | `canonical_may_occur_statement`, .. | ABOUT THE MODEL ALONE, by the same owner: in a well-formed environment, the canonical element that the environment answers at the normal name mode for a `Simple` that may occur in terms may itself occur in terms; so, in a well-formed environment, an argument so typed may occur in terms (also said of an environment that fits). With no premise on the environment: every free variable of the type of an argument so typed, and of the alias type of the argument at any kind, may occur in terms. The conclusions are that a `Simple` is bound at the normal name mode and that a variable is in scope: nothing is said of a valuation, of kinds, or of whether the alias type fits |
| `get_tag_of_immediate_runs` (the section "The model's statements about a primitive, said of its run") | `get_tag_of_immediate_runs_statement` | ABOUT THE MODEL ALONE, by the owner of the model's statements: where the model's prover `prove_is_int` proves, of the type of an argument so typed (`argument_typed`), that every value of it is a tagged immediate, `Get_tag` of the argument has no value in a state that satisfies the environment strictly, on any heap (`never_runs`). It is the model's statement about the `Let` of such a `Get_tag`, said of the run |
| `load_of_constant_no_value` (the section "The model's statements about a primitive, said of its run") | `load_of_constant_no_value_statement` | ABOUT THE MODEL ALONE, by the owner of the model's heap: a `Block_load` whose argument is a constant has no value, in every state of the machine and on every heap, whatever its access kind, its field and its mark |
| `load_of_constant_never_runs` (the same section) | `load_of_constant_never_runs_statement` | ABOUT THE MODEL ALONE, by the same owner: the same, in the form that the model's rule for a `Let` that goes wrong takes (`never_runs`), under every environment. It asks nothing of the environment |
| `block_load_runs_typed` (the same section) | `block_load_runs_typed_statement` | ABOUT THE MODEL ALONE, by the same owner: every value that a run of a `Block_load` gives has the unknown type of the kind of the values (`runs_typed`). It says the kind of the value and nothing more |
| `unknown_fits` (the same section) | `unknown_fits_statement` | ABOUT THE MODEL ALONE, by the same owner: the unknown type of a kind fits every environment (`type_fits`) |
| `block_load_witnesses` (the same section) | `block_load_witnesses_statement` | ABOUT THE MODEL ALONE, by the same owner: TWO CLOSED RUNS. The load of field 0 from the constant 5 has no value on the empty heap; the same load, marked `Mutable`, from a variable bound to a location whose cell is a mutable block with the one field 7, has the value 7 and leaves the heap and the record as they came |
| `block_set_value` (the same section) | `block_set_value_statement` | ABOUT THE MODEL ALONE, by the same owner: every value that a run of a `Block_set` gives is the unit constant, in every state of the machine and on every heap, whatever the access kind, the field, the mark and the arguments. It does not say that a store runs, and it says nothing of the heap after |
| `block_set_runs_typed` (the same section) | `block_set_runs_typed_statement` | ABOUT THE MODEL ALONE, by the same owner: every value that a run of a `Block_set` on two arguments gives has the type of the tagged immediate 0 (`runs_typed`) |
| `block_set_witness` (the same section) | `block_set_witness_statement` | ABOUT THE MODEL ALONE, by the same owner: ONE CLOSED RUN. On a heap that binds a location to a mutable block with the one field 7, the store of 9 to field 0 of a variable bound to that location has the value unit, and the heap after has, in front, the location bound to the block with the field 9 |
| `load_shape_no_names` (the section "The model's statements about a primitive, said of its run") | `load_shape_no_names_statement` | ABOUT THE MODEL ALONE, by the owner of the model's heap: THE SHAPE OF A LOAD (`load_shape`: the model's type of the blocks of values that have the field, of the tag of the access kind where it is known, of which a variable holds that field) names nothing in a relation, at any depth |
| `load_known` (the same section) | `load_known_statement` | ABOUT THE MODEL ALONE, by the same owner: where the model's prover `Provers.meet_block_field_simple` answers a simple of the type of an argument so typed (`argument_typed`), a `Block_load` of that field of the argument, whatever its mark, runs as the simple (`runs_as`), the simple may occur in terms, and every value of the load has the alias type of the simple (`runs_typed`) |
| `load_has_shape` (the same section) | `load_has_shape_statement` | ABOUT THE MODEL ALONE, by the same owner, AND OF ONE STATE, with no typing environment: a `Block_load` that has run from a state in which the argument holds a block of values that is no location (`holds_a_block_of_values`) leaves the heap and the record as they came, and the value of the argument has the type of the shape of the load under every valuation in which the variable holds the value loaded |
| `aliases_of_simple_has` (the section "The aliases of a `Simple`, in the model") | `aliases_of_simple_has_statement` | ABOUT THE MODEL ALONE, by the owner of the model's typing environment: the set that the model's `aliases_of_simple` answers has the aliases of the `Simple` (`Aliases.get_aliases`) whose name mode in the environment is at least the one asked for, and no other `Simple` |
| `aliases_of_simple_in_scope` (the same section) | `aliases_of_simple_in_scope_statement` | ABOUT THE MODEL ALONE: at the normal name mode, a variable of that set may occur in terms |
| `aliases_of_simple_same_value` (the same section) | `aliases_of_simple_same_value_statement` | ABOUT THE MODEL ALONE: at the normal name mode, where the `Simple` asked about is a symbol, a constant, or a variable that may occur in terms, every `Simple` of that set has the value of the `Simple` asked about, in every state that satisfies the environment |
| `example_env_fits` (the section "An environment with aliases in which meets may be made") | `example_env_fits_statement` | ABOUT THE MODEL ALONE, by the owner of the model's typing environment. Of the model's `example_env`, an example of the model patterned on what Simplify builds for a small term and not an environment of the compiler, in which two names are aliases of a third: it is built; meets may be made in it (`typing_env_fits`); it is not bottom; the valuation where the third name holds 7 satisfies it strictly. TWO PREMISES ARE WITNESSED TOGETHER, not all the premises of a theorem |
| `alpha_numbers_in_range` (the section "A variant of a term, in the model") | `alpha_numbers_in_range_statement` | ABOUT THE MODEL ALONE, by the owner of the model's statements for these proofs: two terms that are `alpha_equivalent` have their numbers in range together |
| `refines_from_variant` (the same section) | `refines_from_variant_statement` | ABOUT THE MODEL ALONE: in every state, a term that refines a term that is `alpha_equivalent` to the source refines the source |
| `unit_refines_from_variant` (the same section) | `unit_refines_from_variant_statement` | ABOUT THE MODEL ALONE: a unit that refines a unit that is `alpha_equivalent` to the source unit refines the source unit, each run on its own from the same imports |
| `defined_variable_fits` (the section "Steps of the model's typing environment that keep `typing_env_fits`") | `defined_variable_fits_statement` | ABOUT THE MODEL ALONE, by the owner of the model's typing environment: where a variable that is not bound is defined, an environment that fits still fits |
| `replaced_equation_fits` (the same section) | `replaced_equation_fits_statement` | ABOUT THE MODEL ALONE: where a name is given a type by `Typing_env.replace_equation`, an environment that fits still fits, if the type fits, the name is of its kind, the type is neither obviously unknown nor obviously bottom, and it is not an alias unless the name is not canonical |
| `added_alias_fits` (the same section) | `added_alias_fits_statement` | ABOUT THE MODEL ALONE: if the environment fits, two `Simple`s are canonical, bound and of one kind, AND `Typing_env.add_alias` OF THE TWO ANSWERS `Some (Ok result)`, the environment of the result fits. It does not say that `add_alias` answers so |
| `model_add_equation_kept` (the same section) | `model_add_equation_kept_statement` | ABOUT THE MODEL ALONE, UNDER ALL ITS PREMISES: the first environment fits (`typing_env_fits`), the type fits it (`type_fits`), the name is of the kind of the type, AND the meet `Flambda2_types.add_equation`, made with the model's join and the choices `repaired_choices`, ANSWERS `Some` of an environment. Then that environment fits and keeps what fitted, was of a kind or was bound in the first (`typing_env_kept`). It does not say that the meet answers `Some` |
| `declared_kept` (the section "The environment of a use with declared parameters") | `declared_kept_statement` | ABOUT THE MODEL ALONE, by the owner of the model's typing environment: where parameters that are different variables and that the environment does not bind are defined (`Typing_env.add_definitions_of_params`), the environment with them defined keeps the one given (`typing_env_kept`), every `Simple` that may occur in terms still may, each parameter is of its kind, and no level before the current one has an equation on a parameter. The environment given fits (`typing_env_fits`) |
| `equation_kept` (the same section) | `equation_kept_statement` | ABOUT THE MODEL ALONE: where a variable is given a type by `Typing_env.replace_equation`, the environment with the equation keeps the one given and every `Simple` that may occur in terms still may, IF the environment given fits, the type fits it, the variable is of the kind of the type, the type is not an alias unless the variable is not canonical, the type is not obviously bottom, AND the type is not obviously unknown OR no level before the current one has an equation on the variable. A closed term of the file of instances shows that the conclusion fails without the last of these |
| `use_env_kept` (the same section) | `use_env_kept_statement` | ABOUT THE MODEL ALONE, UNDER ALL ITS PREMISES: the environment given fits; the parameters are different variables that it does not bind; each type is of the kind of its parameter, fits the environment given, is no alias and is not obviously bottom. Then the environment with the parameters defined and each given its type, the first first, keeps the environment given, and every `Simple` that may occur in terms still may. A type may be obviously unknown |
| `kind_of_simple_of_kind` (the section "Tests of two conditions of `typing_env_fits`") | `kind_of_simple_of_kind_statement` | ABOUT THE MODEL ALONE, by the owner of the model's typing environment: the function `kind_of_simple` answers `Some` of a kind exactly where the `Simple` is of that kind in the environment (`simple_of_kind`) |
| `levels_agree_by_up_to` (the same section) | `levels_agree_by_up_to_statement` | ABOUT THE MODEL ALONE: the test `levels_agree_by`, GIVEN A COMPARISON OF TWO TYPES, answers `true` exactly when each equation that counts in the levels is of a type that the comparison accepts with the type that the environment has for the name |
| `levels_agree_by_sound` (the same section) | `levels_agree_by_sound_statement` | ABOUT THE MODEL ALONE: IF THE COMPARISON ACCEPTS TWO TYPES ONLY WHERE THEY ARE EQUAL, `true` of `levels_agree_by` gives `levels_agree`. No such comparison is given in Rocq |
| `levels_agree_by_complete` (the same section) | `levels_agree_by_complete_statement` | ABOUT THE MODEL ALONE: if the comparison accepts every type with itself, `levels_agree` gives `true` of `levels_agree_by`; so `false` shows that `levels_agree` fails |
| `levels_agree_type_eqb` (the same section) | `levels_agree_type_eqb_statement` | ABOUT THE MODEL ALONE: the same at the model's `type_eqb`: `levels_agree` gives `true` of `levels_agree_by type_eqb`. The converse is not stated |
| `aliases_kinded_b_sound` (the same section) | `aliases_kinded_b_sound_statement` | ABOUT THE MODEL ALONE: `true` of the test `aliases_kinded_b` gives `aliases_kinded`, of any environment |
| `aliases_kinded_b_complete` (the same section) | `aliases_kinded_b_complete_statement` | ABOUT THE MODEL ALONE: IN AN ENVIRONMENT OF WHICH `typing_env_well_formed` ANSWERS `true`, `aliases_kinded` gives `true` of `aliases_kinded_b`; so `false` shows there that `aliases_kinded` fails |
| `env_fits_b_fits` (the same section) | `env_fits_b_fits_statement` | ABOUT THE MODEL ALONE: IF THE COMPARISON ACCEPTS TWO TYPES ONLY WHERE THEY ARE EQUAL, `true` of `env_fits_b` (the four tests `typing_env_well_formed`, `levels_agree_by`, `aliases_kinded_b` and `types_fit_b`) gives `typing_env_fits`. `false` does not show that `typing_env_fits` fails |
| `example_env_passes` (the same section) | `example_env_passes_statement` | ABOUT THE MODEL ALONE: the model's `example_env`, which has aliases between names and is an example of the model and not an environment of the compiler, is built and passes the four tests, with `type_eqb` for the comparison |
| `wrong_kind_env_fails` (the same section) | `wrong_kind_env_fails_statement` | ABOUT THE MODEL ALONE: `wrong_kind_env`, a term of the model's functions in which a variable of the kind of naked immediates is made equal to a variable of the kind of values, is built; it has the invariant, `types_fit_b` answers `true` of it and it is not bottom; `aliases_kinded_b` answers `false`; `aliases_kinded` fails, and `typing_env_fits` fails |
| `stale_level_env_fails` (the same section) | `stale_level_env_fails_statement` | ABOUT THE MODEL ALONE: of `stale_level_env`, a term of the model's functions in which a variable is given a type in one level and the unknown type in the next, `typing_env_well_formed` and `types_fit_b` answer `true`, its aliases are kinded and it is not bottom; `levels_agree_by type_eqb` answers `false`; `levels_agree` fails, and `typing_env_fits` fails |
| `reached_call_keeps`, `held_of_returns_same` and fifty-eight more (the section "The states that a list of calls reaches") | `reached_call_keeps_statement`, `held_of_returns_same_statement`, .. | the set of states that calls of one fixed list reach from named starting states, the list, and what a state of the set holds: that held follows the build of a type; that where a call of the list, from a state of the set and an input held there, returns or raises, the state after is of the set, holds its answer or its exception and what was held before, and comes after the state before (`reached_call_keeps`; no theorem says that a call returns or raises); that what a call of the list returns at the state where it starts is held there (`held_of_returns_same`), and the like for constructors, constants and the fuel; the forms in which a claim is asked from such states, with their lemmas; that each form over the port's monad is the form over a machine at the port's machine; that one group of laws gives a smaller one; and that three entries of the list are calls that the Rocq text makes. ABOUT THE SET AND THE LIST ALONE; NO CLAIM ABOUT THE COMPILER IS TAKEN AND NONE IS PROVED; NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |
| `contents_held`, `pair_contents_held` and `name_new_unread` (the section "The states that a list of calls reaches") | `contents_held_statement`, `pair_contents_held_statement`, `name_new_unread_statement` | FROM LAWS OF THE READINGS THAT ARE PREMISES AND ARE NOT PROVED OF THE COMPILER (`state_laws` for the first two; `view_follows` and `names_one` for the third): the numbers of a set of numbers held are held, by what one of those laws says `Set_.elements` answers; the same of a set of pairs; and an identifier new at a state reads, at a later state, as a variable that no identifier read before reads as. NO CLAIM IS PROVED OF THE COMPILER; NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |
| `try_to_reify_binds_states` (the section "`try_to_reify`, from the states that listed calls reach") | `try_to_reify_binds_states_statement` | THE FUNCTION `try_to_reify` OF THE TEXT OF SIMPLIFY (`lifting/Reification.v`), WITH EACH CLAIM ABOUT WHAT A DECLARED FUNCTION RETURNS TAKEN ONLY FROM A STATE THAT LISTED CALLS REACH AND THAT HOLDS THE ARGUMENTS OF THE CALL: if the text returns, and the premises hold, the pair that it returns has `reified_binds`, the definition that `try_to_reify_binds` (the section "Reification, for the `Let`") concludes with, at the readings of the state in which the call ends. It does not say that the text returns, nor which of the two holds of a term. It says nothing of a call where `T.reify` answers `Lift`, lifting is allowed and the name mode is normal: a premise fails there. THE PREMISES, NONE OF THEM PROVED OF THE COMPILER: thirty-one named ones (nine claims about what a declared function returns, each asked from a reached state that holds the arguments; four claims that a declared function runs as its Rocq text, with every fuel and from every state; eighteen laws about the states and the readings) and the conditions of the call (`reify_binds_start`), which the caller of the theorem has to give. THE STARTING STATES ARE A PARAMETER: no theorem shows that a call of `try_to_reify` in a run of the compiler is from a state that is reached and holds its arguments. REACH: NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" (it says: "A statement of these files that was added after that reading is not classified here."). The reviewer's words on the premises, of the version that it read: "31 NAMED GROUP FIELDS =18 laws +9 call claims +4 text claims; 3 qualified source-TRUE, 28 NOT DECIDED, PLUS the caller's conditions." |
| `try_to_reify_keeps_states` (the same section) | `try_to_reify_keeps_states_statement` | THE SAME FUNCTION OF THE TEXT, WITH NO GROUP OF NAMED CLAIMS AND NO READING. ITS PREMISE ON THE CALLS IS A NEST, `reify_does_not_lift_calls`: a premise on what the declared calls answer after the state of the call, which says that, where `T.reify` answers `Lift`, the declared test of the name mode, where it returns, and the flag are not both true. Where the flag is false the nest holds whatever the calls answer (`no_flag_does_not_lift`); where the flag is true it is not proved of the compiler. From a reached state that holds the accumulator, the term, the bound variable and the kind, where the nest holds (so the text does not lift) and the text returns, the state after is reached, holds what the state of the call held and the pair returned, and comes after the state of the call; each call that the text makes on that way is a call of the list. It says no more than that, and it does not say that the text returns. REACH: NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler"; it takes no group of named claims, and the nest is its premise on the calls |
| `reify_machine_statement_iff`, `reification_gives_text_claims` and twenty-one more (the same section) | `reify_machine_statement_iff_statement`, `reification_gives_text_claims_statement`, .. | THE OTHER THEOREMS OF THE FIVE FILES OF PROOFS OF THE SECTION. TWELVE SAY THAT A FORM OVER THE PORT'S MONAD IS THE FORM OVER A MACHINE AT THE PORT'S MACHINE: of each group of premises of the two theorems above (`port_reification_ok_iff`, `port_reify_binds_start_iff`, `port_reify_binds_calls_iff` and eight more whose names begin `port_` and end `_iff`), and of the statement of the first itself (`reify_machine_statement_iff`). THREE SAY THAT A GROUP OF AN EARLIER SECTION GIVES A GROUP TAKEN HERE: the group `reification` gives the two claims that `DE.add_equation_on_variable` and `DA.with_denv` run as their texts (`reification_gives_text_claims`), the group `texts` gives the two that `DA.denv` and `DE.typing_env` do (`texts_give_value_text_claims`), and `text_held_laws` gives `reify_text_held` (`text_held_laws_give`). EIGHT ARE SMALLER: which constructor of an answer of `T.reify` each case of the nest stands for (`answer_case_ties`); what the typing environment of an accumulator is, as the texts have it (`accumulator_typing_env_is`), and, UNDER THE TWO CLAIMS OF TEXT, that an accumulator reads as an environment of the model where that typing environment does (`text_env_gives_accumulator`), and, WHERE THERE IS A STATE OF THE PORT, the converse (`accumulator_gives_text_env`); what a name reads as through a view, for any machine (`gnames_view_reads`); that the nest of the second theorem holds where the flag of lifting is false, and that the nest of the first gives it (`no_flag_does_not_lift`, `reify_calls_do_not_lift`); and, UNDER THE LAWS OF THE STATES AND THE CLAIM ABOUT `Simple.equal` OF A SIMPLE AND ITSELF, that where `Simple.equal` of two simples held answers false, what the first reads as is not the variable that the second reads as (`equal_false_not_the_variable`). WHERE A CLAIM ABOUT THE COMPILER STANDS IN ONE OF THEM IT IS A PREMISE; NONE IS PROVED OF THE COMPILER; NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |
| `primitive_arm_reaches_reify`, `named_primitive_reaches_reify`, `reify_called_holds_three` (the section "The arm of a primitive of `simplify_named` calls `try_to_reify`") | `primitive_arm_reaches_reify_statement`, `named_primitive_reaches_reify_statement`, `reify_called_holds_three_statement` | THE ARM OF `simplify_named0` AND OF `simplify_named` WHERE THE DEFINING EXPRESSION IS A PRIMITIVE, WITH NO CLAIM ABOUT THE COMPILER, NO LAW AND NO READING: from a reached state that holds the accumulator, the pattern, the primitive and the debugging information, if the arm returns, either a run of the declared test of the name mode returned false, or the declared `simplify_primitive` returned from a reached state that holds its four arguments and, where its result asks for reification, the declared `try_to_reify` returned from a reached state after that one that holds its six arguments (so the accumulator, the bound variable and the kind: the third theorem); of `simplify_named`, the same, or a fatal error of `simplify_named0` was caught. They say where two calls are made and nothing of what is returned; they do not say that the arm returns. THE STARTING STATES ARE A PARAMETER: no theorem shows that the start of the arm is reached in a run of the compiler. REACH: NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler"; they take no claim about the compiler |
| `reify_called_binds`, `primitive_arm_reify_binds` (the same section) | `reify_called_binds_statement`, `primitive_arm_reify_binds_statement` | THE WALK JOINED TO `try_to_reify_binds_states`, at the call of the declared `try_to_reify` that the arm of `simplify_named0` makes (the first theorem is of the call, the second of the arm from its start): if the premises hold, the pair that the call returned has `reified_binds` at the readings of the state in which that call ends, for every environment and variable of the model for which the caller's condition holds. THE PREMISES, NONE OF THEM PROVED OF THE COMPILER: the thirty-one named ones of `try_to_reify_binds_states`; one more claim of text, that the declared `try_to_reify` runs as its Rocq text with every fuel and from every state (`text_try_to_reify`); AND THE CALLER'S CONDITION `primitive_answer_gives_start`, on the accumulator that the declared `simplify_primitive` answered, WHICH IS NOT PROVED OF ANY ACTUAL CALLER IN SIMPLIFY'S TEXT. They do not say that the arm returns, nor that a result asks for reification, and nothing of `simplify_named`. REACH: NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |
| `gjoin_gives_unit_premise`, `port_join_premise_iff`, `reify_called_binds_machine`, `reify_called_is_at` (the same section) | the statement of each, of the same name with `_statement` | THE WHOLE PREMISE OF THE JOIN AS ONE DEFINITION OVER A MACHINE (`gjoin_premise`). OVER EVERY MACHINE, CONDITIONALLY (`gjoin_gives_unit_premise`): if that whole premise holds, the whole premise of `try_to_reify_binds_states` holds at the state of the call (`greify_binds_premise`) and the text returned from that state what the declared function returned; it concludes no `reified_binds`. AT THE PORT'S MACHINE: the instance of the definition is the premise in the form of the states (`port_join_premise_iff`); the joined statement with that one premise (`reify_called_binds_machine`); and the call of the walk with its states and its answer named (`reify_called_is_at`). WHERE A CLAIM ABOUT THE COMPILER STANDS IN ONE OF THEM IT IS A PREMISE; NONE IS PROVED OF THE COMPILER; NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |
| `reify_keeps_term_states` (the section "`try_to_reify` keeps the term, from the states that listed calls reach") | `try_to_reify_keeps_term_states_statement` | ABOUT THE TEXT OF SIMPLIFY ALONE, the function `try_to_reify` of `lifting/Reification.v`: from a reached state that holds the accumulator, the bound variable and the kind, under the nest `reify_keeps_term_calls`, if the text returns, it returns the term given, as a result that is Ok, and the accumulator given: the conclusion of `try_to_reify_keeps`, at the states that listed calls reach. THE NEST IS A PREMISE ON WHAT THE DECLARED CALLS ANSWER, NOT PROVED OF THE COMPILER AND CHECKED AT NO CALL: the eight declared calls of the text down to `T.reify`, each asked from the reached states after the end of the call before that hold its arguments; of what `T.reify` answers at the two functions of the text it asks `Cannot_reify`, or a `Lift` where the test of the name mode and the flag are not both true, or a `Simple` of which `Simple.equal` answers true with the simple of the variable; an answer that is Invalid is shut out. No group of named claims, no law, no reading, nothing of the model. NOT COVERED: a constant that is lifted, a term that is made of another `Simple`, Invalid; of them it says nothing, not that what the text returns is another pair. It does not say that the text returns, nor that the declared `try_to_reify`, which `simplify_named` calls, runs as this text, and nothing of the state after. THE STARTING STATES ARE A PARAMETER: this section does not establish that a call in a run of the compiler is from a reached state. REACH: NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |
| `reify_keeps_term_machine`, `keeps_term_machine_iff`, `port_keeps_term_calls_iff`, `keeps_term_calls_do_not_lift`, `keeps_gives_term_calls`, `keeps_term_calls_later` (the same section) | `try_to_reify_keeps_term_machine_statement`, `try_to_reify_keeps_term_machine_iff_statement`, `port_reify_keeps_term_calls_iff_statement`, `keeps_term_calls_do_not_lift_statement`, `landed_reify_keeps_gives_term_calls_statement`, `keeps_term_calls_later_statement` | THE SAME THEOREM WITH ITS WHOLE PREMISE AS ONE CONJUNCTION OVER A MACHINE, AT THE PORT'S MACHINE (`reify_keeps_term_machine`; it is of that machine, not of every machine), AND FIVE BRIDGES, NONE OF WHICH SAYS WHAT THE TEXT RETURNS: the two statements are one (`keeps_term_machine_iff`); the instance over a machine of the nest, at the port's machine, is the nest (`port_keeps_term_calls_iff`); the nest gives the nest of `try_to_reify_keeps_states` from the same state (`keeps_term_calls_do_not_lift`); the premise `reify_keeps` of `try_to_reify_keeps` gives the nest, at every record of states and from every state (`keeps_gives_term_calls`: it derives a premise that is asked from some states from one that is asked from every state, it is no evidence that either holds of the compiler, and no converse is proved); the nest asked after a state is asked after every later state, where `stays` has its laws (`keeps_term_calls_later`). WHERE A CLAIM ABOUT THE COMPILER STANDS IN ONE OF THEM IT IS A PREMISE; NONE IS PROVED OF THE COMPILER. REACH: NOT CLASSIFIED in the count of the section "Claims that do not hold of the compiler" |

The first three are in `FlambdaPortIntArithTableSpec.v` and
`FlambdaPortIntArithTableProofs.v`. The others are in
`FlambdaPortIntArithTableKindsSpec.v` and
`FlambdaPortIntArithTableKindsProofs.v`; the four about Invalid in
`FlambdaPortIntArithInvalidSpec.v` and
`FlambdaPortIntArithInvalidProofs.v`; the six about the model's term
and Invalid in `FlambdaPortIntArithInvalidTermSpec.v` and
`FlambdaPortIntArithInvalidTermProofs.v`; the two about the model's
term and The_other_side in `FlambdaPortIntArithOtherSideSpec.v` and
`FlambdaPortIntArithOtherSideProofs.v`; the seven about what
`simplify` returns in `FlambdaPortIntArithOtherSideResultSpec.v` and
`FlambdaPortIntArithOtherSideResultProofs.v`; the two about the
model's term and Exactly in `FlambdaPortIntArithExactlySpec.v` and
`FlambdaPortIntArithExactlyProofs.v`; the two about two claims on
OCaml's `List` in `FlambdaPortListClaimsSpec.v` and
`FlambdaPortListClaimsProofs.v`; the one about the check of Simplify's
Rocq text on the set of one number in
`FlambdaPortIntArithExactlyKernelSpec.v` and
`FlambdaPortIntArithExactlyKernelProofs.v`; the four about what
`simplify` returns where its table answers Exactly in
`FlambdaPortIntArithExactlyResultSpec.v` and
`FlambdaPortIntArithExactlyResultProofs.v`; the one about what
`simplify` returns where both arguments have one known number in
`FlambdaPortIntArithBothKnownSpec.v` and
`FlambdaPortIntArithBothKnownProofs.v`; the three about the operation
of Simplify's Rocq text on two known numbers in
`FlambdaPortIntArithTwoNumbersSpec.v` and
`FlambdaPortIntArithTwoNumbersProofs.v`; the two that have both
together where both arguments have one known number, in
`FlambdaPortIntArithTwoNumbersResultSpec.v` and
`FlambdaPortIntArithTwoNumbersResultProofs.v`;
`outcome_right_is_the_models` in `SimplifyOutcomeSpec.v` and
`SimplifyOutcomeProofs.v`; the two of the model on another primitive in
`FlambdaModelIntArithOtherPrimitiveSpec.v` and
`FlambdaModelIntArithOtherPrimitiveProofs.v`; the one of the model on
the type of the results in `FlambdaModelIntArithTheseTypedSpec.v` and
`FlambdaModelIntArithTheseTypedProofs.v`; the theorem of the whole
function in `SimplifyIntArithTaggedSpec.v` and
`SimplifyIntArithTaggedProofs.v`; the theorem of physical equality in
`SimplifyPhysEqualSpec.v` and `SimplifyPhysEqualProofs.v`, with its
contracts in `SimplifyPhysEqualContractsSpec.v` and
`SimplifyAccumulatorContractsSpec.v`; the four of the unary primitives
in `SimplifyUnaryPrimitivesSpec.v` and
`SimplifyUnaryPrimitivesProofs.v`, with their contracts in
`SimplifyUnaryContractsSpec.v`, and the model's lemma for `Is_int` in
`FlambdaModelIsIntProvedSpec.v` and
`FlambdaModelIsIntProvedProofs.v`; the two of the simples in
`SimplifySimpleSpec.v` and `SimplifySimpleProofs.v`, with their
contracts in `SimplifySimpleContractsSpec.v`; the theorem of the
comparison of tagged immediates in `SimplifyIntCompTaggedSpec.v` and
`SimplifyIntCompTaggedProofs.v`, with its contracts in
`SimplifyIntCompContractsSpec.v`; the four of the model on that
comparison in `FlambdaModelIntCompPossibleSpec.v` and
`FlambdaModelIntCompPossibleProofs.v`; the one of the model on the
unsigned comparison in `FlambdaModelUnsignedCompareSpec.v` and
`FlambdaModelUnsignedCompareProofs.v`; the thirty-six of the unary
primitives that record a kind in `SimplifyUnaryKindsSpec.v` and
`SimplifyUnaryKindsProofs.v`, with their contracts in
`SimplifyUnaryKindsContractsSpec.v`; the theorem of the dispatcher of
the binary primitives in `SimplifyBinaryPrimitiveSpec.v` and
`SimplifyBinaryPrimitiveProofs.v`; the model's rules for exits in `FlambdaModelExitsSpec.v` and
`FlambdaModelExitsProofs.v`, the relation of the parameters that a
handler loses in `FlambdaModelParamsDroppedSpec.v` and
`FlambdaModelParamsDroppedProofs.v`, and the definitions of
`FlambdaModelTagsSpec.v`; the one of the model about the range of the
valuation of the target of a join in
`FlambdaModelJoinTargetRangeSpec.v` and
`FlambdaModelJoinTargetRangeProofs.v`; the same at a use that knows
the variables that the join brings in, in
`FlambdaModelJoinTargetRangeUseSpec.v` and
`FlambdaModelJoinTargetRangeUseProofs.v`; a witness of the model, that
the property of
the tags does not pass a join, in `FlambdaModelTagsJoinInstanceSpec.v`
and `FlambdaModelTagsJoinInstanceProofs.v`; the property of the tags
as the meaning of types reads a type, what gives it, what it gives and
which steps keep it, in `FlambdaModelTagsReadSpec.v` and
`FlambdaModelTagsReadProofs.v`; a test that decides that property, in
`FlambdaModelTagsReadTestSpec.v` and
`FlambdaModelTagsReadTestProofs.v`; witnesses of that property on two
joins and a meet of the model, in
`FlambdaModelTagsReadInstancesSpec.v` and
`FlambdaModelTagsReadInstancesProofs.v`; the two theorems of the
way down and the way up of an `Apply_cont` in
`SimplifyApplyContSpec.v`, `SimplifyApplyContUpSpec.v` and their Proofs
files; the theorem of the way down of a [Switch] in `SimplifySwitchSpec.v` and
`SimplifySwitchProofs.v`, with its readings in
`SimplifySwitchReadingsSpec.v`, its contracts in
`SimplifySwitchContractsSpec.v` and two lemmas of the model in
`FlambdaModelSwitchArmSpec.v` and `FlambdaModelSwitchArmProofs.v`; the theorem of the equations on the parameters of a continuation at a
use in `SimplifyJoinEquationsSpec.v` and `SimplifyJoinEquationsProofs.v`,
with its readings in `SimplifyJoinReadingsSpec.v` and its group of
contracts in `SimplifyJoinContractsSpec.v`; the two theorems of the way up of an `Apply_cont` where arguments are
dropped or a shortcut is followed, and the three of the premises on
`good`, in `SimplifyApplyContDropSpec.v`, `SimplifyApplyContForwardSpec.v`,
`SimplifyApplyContGoodSpec.v` and their Proofs files; the twenty-eight of the model about a primitive, said of its run, in
`FlambdaModelPrimitiveRunsSpec.v`, `FlambdaModelResultTypesFitSpec.v`,
`FlambdaModelArgumentFitsSpec.v`, `FlambdaModelKindMismatchRunsSpec.v`
and `FlambdaModelArgumentInTermsSpec.v`, each with its Proofs file; the theorem of the way up of a [Switch] in `SimplifySwitchUpSpec.v` and
`SimplifySwitchUpProofs.v`, with its contracts in
`SimplifySwitchUpContractsSpec.v`; the one of the model about `Get_tag` of a tagged immediate, said of
its run, in `FlambdaModelUnaryPrimitiveRunsSpec.v` and
`FlambdaModelUnaryPrimitiveRunsProofs.v`; the theorem of the binding of the variable of a result in
`SimplifyBindingSpec.v` and `SimplifyBindingProofs.v`, with one lemma
about the text of `define_variable0`, for that proof, in
`SimplifyDefineVariableLemmas.v`, a file of one lemma, of which the
target prints nothing; the stronger theorem of that binding in
`SimplifyBindingFullySpec.v` and `SimplifyBindingFullyProofs.v`, and
two definitions about the environment after a `Let` in
`SimplifyEnvironmentAfterSpec.v`, a file of definitions with no
theorem (the conclusion of that theorem names one of the two,
`let_starts_all`); the theorem of that binding with what may occur in
terms in `SimplifyBindingTermsSpec.v` and
`SimplifyBindingTermsProofs.v`; the definitions of what a result gives
a `Let`,
which the theorems of
that form conclude, in `SimplifyResultBindsSpec.v`; the theorems of the binary primitives for a `Let` in
`SimplifyIntCompTaggedBindsSpec.v`, `SimplifyIntArithTaggedBindsSpec.v`,
`SimplifyPhysEqualBindsSpec.v` and `SimplifyBinaryPrimitiveBindsSpec.v`,
each with its Proofs file; the three of the model about the aliases of
a `Simple`, in `FlambdaModelAliasesOfSimpleSpec.v` and
`FlambdaModelAliasesOfSimpleProofs.v`; the theorem of the definition
of the parameters of a continuation in `SimplifyJoinDefineSpec.v` and
`SimplifyJoinDefineProofs.v`, with its groups of contracts in
`SimplifyJoinDefineContractsSpec.v`; the model's contract of a join
for the runs that have a property in `FlambdaModelJoinOnRunsSpec.v`
and `FlambdaModelJoinOnRunsProofs.v`, and the exits of a body at a
join in `FlambdaModelJoinExitsSpec.v` and
`FlambdaModelJoinExitsProofs.v`; the two theorems of the environment
of a use of a continuation in `SimplifyJoinUseEnvSpec.v` and
`SimplifyJoinUseEnvProofs.v`, with their groups of contracts in
`SimplifyJoinUseEnvContractsSpec.v`; the theorem of the parameters at
the unknown types of their subkinds in
`SimplifyJoinUnknownTypesSpec.v` and
`SimplifyJoinUnknownTypesProofs.v`, with its groups of contracts in
`SimplifyJoinUnknownTypesContractsSpec.v`; the theorem of the
environment of a handler where no join is made in
`SimplifyJoinHandlerNoJoinSpec.v` and
`SimplifyJoinHandlerNoJoinProofs.v`, with its groups of contracts in
`SimplifyJoinHandlerContractsSpec.v`; the theorem of the environment
of a handler for one inlinable use in
`SimplifyJoinHandlerOneUseSpec.v` and
`SimplifyJoinHandlerOneUseProofs.v`, with its groups of contracts in
`SimplifyJoinHandlerOneUseContractsSpec.v`; a witness of what the
premise `target_good` supposes of the valuations in
`FlambdaModelJoinExitsWitnessSpec.v` and
`FlambdaModelJoinExitsWitnessProofs.v`; the forty of the unary
primitives for a `Let` in `SimplifyUnaryBindsSpec.v` and
`SimplifyUnaryBindsProofs.v`, with their contracts in
`SimplifyUnaryBindsContractsSpec.v`; the one of the answer of the test
of the kinds in `SimplifyArgKindMismatchSpec.v` and
`SimplifyArgKindMismatchProofs.v`; a witness that the premises on the
model's side of those theorems can hold together, in
`SimplifyBindsWitnessSpec.v` and `SimplifyBindsWitnessProofs.v`; the
theorem of `simplify_primitive` at a binary primitive in
`SimplifyPrimitiveBinaryBindsSpec.v` and
`SimplifyPrimitiveBinaryBindsProofs.v`; the theorem of
`simplify_named` at a binary primitive in
`SimplifyNamedBinaryBindsSpec.v` and
`SimplifyNamedBinaryBindsProofs.v`; the forms that a statement of a
`Let` takes of what `simplify_named` gives, with four theorems between
forms, in `SimplifyNamedBindsAsSpec.v` and
`SimplifyNamedBindsAsProofs.v`; the forms with more of what a result
gives a `Let`, with one claim on the free names of the term kept and
one theorem between two forms, in `SimplifyBindsFullySpec.v` and
`SimplifyBindsFullyProofs.v`; the theorems of the binary primitives in
the form with more in `SimplifyBinaryBindsFullySpec.v` and
`SimplifyBinaryBindsFullyProofs.v`, with the lemmas of the three
primitives in `SimplifyIntArithTaggedBindsFullyLemmas.v`,
`SimplifyIntCompTaggedBindsFullyLemmas.v` and
`SimplifyPhysEqualBindsFullyLemmas.v`; the theorems of
`simplify_primitive` and of `simplify_named` at a binary primitive in
the form with more in `SimplifyNamedBinaryBindsFullySpec.v` and
`SimplifyNamedBinaryBindsFullyProofs.v`; the one of the model about an
environment with aliases, in `FlambdaModelFitsWitnessSpec.v` and
`FlambdaModelFitsWitnessProofs.v`; the theorem of the way up of an
`Apply_cont` whose handler is inlined at its one use, and its witness,
in `SimplifyApplyContInlineSpec.v`, `SimplifyApplyContInstancesSpec.v`
and their Proofs files; the two theorems of the way up of an
`Apply_cont` whose continuation has a rewrite and then a shortcut or
an inlined handler in `SimplifyApplyContDropForwardSpec.v`,
`SimplifyApplyContDropInlineSpec.v` and their Proofs files; the
theorem of the way up of an `Apply_cont` with a trap action in
`SimplifyApplyContTrapSpec.v` and its Proofs file; the three of the
model about a variant of a term, in `FlambdaModelAlphaVariantSpec.v`
and `FlambdaModelAlphaVariantProofs.v`; the four of the model about
steps that keep `typing_env_fits`, in `FlambdaModelFitsKeptSpec.v` and
`FlambdaModelFitsKeptProofs.v`; the eight of the model about the load
and the store of a field of a block, said of their runs, in
`FlambdaModelBlockLoadRunsSpec.v` and
`FlambdaModelBlockSetRunsSpec.v`, each with its Proofs file; the three
of the model about the load of an immutable field of a block, in
`FlambdaModelImmutableLoadRunsSpec.v` and
`FlambdaModelImmutableLoadRunsProofs.v`; the
theorems of the load marked `Mutable` and of the store to a field of a
block for a `Let` in `SimplifyMutableBlockLoadSpec.v` and
`SimplifyBlockSetSpec.v`, each with its Proofs file, with their
readings and their group of contracts in
`SimplifyBlockAccessContractsSpec.v` and their witness in
`SimplifyBlockAccessWitnessSpec.v` and its Proofs file; the eleven of
the model about tests of two conditions of `typing_env_fits`, in
`FlambdaModelEnvTestsSpec.v` and `FlambdaModelEnvTestsProofs.v`; the
theorem of the join at a join point in `SimplifyJoinPointsJoinSpec.v`
and `SimplifyJoinPointsJoinProofs.v`, with its group of contracts in
`SimplifyJoinPointsContractsSpec.v`; the theorem of the environment of
a handler that is made from the environment of the fork in
`SimplifyJoinHandlerJoinSpec.v` and `SimplifyJoinHandlerJoinProofs.v`,
with its group of contracts in
`SimplifyJoinHandlerJoinContractsSpec.v`; the exits of a body at a
join for valuations in range in `FlambdaModelJoinInRangeSpec.v` and
`FlambdaModelJoinInRangeProofs.v`, with a closed witness of its
premises in `FlambdaModelJoinInRangeWitnessSpec.v` and
`FlambdaModelJoinInRangeWitnessProofs.v`; the same rule where the join
brings in a variable that the uses know in
`FlambdaModelJoinInRangeUseSpec.v` and
`FlambdaModelJoinInRangeUseProofs.v`, with a closed witness of its
premises in `FlambdaModelJoinInRangeUseWitnessSpec.v` and
`FlambdaModelJoinInRangeUseWitnessProofs.v`; the second theorem of the
environment of a handler for one inlinable use in
`SimplifyJoinHandlerOneUseMadeSpec.v` and
`SimplifyJoinHandlerOneUseMadeProofs.v`; the relation of the way up
and its bridges in `SimplifyExprUpRelationSpec.v`,
`SimplifyExprUpRelationRwSpec.v` and their Proofs files; the merge of
the arms of a Switch in SimplifySwitchMergeSpec.v, with its contracts
in SimplifySwitchMergeContractsSpec.v and its proofs in
SimplifySwitchMergeProofs.v; the way up of a Switch with a mask
rewrite in SimplifySwitchKeptSpec.v, with its contract in
SimplifySwitchKeptContractsSpec.v and its proof in
SimplifySwitchKeptProofs.v; the way down of a `Let` in
`SimplifyLetDownSpec.v` and `SimplifyLetDownProofs.v`, with a witness
for premises of it in `SimplifyLetWitnessSpec.v` and
`SimplifyLetWitnessProofs.v`; the theorem of reification where it
keeps the term in `SimplifyReifyKeepsSpec.v` and
`SimplifyReifyKeepsProofs.v`; the six of the model about reification,
said of the runs of a `Let`, in `FlambdaModelReifyRunsSpec.v` and
`FlambdaModelReifyRunsProofs.v`; the theorem of reification for the
`Let` in `SimplifyReifyBindsSpec.v` and `SimplifyReifyBindsProofs.v`,
with its group of contracts in `SimplifyReifyContractsSpec.v` and its
witness in `SimplifyReifyWitnessSpec.v` and its Proofs file; the
theorem of `simplify_named` at a primitive of any arity in the form
with more in `SimplifyNamedPrimitiveBindsFullySpec.v` and
`SimplifyNamedPrimitiveBindsFullyProofs.v`, with the definitions of a
result that reifies in `SimplifyReifiesSpec.v` and the two claims
about `Or_invalid.map` in `SimplifyOrInvalidMapContractsSpec.v`; the
stronger way down of a Switch in SimplifySwitchWithinSpec.v and
SimplifySwitchWithinProofs.v; the three of the model about the
environment of a use with declared parameters, in
`FlambdaModelParamsKeptSpec.v` and `FlambdaModelParamsKeptProofs.v`,
with closed instances in `FlambdaModelParamsKeptInstances.v`. This
page is about the first
three until the section "The seven kinds of integer".

THE MODEL'S SIDE: `simplify/FlambdaSimplifyArithSpec.v`,
`int_arith_identities_statement`, which the model proves
(`int_arith_identities`). It says what the model's operation is at each
place of Simplify's table for integer arithmetic that answers `Exactly`,
`The_other_side` or `Invalid`. The model does not have the table.

THE PORT'S SIDE: `Simplify_binary_primitive.v`, the table itself
(`symmetric_op_one_side_unknown`, `op_lhs_unknown`, `op_rhs_unknown`), as
the compiler's `simplify_binary_primitive.ml` has it.

WHAT THE TWO THEOREMS SAY. For a machine width, an operation and a known
number that fits that machine width: the ported function never raises;
and if it returns an answer, the state is as it was and, for every number
`j` in the range of the model's tagged immediates as the other argument:
`Exactly r` means that the model's operation has the result that `r`
reads as; `The_other_side`, that it has the result `j`; `Invalid`, that it
has no result.

WHAT THEY DO NOT SAY.

- NOT COMPLETENESS, and not that two tables are equal. The answers
  `Cannot_simplify`, `Negation_of_the_other_side` and
  `Bitwise_not_of_the_other_side` have no obligation: a table that
  answered `Cannot_simplify` everywhere would have both theorems. A wrong
  answer among the three covered ones is found; a simplification that is
  missed is not.
- NOTHING OF A RUN THAT IS OUT OF FUEL. A function of which every run is
  out of fuel has both theorems. No termination is claimed. (A run that
  raises is not such a run: the theorems forbid it.)
- NOT THAT THE COMPILER'S NUMBERS HAVE 63 BITS. The model is of the 64-bit
  target only: its tagged immediates have 63 bits. For another machine
  width the theorems are true sentences about the model's 63-bit
  operation, and are not the model's word on the compiler's 31-bit
  immediates.
- NOTHING NEW ABOUT DIVISION BY ZERO: that `Div` and `Mod` by zero have no
  result is the model's own decision.
- NOTHING ABOUT THE OCAML THAT IS EXTRACTED. The theorems are about the
  Rocq text of the port (`../GUIDE.md`, section 8).

## What is assumed

The two theorems are CONDITIONAL. The numbers of the table are of the type
`Num.t` of `Number_adjuncts.For_tagged_immediates`, and the table calls
four functions of that module. `decl/Number_adjuncts.v` DECLARES all five:
each is a parameter, of which Rocq knows the type and no more. (The table
does not call the ported `Number_adjuncts.v`. Nothing here says that
`Num.t` is `Target_ocaml_int.t`.) So the statements have:

THREE THINGS THAT THE READER CHOOSES. The theorems hold for every choice
that has the four claims below.

| name | what it is |
|---|---|
| `machine_width` | the machine width that the table is given |
| `value : Num.t -> Z` | a reading of a number as an integer |
| `compatible : Num.t -> Prop` | the numbers that fit that machine width |

FOUR CLAIMS ABOUT THE COMPILER THAT ARE NOT PROVED. Each is a named
proposition of the Spec file, and a premise of both theorems. None is a
theorem.

| name | the declared entry (`decl/Number_adjuncts.v`) | what is assumed |
|---|---|---|
| `zero_is_0` | `Number_adjuncts.For_tagged_immediates.Num.zero` | at `machine_width` it never raises; if it returns, the number is compatible and reads as 0, and the state is as it was |
| `one_is_1` | `Number_adjuncts.For_tagged_immediates.Num.one` | the same, 1 |
| `minus_one_is_m1` | `Number_adjuncts.For_tagged_immediates.Num.minus_one` | the same, -1 |
| `equal_is_equality` | `Number_adjuncts.For_tagged_immediates.Num.equal` | ON TWO COMPATIBLE NUMBERS it never raises; if it returns, it says whether the two read as the same integer, and the state is as it was |

Each theorem also has, as a premise, that the known number is compatible.

WHY `compatible`. In the compiler these four are the functions of
`Target_ocaml_int` (`number_adjuncts.ml`, the module
`For_tagged_immediates`). A number there is of one of three widths; the
three constants are made of the width of the machine width that they are
given; and the test of equality ends in a fatal error on two numbers of
different widths (`target_ocaml_int.ml`). So a claim that `Num.equal`
never raises on EVERY pair would be false of the compiler. The claim is
made on the numbers that fit the machine width, and nothing says that
every number does.

NOTHING IS ASSUMED of the compiler's arithmetic on its numbers
(`Num.add`, `Num.mul`, ..): the table does not compute, it compares the
known number with three constants. No premise says that the known number
is in a range: a test that succeeds says that it reads as 0, 1 or -1.
THAT IS SO OF THESE TWO THEOREMS, and not of the whole folder: two
theorems of the section "The port's operation on two known numbers
against the model's operation", and the two of the section "What the
ported Simplify returns where both arguments have one known number,
together with the model's refinement", have ten claims about that
arithmetic as premises.

THE CONTRACTS HAVE A MODEL (`contracts_have_a_model`): a type of numbers
with a reading, a set of compatible numbers and four functions that have
the four claims. A number of it has a mark that says whether it fits. Its
test of equality ends in a fatal error on two numbers with DIFFERENT
marks: one that fits and one that does not. On two numbers that both do
not fit it returns. The model shows that the claims are no contradiction,
and that the claim about the test does not ask it to return on every
pair. It does not show that a claim is true of the compiler.

## Claims that do not hold of the compiler

The monad uses the abstract type `ocaml_state` of Port_monad.v, intended
to represent the compiler's flags, references, tables and counters.
Claims about calls are expressed using definitions such as `if_returns`
and `runs_as_text`; their exact guards and conclusions are those of the
cited definitions. The record `readings` of SimplifyReadingsSpec.v
supplies some interpretation functions. Other statements use additional
functions or indexed relations.

A reading is the chosen connection between compiler values and the model
in a statement. Some parts are partial functions and may leave a value
unread; others are relations, which can admit more than one reading of a
value. Not every part is partial. Here a reading COVERS a value when it
admits the model meaning named by the entry. Where readings are indexed,
the required relations are at the index used in the claim. The entry may
also require faithful output readings or other conditions. These
conditions are part of the stated coverage, not facts supplied merely by
choosing a reading.

A guarded conclusion about a source term applies only when the term's
required input readings hold. Omitting those readings does not prove a
stronger result about that term: it leaves that conclusion inapplicable.
But assumed groups can concern calls unrelated to that particular term,
and some claims require readings of their outputs. Removing readings is
therefore not in general a way of making every assumed claim easier to
satisfy. Where a reading fails an entry's coverage or other conditions,
that entry does not classify it; another entry may still apply. No
complete instance for the compiler is obtained just by omitting a
witness.

The claims discussed here are asked at every fuel and every state of the
compiler, under the guards that each of them states, and not only at the
states of one run. A reading is fixed and does not take the state. The
tables of the compiler can give one identifier different descriptions in
different histories of calls. The entries below give failures of assumed
claims about calls of the compiler, or claims that cannot hold together.
The source arguments in these entries are from reading the compiler and
runtime, not from running them. The entry on a variable after the
current unit changes also records two runs of its equation and meet
witnesses. Those observations do not validate the other entries. The
record of what was read for each
entry is kept outside this tree. Where an entry says "no condition on
the reading", what it says holds under any reading. Where it says "under
a coverage", it holds only for the readings that cover the witness of
that entry and meet the conditions that the entry states; readings
outside that coverage are not classified here, and no instance of the
claims for the compiler is given. The theorems that take these claims
remain proved implications. Nothing here shows a fault in a compilation.
The witness states of these twelve entries are made by histories of the
compiler's own public calls that a run can perform (a reset, an
allocation, a setter); that is the rule by which the entries were
counted, and it is not a guard in the statements. Where the width of the
machine matters, the witnesses are at 64 bits. Calls said to start from
the same empty table are alternative calls, each from that table, and
not one call after the other in one table. Each statement named keeps
its name and its place. Stating it again under a new name needs a domain
of states, readings and laws of its own, which these words do not
supply.

THE COUNT, OF THE FILES ABOUT SIMPLIFY'S FUNCTIONS. 222 statements of
these files were read for this section. A statement of these files that
was added after that reading is not classified here. Of the 222, 18 take
claims that cannot all hold of the compiler, with no condition on the
reading (the entries below that say so); 103 take claims that fail,
separately or together, under the coverage and conditions of their
entries; 10 are listed apart, at the end of this section; for 49 nothing
is decided here; and 42 assume no claim of this kind (lemmas of the
model, witnesses, equivalences, schemas), which is not to say that they
are proved of the compiler. A statement is counted once, in the first of
these that applies to it.

THE MAKERS OF CONSTANTS, TAGGED AND NAKED (no condition on the reading;
14 statements). The fields `make_constant_of_number` and `make_zero` of
`makers` cannot hold together with `make_naked_constant` of
`result_makers`, nor with `make_bool_constant` of `physical_equality`,
under one reading of simples, whatever that reading is. The compiler's
makers of the tagged 0 and of the naked 0, in alternative calls from the
same empty table of constants, answer the same identifier. The claims
force it to read as a tagged constant and as a naked constant, and those
are different constructors whatever the numbers read as.

THE MAKERS OF CONSTANTS, 0 AND -1 (no condition on the reading; 11
statements, 8 of them also in the entry above). The field
`num_minus_one` of `numbers` and the fields `make_constant_of_number`
and `make_zero` of `makers` cannot hold together under one reading,
whatever that reading is. At the width of 64 bits the first forces the
reading of the number that the compiler returns to be -1; that the
number fits is something the field concludes, not a guard on its input.
The call that makes the tagged -1 answers, in an alternative call from
the same empty table of constants, the identifier that the call that
makes the tagged 0 answers (the hashes of the two constants are equal).
The claims force that identifier to read as the tagged -1 and as the
tagged 0. This is not a finding about overflow.

THE FLAG FOR JOIN POINTS (no condition on the reading; 1 statement). The
premise `join_flag_off` says that the flag for join points reads false,
at every state, with no guard. It is false at a state in which the flag
has been set to true. The flag is true by default at -O2, -O3 and -O4
unless it is overridden.

REIFICATION (under a coverage; 1 statement). The fields
`reify_simple_reads` and `reify_simple_only_value` of `reification`
cannot hold together for a reading that faithfully covers the two types
of the witness, with no variables, symbols or aliases, for naked 0 and
tagged 0, and one model environment for both that is well formed and
strictly satisfiable. The chosen empty typing environment of the
compiler has the matching width of 64 bits, and the types hold no
identifier of a constant made before. Alternative calls of reification
from the same empty table of constants answer the same identifier. The
claims require the same model simple to evaluate to both distinct
constants in one common valuation that satisfies the environment
strictly.

THE PROVER OF TAGGED IMMEDIATES (under a coverage; 14 statements). The
fields `prover_known` and `prover_invalid` of `provers` each have a
witness in which the compiler returns. For `prover_known`: the type
reads as the alias, of kind value, of the tagged 0, while the table
gives its identifier the tagged 4294967297; the compiler answers the set
of that one number, which does not cover the 0 of the model. This needs
the reading to cover the type and the environment of the witness and to
read the answered set and its numbers faithfully. For `prover_invalid`:
the type reads as the alias, of kind value, of the tagged 1, while the
table gives its identifier the null constant; the compiler answers
Invalid although the 1 of the model is possible. This needs the reading
to cover the type and the environment, and nothing of the answered set
or of numbers. The guards of the fields on the model (well formed
inputs) hold in both witnesses. The two failures need not be at one
state.

THE SAME PROVER, IN THE OLDER FORM (under a coverage; 2 statements). The
premise `invalid_has_none` is asked of every environment and type that
the readings relate, before the case of the call, with no guard that the
inputs are well formed or fit. For relations that cover the type of the
tagged 1 and the empty environment of the entry above, it fails by that
entry's witness for `prover_invalid`. The witness does not show the
later premise of the two statements, which is about the call that is
simplified, to hold.

ADDING A VARIABLE WHEN THE MODEL FINDS NO SINGLETON (under a coverage;
88 statements). The field `add_variable_no_singleton_answer` of
`unary_makers` says that adding a variable does not return, under its
guards: the accumulator is read, its environment is not bottom, the
reading gives the chosen variable no type in that accumulator, the type
is read, and the model's singleton test returns None. In the witness the
whole type reads as a tagged type whose inner alias of naked immediates
holds the tagged 0 in the model. At the state of the call that
identifier describes the naked 0, and the compiler adds the new variable
(of kind value, in the normal mode) and returns. The reading must cover
that whole type, read the accumulator as the model's empty environment
that is not bottom, and give the chosen variable no type. Reading the
identifier alone is not that reading.

THE PROVER "IS AN IMMEDIATE" (under a coverage; 6 statements). The field
`prove_is_int_proved` of `unary_provers` is false at a state whose table
of constants gives the identifier of the null constant the description
of the tagged 1: the type is an alias of the null constant that was made
before a reset, the compiler answers that the value is proved to be an
immediate, and the model answers that it does not know. The reading must
cover that type and the empty environment; these are well formed inputs.
Nothing is needed of a reading of sets or numbers.

THE TYPE OF A SIMPLE (under a coverage; 11 statements). The field
`type_simple_in_term` of `simples` is false at a state whose table of
constants gives the identifier the naked 0 where the reading gives the
tagged 0: the compiler answers a type of the kind of naked immediates,
and the model a type of the kind of values. The call of the witness is
in the normal mode. The reading must cover that simple and the empty
environment, and preserve the outer kind of the compiler's type. A
change of the number alone, within one kind, would not show this.

AN EQUATION OR A MEET AFTER THE CURRENT UNIT CHANGES (under a coverage;
70 statements). The fields `equation_terms` and `meet_terms` of
`environments` require preservation of normal-mode membership under
their respective guards. The witness has a cached variable in the normal
mode, of unknown type of kind value. The current unit is then set to
another unit than the variable's. Adding the equation that the variable
is the tagged 0 returns with the variable in the mode of types, so it is
no longer a member in the normal mode. Meeting the alias of that
variable with the type of the tagged 0, in either order, also returns
`Ok` with that loss. The type of the tagged 0 is itself an alias of a
constant.

For the equation, the reading must cover the input environment, name and
type, with the field's model-fit guards. For the meet, it must cover the
input environment and both types with `meet_inputs_well_formed`, and the
type returned. Both fields are contradicted by one admitted reading of
the returned environment that faithfully gives the variable its changed
mode. This is not said of every equation or meet on a foreign variable,
or of readings outside this coverage. The same 70 statements take the
whole group; the second field adds no statement to the count.

The witness has a source argument. In two recorded runs of one built
test program, the tester also observed the equation returning a
non-bottom environment and both meet orders returning `Ok`. For this
case, normal-mode membership was true before and false after, and the
variable's mode changed from normal to in types. With the variable's
alias first, the meet answered that alias type; with the tagged 0 first,
it answered the type of the tagged 0. These are observed answers and
memberships, not observations of which internal branch ran.

In each run, each of the three calls lost the variable at five of the
eight tested changed-unit cases in each of eight settings. In the
unchanged-unit control it kept the variable at normal in all 64 cases
for each call. These are repeated settings of the same cases, not a
claim about arbitrary inputs or effective internal strategy changes. The
tests used their replay, not the claims' `R`, and did not evaluate all
the Rocq fit premises. They set the current unit explicitly, rather than
obtaining the state from a real compilation. The runs used the same
build, tree and cases. They do not prove the coverage, ordinary-driver
reachability or a complete native instance.

THE PROVER OF PHYSICAL EQUALITY (under a coverage; 11 statements, all of
them also in the first entry). The field `prover_phys_equal` of
`physical_equality` has a witness in which the compiler returns, on two
types of boxed 64-bit integers that are not aliases and not null: one
holds the number 0 itself, the other an alias of a constant that reads
as the naked 64-bit 0. After a reset the identifier of that alias
describes the naked 64-bit 4294967297. The compiler answers that the two
are proved different, and the model answers that it does not know. The
reading must cover these two whole types and the empty environment; the
guards of the field on them hold. This is not said of every two boxed
types.

THE EQUALITY OF SIMPLES THAT READ AS POISON (under a coverage; 3
statements). The fields `simple_equal` of `inline_terms` and
`simples_equal` of `reification` compare every pair of simples that
read. At 64 bits, from a valid initialized constant table with fewer
than 2^30 entries, the compiler's own calls can make two poisons of kind
Value with different strings and then compare their simples. On the
ordinary returning paths they have different identifiers, so
`Simple.equal` returns false. Require one fixed reading to cover both at
that same state as `Const (Poison Value)`, faithfully reading the
descriptors but omitting the diagnostic strings, as the model does. Both
fields then assert that false is true, since the two readings are equal.
A reading that refuses either poison is outside this coverage. No
variable-only, type or environment guard in these fields excludes the
pair. The affected statements are `rebuild_ac_dropped_inlined`,
`rebuild_apply_cont_inlined` and `try_to_reify_binds`. The last is
already counted under other entries. The first two now count here, not
among those listed apart. The proof's use of equality only against a
variable does not weaken the whole field taken by its statement. On 28
November 2026, reading the compiler's poison interning and identifier
equality with the model's omission of the diagnostic string showed this
failure under the stated two-poison coverage; neither the compiler nor
the runtime was run for this finding.

LISTED APART. COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS
COUNT. The statements below are counted apart: a counterexample to a
claim that they assume is known at a store, or by a history, that the
rule of this count does not admit. It is not said that there is no
other.

A claim that each of them assumes has a witness in which the compiler
returns, at a store that is well typed and whose table entry for a
handle of an auxiliary simple holds a bare constant. The fixed reading
reads that handle as a variable, and gives the readings of structure, of
names and of substitution that the witness needs. No history of the
compiler's public calls is shown to make that particular store; a
reading that refuses flagged simples excludes it. This does not say that
no history of public calls can give a witness against the claim. The
statements to which this applies (13): `rebuild_ac_dropped_forwarded`,
`rebuild_ac_dropped_inlined`, `rebuild_apply_cont_dropping`,
`rebuild_apply_cont_forwarded`, `rebuild_apply_cont_inlined`,
`rebuild_apply_cont_trap`, `rebuild_apply_cont_up`,
`simplify_block_set_binds`, `simplify_mutable_load_binds`,
`rebuild_switch_kept`, `rebuild_switch_merged`, `rebuild_switch_stay`
and `rebuild_switch_up`; `simplify_block_set_binds`,
`simplify_mutable_load_binds`, `rebuild_ac_dropped_inlined` and
`rebuild_apply_cont_inlined` are counted above, under a coverage.

Under a faithful reading of the Let, of its variables as different, and
of the free names of the body answered, `let_descr` and `let_opens`
cannot hold together for the opening shown. A finite history of public
calls makes the counter and the stamp of that opening, and it needs
2^63 - 1 temporary creations with resets between them; such a history is
not counted as one that a run can perform. The statements to which this
applies (2): `let_down_step` and `let_binary_down_step`;
`let_binary_down_step` is counted above, with no condition on the
reading.

## The seven kinds of integer

The table is in a functor of the port, `Int_ops_for_binary_arith`, over a
module of numbers. The port applies it at seven modules, as the compiler
does. The model's `int_arith_identities` is for every kind of integer of
the model. So `FlambdaPortIntArithTableKindsSpec.v` states, and
`FlambdaPortIntArithTableKindsProofs.v` proves, of EACH OF THE SEVEN
TABLES what the two theorems above say of the first, AT THE WIDTH OF ANY
KIND of the model:

| the port's module | its numbers (`decl/Number_adjuncts.v`) | the kind that the compiler pairs with it, and the model's width | the two theorems |
|---|---|---|---|
| `Int_ops_for_binary_arith_tagged_immediate` | `For_tagged_immediates` | `Standard_tagged_immediate`, 63 bits on the 64-bit target | `tagged_op_lhs_unknown_sound`, `tagged_op_rhs_unknown_sound` |
| `Int_ops_for_binary_arith_naked_immediate` | `For_naked_immediates` | `Standard_naked_immediate`, 63 bits on the 64-bit target | `naked_op_lhs_unknown_sound`, `naked_op_rhs_unknown_sound` |
| `Int_ops_for_binary_arith_int8` | `For_int8s` | `Standard_naked_int8`, 8 bits | `int8_op_lhs_unknown_sound`, `int8_op_rhs_unknown_sound` |
| `Int_ops_for_binary_arith_int16` | `For_int16s` | `Standard_naked_int16`, 16 bits | `int16_op_lhs_unknown_sound`, `int16_op_rhs_unknown_sound` |
| `Int_ops_for_binary_arith_int32` | `For_int32s` | `Standard_naked_int32`, 32 bits | `int32_op_lhs_unknown_sound`, `int32_op_rhs_unknown_sound` |
| `Int_ops_for_binary_arith_int64` | `For_int64s` | `Standard_naked_int64`, 64 bits | `int64_op_lhs_unknown_sound`, `int64_op_rhs_unknown_sound` |
| `Int_ops_for_binary_arith_nativeint` | `For_nativeints` | `Standard_naked_nativeint`, 64 bits on the 64-bit target | `nativeint_op_lhs_unknown_sound`, `nativeint_op_rhs_unknown_sound` |

ON THE 64-BIT TARGET: THE MODEL IS OF THAT TARGET ONLY. In the compiler
the width of the two kinds of immediates and of the native integers is
that of the target: it is less on a 32-bit target. The model has 63 and
64 bits for them, and no other width. At those three kinds a theorem
here is about the model's operation at the model's width; it is not the
model's word on a 32-bit target. The widths of the other four kinds are
the same on every target.

The statement of `K_op_lhs_unknown_sound` is `K_op_lhs_unknown_statement`,
and so for `rhs`. Each begins `forall kind : standard_int`, and then is
one of two general statements (`lhs_unknown_table_sound`,
`rhs_unknown_table_sound`: of any numbers, any table and any width) at
the module's numbers, its table and the width of `kind`.

EACH IS CONDITIONAL, in the way of the section before this one: the same
three things are the reader's to choose, and the same four claims are
premises, ON THE NUMBERS OF THE THEOREM'S OWN MODULE (`Num.zero`,
`Num.one`, `Num.minus_one` and `Num.equal` of the module of the second
column). So the fourteen theorems rest on TWENTY-EIGHT CLAIMS ABOUT THE
COMPILER THAT ARE NOT PROVED: four of one shape for each of the seven
declared modules. None is a theorem. What the section before this one
says of `compatible`, and of what is not assumed, holds of each.

WHICH KIND GOES WITH WHICH MODULE IS A READING. The model's identities
hold for every kind of the model. So each ported table is sound for the
model's operation at the width of EVERY kind, and each statement is for
every kind. The third column names the kind that the compiler pairs
with the module: in the compiler each module of numbers gives its kind
(`standard_int_kind`, in `number_adjuncts.ml`), and the kind of the
model is the one of the same name. The port cannot say it: `decl/`
declares each module's `standard_int_kind` as a parameter. So a theorem
here does not say that a table is used at its own kind. It says that its
covered answers are sound at whichever kind it is used.

WHAT THEY DO NOT SAY: what the two theorems above do not say, for each of
the seven. And nothing of the tables of the shifts, of the comparisons
and of the floats, which are other functors of the same ported file.

WHY TWO PAIRS OF FILES. The model's statements about terms
(`let_int_arith_tagged_statement`) are for the tagged immediates only,
and write the width as `tagged_width`. The first pair of files is the
statement that fits them, and it does not change.
`tagged_statements_agree` says that its two statements follow from the
two of the tagged immediates among the fourteen, at the kind
`Standard_tagged_immediate`. For the other six kinds the model has no
statement about terms. Of the model, each of the fourteen uses the
definitions of its operation and one theorem, `int_arith_identities`.

THE PROOF IS WRITTEN ONCE, in a functor over the argument of the port's
functor. Rocq takes the table of that functor at a module of `decl/` for
the port's own table at that module: each of the fourteen theorems is one
application.

WHAT `Print Assumptions` SHOWS of each of the fourteen today: eight
names, all parameters, of the same kinds as for the first two theorems.
Seven are declared entries of `decl/`: the type `Num.t` and the four
functions of the theorem's own module of numbers; that module's
`standard_int_kind`; the type `Target_system.Machine_width.t`. One is of
the kit: `ocaml_state`. Of `tagged_statements_agree` it shows the eight
of the tagged immediates: its statement names their table.

## Where the ported Simplify answers Invalid

`FlambdaPortIntArithInvalidSpec.v` and
`FlambdaPortIntArithInvalidProofs.v`. They are about
`Binary_arith_like.simplify` of the ported `Simplify_binary_primitive.v`,
at the tagged immediates: the function that simplifies an integer
operation from the types of its two arguments.

| theorem | statement | says |
|---|---|---|
| `invalid_only_where_no_result` | `invalid_only_where_no_result_statement` | THE STEP: the port's `simplify_only_one_side_known` at the tagged immediates, as `simplify` calls it, with the table `op_lhs_unknown`. If it returns an Invalid result, the model's operation has no result on any number in range and the reading of any known number |
| `simplify_invalid_is_sound` | `simplify_invalid_is_sound_statement` | the same of the port's `simplify` itself, for the runs that take the step |
| `fold_names_its_elements` | `fold_names_its_elements_statement` | with the step that notes each number that it is given, a fold that has the rule of the fold for a list returns, if it returns, that list in some order |
| `ported_create_is_not_invalid` | `ported_create_is_not_invalid_statement` | the port's text of `Simplify_primitive_result.create` does not make an Invalid result |

THE STEP. Where the prover of the right argument answers a set of known
numbers and the prover of the left does not know, `simplify` looks each
known number up in the table `op_lhs_unknown`, gathers a set of possible
results, and answers Invalid if the set is empty. The theorems say:
INVALID ONLY WHERE THE MODEL'S OPERATION HAS NO RESULT, for every known
number and every number in the range of the model's tagged immediates
as the left argument.

ON THE RIGHT ARGUMENT ONLY. With the right argument known the table is
`op_lhs_unknown`, which answers `Invalid` for `Div` and `Mod` on a known
number that reads as 0. With the left argument known the table is
`op_rhs_unknown`, and no line of THAT TABLE answers `Invalid`. That is
why the statement is made for the right argument. (This is a reading of
the two tables; no theorem says it.) NOTHING IS SAID OF THE STEP WITH
THE LEFT ARGUMENT KNOWN: not that the same statement is true there, and
not that the step cannot answer Invalid there. The port's definition of
the step takes any fold and any table. Where the fold returns its first
accumulator, the port's empty set of results (as the compiler's fold
does on a set of no number), the step calls `result_invalid`, whatever
the table is. On the compiler's path the set of known numbers is meant
not to be empty: `simplify` asserts it before the step, with the
declared `is_empty` of the sets of numbers. Nothing here gives a law of
that `is_empty`, so no statement here says that the set has a number.

THE MODEL'S CHOICE THAT THIS RESTS ON. `eval_int_arith` has no
result in one place: `Div` and `Mod` on a zero divisor. The model marks
that as a choice for the human (the comment at `eval_int_arith` in
`semantics/FlambdaPrimitiveSpec.v`, decision D14; the Spec file quotes
it): it is right for a division that follows a test of the divisor, and
nothing checks it for the unsafe divisions. These theorems are the first
that are proved from the port to that choice. They agree with the model
because of it, and only under it.

THE FOUR DEFINITIONS OF THE PORT. The four functions of the step
(`result_unknown`, `result_invalid`, `check_possible_results`,
`only_one_side_known`) are LOCAL to `simplify` in the compiler. The port
has each as a definition of the functor `Binary_arith_like`, before
`simplify`, with a name by the port's rule for a local function of the
compiler: `simplify_result_unknown`, `simplify_result_invalid`,
`simplify_check_possible_results`, `simplify_only_one_side_known`.
`../README.md` has the table of such names (the section "The local
functions of the compiler that have a name here"), and `../GUIDE.md`,
section 5, has the rule. Each is the port's lines of the local function,
with the variables of `simplify` that it uses as its first parameters;
another of the four comes in as a function; `simplify` calls the
definition. So each application of the functor has the four, and the
statements here name those of the port's module of the tagged
immediates, `Binary_int_arith_tagged_immediate`. The theorem about
`simplify` unfolds the port's `simplify` and meets its call of the step.
WHAT IS NOT SAID: that each definition is the compiler's local function.
That is the port's transcription, as for every definition of a ported
file, and it is read against the compiler's file. `make named` of the
port reads the form of the name and where it stands, and not the body.

WHY THE STATEMENTS ARE AT THE TAGGED IMMEDIATES, and not once over the
argument of the port's functor. A statement of Rocq is not for every
module. And the port's functor `Binary_arith_like` defines a type, the
possible results, of which the four definitions speak. ONE FORM OVER
EVERY ARGUMENT WAS TRIED, at an earlier state of this folder, AND IT
FAILED: a functor of this folder that applies the port's functor once
more to its argument. That application makes another type of the
possible results than the port's module has, and an equation between the
port's `simplify` and its body written again over the new application
could not be proved by `reflexivity`. That is the failure of the form
that was tried. It does not show that no form over every argument holds;
no other was tried. For another kind of integer the same statements can
be written at that kind's module of the port, which has the four
definitions too. None is written here.

AN INVALID RESULT IS DEFINED (`is_invalid_result`), not chosen by the
reader. `decl/` has the type of the results as an inductive type and a
record: a result is Invalid if it is `Simplified` of a record whose
`simplified_named` is `Or_invalid.Invalid`, which is the test of the
compiler's own `Simplify_primitive_result.is_invalid`.

THE PREMISES, of three kinds. The step has the first two kinds; the
statement of `simplify` has all three.

| kind | name | what it is |
|---|---|---|
| THE READER CHOOSES | `machine_width`, `value`, `compatible` | as for the table |
| THE READER CHOOSES | `nums`, `known` | a set of numbers and a list of numbers. They are not free of each other: the rule of the fold below is a premise, and with the step that notes each number, the list that a fold with the rule returns, if it returns, is `known` in some order (`fold_names_its_elements`). That is a fact about the returned list: of a fold that does not return the rule holds for every list, and nothing says which numbers are in `nums`. A premise asks that every number of `known` is compatible |
| A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED | `zero_is_0`, `one_is_1`, `minus_one_is_m1`, `equal_is_equality` | the four contracts of the table; they are used through the table's theorem |
| A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED | `fold_visits .. nums known` | A GENERIC RULE OF INVARIANT for the declared fold of the sets of numbers on `nums`, ABOUT WHAT THE FOLD RETURNS ONLY. For every step and every invariant: if the invariant holds at the start, and each step keeps it for a number of `known`, then THE ACCUMULATOR THAT THE FOLD RETURNS, IF IT RETURNS, has the invariant for a list that is `known` in some order. It says nothing of this operation, of the state, of an exception or of a run out of fuel. IT IS NOT A CLAIM ABOUT THE CALLS OF THE STEP, whatever its name says: a fold that calls the step more often, or on another number, and does not keep what those calls return has the rule; a fold that raises or is out of fuel on every run has it for every list. It does not say which numbers are in the set `nums` |
| A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED | `create_is_not_invalid` | the declared `Simplify_primitive_result.create`, if it returns, does not return an Invalid result |
| WHAT SELECTS THE CASE (the statement of `simplify` only) | five premises under THE CASE | what five calls of `simplify` return on its arguments, if they return: `DA.denv`, `DE.typing_env`, the prover of the left argument (it does not know), the prover of the right (the set `nums`), `DE.machine_width`. Each is said for every state, because the statement does not know in which state the call is made: so it also says that the call answers nothing else from another state. They say nothing of what a prover's answer means |

WHY `create_is_not_invalid` STAYS A PREMISE, although the port has that
function's text. `simplify` calls `Simplify_primitive_result.create` of
`decl/`: a parameter, of which Rocq knows the type and no more. The
ported `Simplify_primitive_result.v` has the function's text, over a
record of its own, and `ported_create_is_not_invalid` proves the claim
of that text. That shows why the claim is believed. It cannot stand for
the premise: Rocq cannot give a parameter a definition, and nothing says
that the declared function is the ported one.

NOTHING IS ASSUMED of the other declared functions that the step calls
(the head of the Spec file lists them): the conclusion is about a run
that returns and about Invalid only, and holds whatever they return.

WHAT THEY DO NOT SAY.

- NOT THE MODEL'S PREMISE YET. The model's fourth conclusion asks
  `results (fun _ _ r => r = None)`, over the numbers that the MODEL's
  prover answers for the model's type of an argument. The conclusion
  here is over the list `known` and a reading `value` of the compiler's
  numbers: a precursor of it. NOTHING IS OPEN FOR THE SIDE THAT IS NOT
  KNOWN: the model's `possible_tagged_immediate` has the range as its
  first part whatever the model's prover answers, and the conclusion is
  for every number in range. STILL OPEN, for the known side: that every
  number in range that the model's prover answers for the right
  argument is the reading of a number of `known` (the one crossing of
  the prover that is left for this premise). And, for the model's
  conclusion itself: how the compiler's terms, types and environments
  are read as the model's. (The next section has that crossing as a
  premise, for types and typing environments, and reaches the model's
  conclusion under it.)
- ONE DIRECTION, and not completeness: if the result is Invalid, the
  model's operation has no result. Not that Simplify answers Invalid
  wherever it has none.
- NOT THE OTHER PLACES where `simplify` answers Invalid: a prover that
  answers that the type has no number (the next section has it); both
  arguments known and no pair with a result.
- NOTHING OF A RUN THAT RAISES, OF THE STATE, OR OF A RUN OUT OF FUEL.
  The statements have the form `if_returns`: if the computation
  returns, the value has the property. The theorems of the table have a
  stronger form: no run raises, and the state is as it was. That form
  would need a claim about every declared function that the step calls;
  and the port's own text ends some runs of `simplify` in an exception
  (a fatal error, a failed assertion).
- NOT THAT THE PREMISES HOLD TOGETHER WITH CALLS THAT RETURN. Each of
  the FIVE PREMISES OF THE CASE is about a call if it returns, so it
  holds of a call that never returns (one that raises, or is out of
  fuel, on every run), and the statement then says nothing: for one,
  the two provers of the tagged immediates are one declared function
  (`unboxed_prover`), so where `arg1_ty` and `arg2_ty` are the same type
  the two premises of the provers hold together only if that call never
  returns. The other premises are not all of that form. The two new
  contracts (`create_is_not_invalid`, `fold_visits`) are. The four
  contracts of the table are stronger (no run raises, and the state is
  kept): a call that is out of fuel on every run has them, and a call
  that raises does not. The condition on `known` is not about a call.
  Where `known` has no number the conclusion says nothing. No statement
  here shows an instance in which all the calls return.
- Nothing of the answers with a term, of the type that the result
  variable gets, of the other six kinds of integer, or of the extracted
  OCaml.

WHAT `Print Assumptions` SHOWS of these four today. Of the theorem about
`simplify`: 99 names. Of the step: 79. Of
`ported_create_is_not_invalid`: 39. Of `fold_names_its_elements`: one,
`ocaml_state`. ALL ARE PARAMETERS: declared entries of `decl/` (the
types and the functions that the body of `simplify`, and what it calls,
name: that is why the lists are long), two of the kit (`ocaml_state`,
`print_fatal_message`), and one that the ported file itself declares
(`K_Standard_int_or_float_to_kind`).

## The model's term where the ported Simplify answers Invalid

`FlambdaPortIntArithInvalidTermSpec.v` and
`FlambdaPortIntArithInvalidTermProofs.v`. Three of their theorems are the
first of this folder that END WITH A CONCLUSION OF THE MODEL ABOUT TERMS:
the fourth conclusion of `let_int_arith_tagged_statement`
(`simplify/FlambdaSimplifyArithSpec.v`). The model proves that statement
(`let_int_arith_tagged`), and it is used as it is. They are A COROLLARY
ABOUT TERMS OF THE MODEL. They are not about the image of the arguments
that `simplify` was given, and not about the `Let` that the compiler
builds. They cross with types, typing environments and the prover by the
fourth way of the bridge (the section after "The bridge: three ways").

| theorem | statement | says |
|---|---|---|
| `term_invalid_right_known` | `term_invalid_right_known_statement` | 1. In the case of `simplify_invalid_is_sound` (the right argument has known numbers, the left is not known): if the ported `simplify` returns an Invalid result, the model's `Let` of the operation on two simples of the model is equivalent to `Invalid` under `tenv` (`model_let_is_invalid tenv op arg1_m arg2_m`) |
| `term_invalid_left_prover` | `term_invalid_left_prover_statement` | 2. Where the prover of the left argument answers `Invalid`: on every run of `simplify` that returns, WHATEVER IT RETURNS, the same conclusion |
| `term_invalid_right_prover` | `term_invalid_right_prover_statement` | 3. The same, where the prover of the right argument answers `Invalid` |
| `answers_invalid_left_prover` | `answers_invalid_left_prover_statement` | 4. THE OTHER HALF, ABOUT THE PORT ALONE: in the case of 2, if `simplify` returns, its result is Invalid. No reading and nothing of the model |
| `answers_invalid_right_prover` | `answers_invalid_right_prover_statement` | 5. The same, in the case of 3 |
| `ported_create_invalid_holds` | `ported_create_invalid_holds_statement` | 6. The port's text of `Simplify_primitive_result.create_invalid` makes an Invalid result |

THE MODEL'S CONCLUSION is written once: `model_let_is_invalid tenv op
arg1_m arg2_m` says that for every `x`, `declared` and `body`,

    expr_equivalent_under tenv
      (Let x declared
         (Prim (Binary (Int_arith Standard_tagged_immediate
                          (int_arith_op_of_port op)))
            [arg1_m; arg2_m]) body)
      Invalid

with the model's own `expr_equivalent_under`, `Let`, `Prim` and
`Invalid`, and the port's operation read as the model's.

THE PROVER'S CONTRACT has two clauses, each a named proposition and
each about the declared entry that the ported code calls
(`Number_adjuncts.For_tagged_immediates.unboxed_prover` of `decl/`;
`prover_lhs` and `prover_rhs` of the port are both that entry), on a
typing environment and a type that read as `tenv` and `ty_m`:

- `known_result_covers n value nums known`: if it returns `Known_result
  nums`, every number that is possible in the model
  (`possible_tagged_immediate tenv ty_m i`) is `value c` for a `c` of
  `known`;
- `invalid_has_none n`: if it returns `Invalid`, no number is possible
  in the model.

Nothing is asked of `Need_meet`. The direction: on what reads, the
model's prover knows at least what the compiler's knows. The first
clause is for THE set `nums` and THE list `known` of the statement, the
same that the rule of the fold and the theorem about `simplify` have:
no second list is chosen for the prover. Each clause is said for all
inputs that read, so it is more than one statement uses; it is not the
weakest premise that would do.

HOW 1 IS PROVED, and why it is not a circle. On a run of `simplify`
that returns an Invalid result, `simplify_invalid_is_sound` gives: no
result for every `c` of `known` and every left number in range. Each
right number that is possible in the model is `value c` for a `c` of the
same `known` (the clause, on the prover's call of that run). Each left
number that is possible is in range (the definition of
`possible_tagged_immediate`). That is the model's premise `results (fun
_ _ r => r = None)`, and the model's theorem gives the conclusion.
Nothing of the model's premise or conclusion is taken under the name of
a contract. In 2 and 3 the clause leaves no possible number on one
side, and the model's premise holds of nothing. No premise says that a
prover returns: the proofs take its return from the run of `simplify`
that returns.

THE TWO HALVES, where a prover answers `Invalid`. The model's Spec says
of Simplify that the term is `Invalid` where either prover answers that
the type has no tagged immediate. 4 and 5 say that the ported
`simplify`, if it returns, answers Invalid there. 2 and 3 say that the
model's `Let` is equivalent to `Invalid` there. THEY ARE TWO THEOREMS
WITH DIFFERENT PREMISES: 4 and 5 have a claim on the declared
`Simplify_primitive_result.create_invalid` and no reading; 2 and 3 have
the reading, a clause of the prover's contract and the model's premises,
and no claim on `create_invalid`. No statement has both conclusions. 2
and 3 have no premise that the result is Invalid: the proofs do not
need one, and the same sentences with that premise follow at once. 1
has it, because its proof uses it.

THE PREMISES, by kind. "In" says which of the six statements has the
premise.

| kind | name | in | what it is |
|---|---|---|---|
| THE READER CHOOSES | `numbering`, `env_reads`, `type_reads`, `n` | 1, 2, 3 | the reading: a type of numberings of the names, and for each numbering what a typing environment and a type of the compiler read as in the model. Nothing is assumed of them |
| THE READER CHOOSES | `machine_width`, `value`, `compatible`, `nums`, `known` | 1 | as in the section before. The clause of the prover has the same `value`, `nums` and `known` |
| THE READER CHOOSES | `tenv`, `ty1_m`, `ty2_m`, `arg1_m`, `arg2_m` | 1, 2, 3 | a typing environment, two types and two simples OF THE MODEL |
| A CONDITION ON WHAT THE READER GIVES | `env_reads n te tenv`, `type_reads n arg1_ty ty1_m`, `type_reads n arg2_ty ty2_m` | 1, 2, 3 | the typing environment that `simplify` reads and the two types that it is given are related to the model's at ONE `n`. THE PROOFS DO NOT USE THE READING OF THE OTHER TYPE (in 1 and 3 the left, in 2 the right); it is kept so that each statement is about the two types that read |
| A CONDITION ON WHAT THE READER GIVES | every number of `known` is compatible | 1 | as in the section before |
| A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED | the four contracts of the table, `fold_visits .. nums known`, `create_is_not_invalid` | 1 | those of the theorem about `simplify` (the section before) |
| A CLAIM ABOUT THE COMPILER'S TYPES LIBRARY THAT IS NOT PROVED | `known_result_covers n value nums known` | 1 | the first clause of the prover's contract |
| A CLAIM ABOUT THE COMPILER'S TYPES LIBRARY THAT IS NOT PROVED | `invalid_has_none n` | 2, 3 | the second clause |
| A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED | `create_invalid_is_invalid` | 4, 5 | the declared `Simplify_primitive_result.create_invalid`, if it returns, returns an Invalid result. The port's text of the function has the claim (6); that does not prove it of the declared function, which is the one that `simplify` calls |
| WHAT SELECTS THE CASE | five premises under THE CASE | 1 | those of the theorem about `simplify`: what `DA.denv`, `DE.typing_env`, the two provers (`Need_meet`; `Known_result nums`) and `DE.machine_width` return, if they return |
| WHAT SELECTS THE CASE | three premises under THE CASE | 2, 3, 4, 5 | what `DA.denv`, `DE.typing_env` and one prover (`Invalid`) return, if they return. Nothing is asked of the other prover |
| A PREMISE OF THE MODEL | `argument_type tenv arg1_m ty1_m`, `argument_type tenv arg2_m ty2_m` | 1, 2, 3 | the model's own predicate: the type is what the model's `simplify_simple` answers for the simple at the normal name mode |
| A PREMISE OF THE MODEL | `well_formed_input tenv ty1_m`, `well_formed_input tenv ty2_m` | 1, 2, 3 | the model's own predicate: the type AND EVERY TYPE OF THE ENVIRONMENT are well formed |
| INSIDE THE CONCLUSION | strict satisfaction (`env_satisfies_strictly`, in `expr_equivalent_under`) | 1, 2, 3 | the conclusion is for every state of the MODEL's machine that satisfies `tenv` strictly. It is not about the state of the port's monad |

Nothing here shows that the caller of `simplify` gives arguments that
have the model's two premises, nor that the environments of Simplify
have them.

WHAT KIND OF EVIDENCE EACH CLAIM HAS.

| claim | evidence |
|---|---|
| the four contracts of the table | they have a model (`contracts_have_a_model`), so they are no contradiction. That does not show them true of the compiler |
| `fold_visits .. nums known` | none |
| `create_is_not_invalid`, `create_invalid_is_invalid` | PROVED OF THE PORTED TEXT of each function (`ported_create_is_not_invalid`, `ported_create_invalid_holds`). That does not discharge the claim on the declared function |
| the two clauses of the prover's contract | COMPARED BY THE MODEL'S TESTS, FOR THE CONCRETE READING THAT THE TESTS USE AND ON WHAT THEY RAN: not for any relations, readings of numbers or lists that a reader may give. The paragraphs below say who has confirmed what, what the tests use, what is compared, how much, and what the comparison is not |
| `well_formed_input` (a premise of the model) | CHECKED TYPE BY TYPE BY A TEST OF THE MODEL, NOT COMPARED; NO ENVIRONMENT OF THE MODEL IS TESTED. As the owner of the model's tests words it (one count of units is left out here): the model's predicate `type_well_formed` is true of the 3691 converted types of the names of the reported snapshots of the units of the list of `types_of_compilations.ml` that Simplify simplifies; the count is in the expected file of that test, `types_of_compilations.expected`. The compiler has no such test to agree with. The test does not evaluate `types_well_formed` of any environment, nor `type_well_formed` of the type that a prover is asked: it is evidence for one ingredient of the premise, on snapshots, and not for the premise. The head of the Spec file has the owner's sentence |
| `argument_type` (a premise of the model) | none here |

WHO HAS CONFIRMED WHAT of the evidence of the prover's contract. THE
OWNER OF THE MODEL'S TESTS read an earlier form of what is said here of
the tests, and corrected it: what is said of them below is from its
answer. THE OWNER OF THE MODEL'S TYPING ENVIRONMENT read, in the
compiler, that the declared entry is the types library's
`meet_equals_tagged_immediates` (`number_adjuncts.ml`), and read the
functions of that prover in `provers.ml` beside the model's
(`types/provers/FlambdaProvers.v`): the same cases, in the same order,
with the same answers, but for the differences that the head of the
model's file lists and for one fold that runs in another order on the
two sides (that the answer does not depend on that order is its
reasoning, and not a theorem). It did not read what those functions call
outside `provers.ml`, the expansion of a head among them. THE OWNER OF
THE MODEL'S PROVERS HAS NOT CONFIRMED WHAT IS SAID HERE OF THEM.

THE TESTS (`middle_end/flambda2/tests/semantics/types/`). WHAT THEY USE,
each trusted and not verified (`rocq/TRUST-LEDGER.md`, at the root of
the repository, has the list):

- the converter of types (`type_converter.ml`), the numbering of names
  (`model_names.ml`), the numbers (`model_numbers.ml`);
- the normal form of a type and of a set, by which two answers are found
  the same (`model_type.ml`); the conversion of answers
  (`prover_answers.ml`);
- the table of the provers (`prover_table.ml`): that an entry calls the
  function of the compiler that it names and the model's with the same
  arguments, and its guard, which decides what a stop is. That a caught
  stop comes from the compiler's function is trusted;
- the replay and its gate (`provers_of_compilations.ml`), as the reading
  of an ENVIRONMENT;
- Rocq's extraction: the model's side that runs is the OCaml that is
  extracted from the model, not the Rocq term.

WHAT IS COMPARED, for this prover. Two answers are the same when they
have the same constructor and, for `Known_result`, the same numbers as
sets; a caught stop of the compiler and `None` of the model are the same
answer. That is a stronger sentence than the clauses. NO RECORDED RUN
HAS SEEN A STOP OF THIS PROVER, NOR `None` OF THE MODEL'S: both answered
on every input.

- `provers_of_compilations.ml` compares on environments that Simplify
  computed for listed units, replayed. THREE answers are compared: in
  Simplify's environment, in the compiler's own replay of it, and in the
  model's replay.
- `provers_difftest.ml` compares on generated environments. THERE THE
  CONVERTER RUNS THE OTHER WAY: the type is generated as a type of the
  model, and the compiler's is made from it. The two differences that
  that test records are not of this prover.
- With the kind checks off, which is the setting of every run that asks
  this prover, the compiler answers `Invalid` for a type that is not of
  kind value. So an `Invalid` that was compared is not always of a
  variant.

HOW MUCH. The README of the tests (`provers_of_compilations.README.md`)
has totals of its runs for all the provers together. The share of this
prover in those runs is in no committed file, nor is how many of its
answers there were `Known_result` or `Invalid`, which are the only
answers of which the clauses say something. The expected files of the
two tests have counts for this prover, by kind of answer, on what is run
again with the tests: a shorter list of units, and the generated cases.

WHAT THE COMPARISON IS NOT.

- The replayed environments are SNAPSHOTS that Simplify reports at the
  start of a continuation handler that it simplifies and at the end of a
  unit: not a point where Simplify called a prover.
- THE QUESTIONS ARE ABOUT THE NAMES OF A SNAPSHOT. For each name they
  are the type that Simplify would give a prover for that name as an
  argument (the alias of its canonical simple, which may be a constant),
  the alias of the name, and the type that the environment stores for
  it. No question is one that Simplify asked, and none is at the place
  of a call. An argument that is written as a constant in the term is
  not asked.
- THE READING OF AN ENVIRONMENT IS A PROCEDURE WITH A CHECK, not a
  function. The environment is made again in the model by the model's
  own functions, and it counts as the reading only if a finite gate lets
  it in (the machine width; six readers of an environment, asked of
  every name; whether it is bottom). So a statement that means that
  reading by `env_reads` is about environments that the gate lets in. An
  environment can be lost whole, for a type with no reading among other
  reasons.
- NO TEST OF THESE EVALUATES A PREDICATE OF A SPEC FILE. The evidence is
  about the answers of the model's prover, from which
  `possible_tagged_immediate` is defined; it is not about that
  predicate.
- THE UNITS OF THE REPLAY ARE TEXTS OF FLAMBDA (`.fl` files). None comes
  through the front end of the compiler, and there is no `.cmx` file of
  another unit.
- The comparison does not show `argument_type`, `well_formed_input` or
  strict satisfaction, nor that the compiler's answer is right.
- The snapshots come through a hook of the compiler that is not
  confirmed (the model's decision D33).

WHAT THEY DO NOT SAY. The head of the Spec file has each of these in
full.

- FIRST: NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH
  POISON EXEMPT. The model's conclusion is about the states that satisfy
  `tenv` STRICTLY. The model says that after the unboxing of variants
  the environments that Simplify builds are satisfied only with poison
  exempt, and that its statements do not apply there (the head of
  `simplify/FlambdaSimplifyPrimitivesSpec.v`, decision D26; the Spec
  file quotes it). Strict is not free of poison: a name may hold poison
  where its type has it. This is a limit of the model's theorem; it is
  not to be lost at the crossing.
- A COROLLARY ABOUT TERMS OF THE MODEL. `arg1_m` and `arg2_m` are ANY
  two simples of the model that have the two model types in `tenv`.
  Nothing says that they are readings of the arguments that `simplify`
  was given: no reading of a `Simple.t` is here, and none is needed.
  That is not a theorem that the port's answer does not depend on its
  arguments. Nothing says that the `Let` is a reading of the term that
  the compiler had, nor of the one that it builds.
- FOUR THINGS, KEPT APART (of 1, 2 and 3). The conditional theorem, for
  the relations that are given: yes. That related inputs exist: not
  shown; with relations that relate nothing, each says nothing. That the
  other premises hold together with calls that return: not shown. That
  the relations are the converter and the replay of the model's tests:
  not shown; Rocq does not have them.
- `well_formed_input` asks more of a type than the compiler checks, and
  Simplify makes no such test (the model's decision D32).
- IN 1, NOT THAT `simplify` RETURNS AN Invalid RESULT: 1 says what holds
  if it does. In the two other cases 4 and 5 say it, under a claim that
  is not a theorem.
- NOT THE OTHER CASES: both arguments have known numbers; the step with
  the left argument known. Nothing of the answers with a term, nor of
  the type that the result variable gets.
- The model is of the 64-bit target only; that `Div` and `Mod` have no
  result on a zero divisor is the model's choice (D14); each statement
  is of the form `if_returns`, and says nothing of a run that raises or
  is out of fuel, nor of the compiler's state.

WHAT `Print Assumptions` SHOWS of these six today, AND WHAT IT DOES NOT.
Of 1 to 5: 99 names, the same 99 as of the theorem about `simplify`. Of
6: 33, which are among them. ALL ARE PARAMETERS of `decl/`, of the kit
and of the ported file, as in the section before. NO NAME OF THE MODEL
IS IN THE LISTS: the model's theorem that 1, 2 and 3 use adds nothing
to them. WHAT A LIST DOES NOT SHOW: the premises of the statement (the
contracts, the clauses, the cases, the reading, the model's premises);
that 1, 2 and 3 are about the model's definitions, which the model's
files give as to be reviewed against the compiler; and that they stand
on three choices of the model that are marked for the human: D14 (no
result on a zero divisor), D26 (strict satisfaction, and poison), D32
(what is asked of a well-formed type).

## The model's term where the port's table answers The_other_side

`FlambdaPortIntArithOtherSideSpec.v` and
`FlambdaPortIntArithOtherSideProofs.v`. Two theorems about THE PORT'S
TABLE AND THE PROVER'S CLAUSE that end with a conclusion of the model
about terms: the second and the third conclusions of
`let_int_arith_tagged_statement`
(`simplify/FlambdaSimplifyArithSpec.v`). The model proves that statement
(`let_int_arith_tagged`), and it is used as it is. THEY SAY NOTHING OF
WHAT `simplify` RETURNS: a run of `simplify` that returns is in them for
one thing only. It shows that the calls of `simplify` before its fold
returned (among them `DA.denv`, `DE.typing_env`, the two provers and
`DE.machine_width`, of which the case has a premise) and that the fold
returned. IT DOES NOT SHOW THAT THE TABLE WAS CALLED ON A KNOWN NUMBER,
nor that such a call returned: what is known of the table comes through
the invariant of the fold (HOW IT IS PROVED, below), and not from a
trace of calls. The result of the run is not looked at. THE CONCLUSION
IS A REFINEMENT, ONE WAY
(`expr_refines_under`, the `Let` of the primitive as the source and the
`Let` of the argument as the target): not an equivalence, as the fourth
conclusion is, and not an equality of two terms. The two definitions of
the Spec file are named `model_let_is_its_first_argument` and
`model_let_is_its_second_argument`: in those names the word IS stands
for that refinement, and for no more. They are A COROLLARY ABOUT TERMS
OF THE MODEL, for any two simples of the model that have the two model
types.

| theorem | statement | says |
|---|---|---|
| `term_other_side_right_known` | `term_other_side_right_known_statement` | 1. The right argument has known numbers, the left is not known, and each call of `op_lhs_unknown` on a number of `known`, if it returns, returns `The_other_side`: on every run of `simplify` that returns, WHATEVER IT RETURNS, the model's `Let` of the operation on two simples of the model refines the `Let` of the FIRST of them under `tenv` (`model_let_is_its_first_argument tenv op arg1_m arg2_m`): the model's third conclusion |
| `term_other_side_left_known` | `term_other_side_left_known_statement` | 2. The mirror: the left argument has known numbers, the table is `op_rhs_unknown`, and the `Let` refines the `Let` of the SECOND simple (`model_let_is_its_second_argument`): the model's second conclusion |

THE CASE. One argument has known numbers, the other is not known, and
each call of the table on a known number, if it returns, returns
`The_other_side`. The last is a premise, for each number of `known`,
every state and every fuel. It is of the kind of the five premises of
the case of `simplify_invalid_is_sound`, which are here too. IT IS AN
ASSUMPTION, about a function of the port's own text and not about a
declared function of the compiler. It is not the model's premise under
another name: it names an answer of the table, and what that answer
means for the numbers is the theorem `op_lhs_unknown_sound` (or
`op_rhs_unknown_sound`), under the four contracts.

WHAT THAT PREMISE DOES NOT GIVE. It holds of a call that never returns,
whatever the table is, and it asks nothing if `known` is empty. So it
may hold where no call of the table gave an answer, and nothing here
shows an instance in which one did. No statement says for which
operations and numbers the table answers so. A reader finds the lines in
the port's text (`../Simplify_binary_primitive.v`): with the right
argument known, `Add` and 0, `Sub` and 0, `Mul` and 1, `Div` and 1,
`And` and -1, `Or` and 0, `Xor` and 0; with the left argument known,
`Add` and 0, `Mul` and 1, `And` and -1, `Or` and 0, `Xor` and 0. No
theorem here says which inputs of `simplify` are in the case, nor gives
inputs for which the premises hold together with a run that returns.

WHY THE CASE IS NOT SAID BY WHAT `simplify` RETURNS. From the shape of
the result alone, under the contracts that this folder has, the model's
premise does not follow. `simplify` returns a term that is a `Simple` on
two paths: where the possible results are the one element that is the
other argument, and where every known number gives one and the same
number. On the second path no contract here says that the `Simple` is
not the other argument, and what that path gives is the premise of the
model's FIRST conclusion. This is not said to be impossible with
stronger claims about the makers of a term and about the constants: none
is made here.

HOW IT IS PROVED, and why it is not a circle. THE PROPERTY OF A KNOWN
NUMBER `c`: for every `j` in range, the model's operation on `j` and
`value c` is `Some j` (in 2: on `value c` and `j`). The port gives the
declared fold of the set of known numbers a function that asks the table
about the number that it is given. On a run of `simplify` that returns,
that fold returned. The rule of the fold is about a fold that RETURNS:
an invariant that every step keeps holds of what it returns, for the
numbers of `known` in some order. The invariant here: what the fold has
so far is a set of possible results, and every number of the list so far
has the property. A step keeps it: if its call of the table returns, the
answer is `The_other_side` (the case) and is sound (the theorem about
the table, under the four contracts), and that is the property for its
number. Nothing is asked of the set that a step returns. So on that run
every number of `known` has the property. THE RULE DOES NOT SAY THAT THE
STEP WAS CALLED ON EACH NUMBER, nor that a call returned. Each number
that is possible in the model on the known side is `value c` for a `c`
of the same `known` (the clause of the prover, on the prover's call of
that run). Each number that is possible on the other side is in range.
So, on every two numbers that are possible, the operation gives the
number of the other side: that is more than the model's premise asks,
which also allows no result. The model's theorem gives the conclusion.
NO CLAIM ABOUT A MAKER OF A RESULT IS USED: not `create_is_not_invalid`,
which the theorem about `simplify` has.

WHAT THE MODEL'S PREMISE IS OVER. The numbers that THE MODEL'S PROVER
LEAVES POSSIBLE for the two model types (`possible_tagged_immediate`).
It is not over the values that a type holds: that the values of an
argument are among those numbers is inside the model's proof, and
nothing here needs it.

THE PREMISES, by kind. Both statements have each of them.

| kind | name | what it is |
|---|---|---|
| THE READER CHOOSES | `numbering`, `env_reads`, `type_reads`, `n` | the reading, as in the section before. Nothing is assumed of it |
| THE READER CHOOSES | `machine_width`, `value`, `compatible`, `nums`, `known` | as in the section "Where the ported Simplify answers Invalid". The clause of the prover has the same `value`, `nums` and `known` |
| THE READER CHOOSES | `tenv`, `ty1_m`, `ty2_m`, `arg1_m`, `arg2_m` | a typing environment, two types and ANY two simples OF THE MODEL that have the two types. Nothing ties the two simples to the arguments that `simplify` was given |
| A CONDITION ON WHAT THE READER GIVES | `env_reads n te tenv`, `type_reads n arg1_ty ty1_m`, `type_reads n arg2_ty ty2_m` | the typing environment that `simplify` reads and the two types that it is given are related to the model's at ONE `n`. THE PROOFS DO NOT USE THE READING OF THE OTHER TYPE (in 1 the left, in 2 the right); it is kept so that each statement is about the two types that read |
| A CONDITION ON WHAT THE READER GIVES | every number of `known` is compatible | as in the sections before |
| A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED | the four contracts of the table, `fold_visits .. nums known` | those of the sections before. NO NEW CLAIM ABOUT THE COMPILER IS IN THESE TWO STATEMENTS, and `create_is_not_invalid` is not in them. THAT DOES NOT MEAN THAT NOTHING IS ASSUMED: every row of this table is in each statement |
| A CLAIM ABOUT THE COMPILER'S TYPES LIBRARY THAT IS NOT PROVED | `known_result_covers n value nums known` | the first clause of the prover's contract, of the section before; in 2 it is used on the prover of the LEFT argument, which is the same declared entry |
| WHAT SELECTS THE CASE | six premises under THE CASE | what `DA.denv`, `DE.typing_env`, the two provers and `DE.machine_width` return, if they return; and, NEW HERE, that the table's call returns `The_other_side` for every number of `known`, if it returns. Each is for every state and every fuel, and holds of a call that never returns |
| A PREMISE OF THE MODEL | `argument_type tenv arg1_m ty1_m`, `argument_type tenv arg2_m ty2_m` | the model's own predicate, as in the section before |
| A PREMISE OF THE MODEL | `types_well_formed tenv` | the model's own predicate (`types/env/FlambdaTypingEnvInvariantSpec.v`): the model's test `type_well_formed` is true of the type of each name that the environment has. ONE premise where the section before has `well_formed_input` twice. THE SAME IS ASKED OF THE MODEL'S INPUTS (below this table) |
| INSIDE THE CONCLUSION | strict satisfaction (`env_satisfies_strictly`, in `expr_refines_under`) | the conclusion is for every state of the MODEL's machine that satisfies `tenv` strictly. It is not about the state of the port's monad |

WHY `types_well_formed tenv` AND NOT `well_formed_input`. The model's
theorem asks `well_formed_input tenv ty_m` for each of the two types:
`types_well_formed tenv` and `type_well_formed ty_m`. The second half is
not a premise here, because it follows from `argument_type`. WHERE IT
COMES FROM, two results of the model. A lemma of a Proofs file of the
model, `type_simple_in_term_alias` of
`simplify/FlambdaSimplifyProjectionsProofs.v`: a type that has
`argument_type` is the alias type of a simple. THAT LEMMA HAS NO
STATEMENT IN A SPEC FILE OF THE MODEL. The proofs of this folder name
it. No statement names it: the model's premises are written with
`argument_type` and `types_well_formed`, which are definitions of Spec
files of the model. And the model's theorem `alias_type_of_well_formed`
(its statement is in `types/grammar/FlambdaTypeWellFormedSpec.v`): an
alias type is well formed.

THESE STATEMENTS ASK THE SAME OF THE MODEL'S INPUTS as those of the
section before, in ONE premise where that section has
`well_formed_input` twice. Fewer premises are written, and the fact for
each of the two types is proved. Under the two premises `argument_type`
the two forms are equivalent: this is not a stronger result, and nothing
that the model asks of a well-formed type is taken away.

WHAT STAYS. `types_well_formed tenv` is about every type of the
environment. It is the half of which the model says that the premise
asks more of a type than the compiler checks (the model's decision D32)
and that Simplify makes no such test. WHAT EVIDENCE IT HAS: the row of
`well_formed_input` in the table of the section before says it, in the
words of the owner of the model's tests: a test runs `type_well_formed`
type by type on snapshots and makes no environment of the model. It is
evidence for one ingredient of this premise, and not for the premise.
Nothing here shows that the caller of `simplify` gives arguments that
have `argument_type`, nor that the environments of Simplify have
`types_well_formed`.

WHAT THEY DO NOT SAY. The head of the Spec file has each of these in
full.

- FIRST: NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH
  POISON EXEMPT, as in the section before (the model's decision D26).
  Strict is not free of poison. It is a limit of the model's theorem; it
  is not to be lost at the crossing.
- NOT WHAT `simplify` RETURNS: not that it answers the other argument,
  and not that it answers anything. Nothing of the kind of the result,
  of a simple in it, of the type of the result variable, of the `dacc`
  that comes back.
- A COROLLARY ABOUT TERMS OF THE MODEL: not about the image of the
  arguments that `simplify` was given, and not about the `Let` that the
  compiler builds. `arg1_m` and `arg2_m` are ANY two simples of the
  model that have the two model types; they are not said to be readings
  of the arguments of `simplify`. That matters more here than in the
  section before, because the target of the refinement NAMES one of the
  two simples.
- FOUR THINGS, KEPT APART. The conditional theorem, for the relations
  that are given: yes. That related inputs exist: not shown. That the
  other premises hold together with calls that return: not shown. That
  the relations are the converter and the replay of the model's tests:
  not shown; Rocq does not have them.
- NOT WHICH RUNS TAKE THE CASE, and not the other answers of the table:
  the number, the negation and the bitwise complement of the other side.
  NOT THE WIDER CASE in which some known numbers have the answer
  `The_other_side` and the others `Invalid`: the head of the model's
  Spec has that case in one sentence, and it is not stated here. It
  would bring in the zero divisor (the model's choice D14); in the list
  above no line with `The_other_side` has a zero divisor.
- `types_well_formed tenv` asks of every type of the environment more
  than the compiler checks, and Simplify makes no such test (the model's
  decision D32).
- NOT THAT THE MODEL IS THE COMPILER. The two statements are about the
  model's definitions, which the model's files give as to be reviewed
  against the compiler. They stand on choices of the model that are
  marked for the human: D26 (strict satisfaction, and poison) and D32
  (what is asked of a well-formed type), and D14 in the model's
  operation as it is.
- The model is of the 64-bit target only; each statement is of the form
  `if_returns`, and says nothing of a run that raises or is out of fuel,
  nor of the compiler's state. That the extracted OCaml does what the
  Rocq text of the port says is not proved here.

WHAT `Print Assumptions` SHOWS of these two today, AND WHAT IT DOES NOT.
Of each: 99 names, the same 99 as of the theorem about `simplify`
(`simplify_invalid_is_sound`). ALL ARE PARAMETERS of `decl/`, of the kit
and of the ported file, as in the two sections before. NO NAME OF THE
MODEL IS IN THE LISTS: the model's theorem `let_int_arith_tagged`, the
model's lemma `type_simple_in_term_alias` and the model's theorem
`alias_type_of_well_formed`, which the proofs use, add nothing to them.
WHAT A LIST DOES NOT SHOW: the premises of the statement (the contracts,
the clause, the case with its premise on the answer of the table, the
reading, the model's premises); that the two are about the model's
definitions, which the model's files give as to be reviewed against the
compiler; and that they stand on choices of the model that are marked
for the human: D26 (strict satisfaction, and poison) and D32 (what is
asked of a well-formed type), and D14 in the model's operation as it is.

## What the ported Simplify returns where its table answers The_other_side

`FlambdaPortIntArithOtherSideResultSpec.v` and
`FlambdaPortIntArithOtherSideResultProofs.v`. The section before this
one says nothing of what `simplify` returns. These seven theorems say
it, in a narrower case and under four new claims: where one argument has
ONE known number, the other is not known, and the call of the port's
table on that number, if it returns, returns `The_other_side`,
`simplify`, if it returns, returns a result that is THE TERM OF THE
OTHER ARGUMENT. The first five are about the port alone: nothing of the
model and no reading is in them. The last two have that answer TOGETHER
WITH the model's refinement of the section before, on one run.

| theorem | statement | says |
|---|---|---|
| `check_of_one_simple` | `check_of_one_simple_statement` | 1. THE KERNEL. Under the four claims: the port's `simplify_check_possible_results` at the tagged immediates, on the set of the one element `Simple s`, if it returns, returns a result that is the term of `s`. For any function in the place of `result_invalid`: the path does not call it |
| `gives_other_side_right_known` | `gives_other_side_right_known_statement` | 2. Under the four claims and the rule of the fold for the list of ONE number `c`: where the prover of the left argument does not know, the prover of the right answers the set `nums`, and the call of `op_lhs_unknown` on `c`, if it returns, returns `The_other_side`: if `simplify` returns, its result is the term of `arg1` |
| `gives_other_side_left_known` | `gives_other_side_left_known_statement` | 3. The mirror: the left argument has the one known number, the table is `op_rhs_unknown`, and the result is the term of `arg2` |
| `ported_create_keeps` | `ported_create_keeps_statement` | 4. The port's text of `Simplify_primitive_result.create`, for every property `R` of a record. IT HAS A PREMISE OF ITS OWN: for every machine width, what the DECLARED `Simplified_named.create` returns of the named, if it returns, has `R`. Then the port's text, if it returns, returns `Simplified` of a record whose `simplified_named` is `Ok` of a record that has `R`. Not a theorem about a maker with no condition: the port's text keeps what the declared maker makes. None of the four new claims is a premise of it |
| `ported_named_of_simple` | `ported_named_of_simple_statement` | 5. The port's text of `Simplified_named.create`: of the named `Simple s`, if it returns, it returns a record whose `named` is `Simple s`. No premise, and none of the four new claims. It is about ANOTHER CARRIER than the premise of 4 (the ported `Simplified_named.create` and the record of its own file, where that premise is about the declared function and the declared record), and it does not discharge that premise |
| `both_other_side_right_known` | `both_other_side_right_known_statement` | 6. BOTH TOGETHER. Under the premises of 2 and those of `term_other_side_right_known` at the list of the one number `c`, and for EVERY two simples `arg1_m` and `arg2_m` of the model that a relation that the reader gives (`simple_reads`) relates to `arg1` and `arg2`: if `simplify` returns `r`, then `r` is the term of `arg1`, AND the model's `Let` of the operation on `arg1_m` and `arg2_m` refines the `Let` of `Simple arg1_m` under `tenv`, where `arg1_m` reads `arg1` and `arg2_m` reads `arg2` |
| `both_other_side_left_known` | `both_other_side_left_known_statement` | 7. The mirror, with the term of `arg2` and the `Let` of `Simple arg2_m` |

A RESULT THAT IS THE TERM OF A SIMPLE (`is_simple_result s r`) IS
DEFINED, not chosen by the reader: `r` is `Simplified` of a record whose
`simplified_named` is `Ok` of a record whose `named` is `Simple s`, BY
EQUALITY in the compiler's type `Simple.t`, on the constructors of
`decl/`. An Invalid result is not such a term, and a `Rewritten` one is
not. The definition says nothing of the other fields of the two records
(`try_reify`, the `dacc` that comes back, the cost, the free names).

THE PATH, and why there are four claims. On the set of the one element
`Simple s` the port's `simplify_check_possible_results` calls, among
others, the declared `List.filter_map` (to keep the elements that are
numbers) and the declared `List.length` (of the set and of what the
filter returned), and compares the two lengths. IF THEY WERE EQUAL the
port would take another way: a set of numbers made by a declared
function, and a term that may be a constant. So the path turns on what
the two list functions return. At its end the term is made by the
declared `Named.create_simple` and the declared `SPR.create`. The head
of the Spec file has the path call by call.

THE FOUR NEW CLAIMS, each a named proposition and a premise of 1, 2, 3,
6 and 7, and none a theorem. 4 and 5 have none of the four. WHAT EACH
SAYS, WHAT KIND OF EVIDENCE IT HAS, AND ITS BOUND.

| claim | says | about | evidence | bound |
|---|---|---|---|---|
| `create_simple_is_simple` | the declared `Named.create_simple s`, if it returns, returns the named `Simple s` | the compiler | READ: `middle_end/flambda2/terms/flambda.ml`, in its module `Named`, has the function as one line that applies the constructor `Simple` to its argument (line 1398 of that file, as this tree has it) | a reading of that line; no tool compares |
| `create_of_simple_is_simple` | the declared `SPR.create` of the named `Simple s`, if it returns, returns a result that is the term of `s`. Nothing is said of it on another named | the compiler | TWO CONDITIONAL FACTS ABOUT TWO COMPONENTS, theorems 4 and 5: 4 is about the port's text of `create` and has a premise of its own, on the DECLARED `Simplified_named.create`; 5 is about another carrier, the port's text of `Simplified_named.create` | THE TWO DO NOT MAKE THE CLAIM, AND IT IS NOT PROVED OF A COMPOSED TEXT: 5 does not discharge the premise of 4, because the port's text of `create` is over a record of its own and calls the DECLARED `Simplified_named.create`, and the port's text of that function is over a type and a record of its own; and nothing says that a declared function is its ported text |
| `filter_map_of_none` | the declared `List.filter_map`, with a function that IS `ret None` on every element of the list, returns the empty list if it returns. Nothing is said of it with another function. A restricted form that is enough here: the premise on the function is an equality with `ret None`, which asks more of the function than that each call, if it returns, returns `None` | the standard library of OCaml | READ, WITH A BOUND: the text of the function in THIS TREE's `stdlib/list.ml` (its lines 283 to 288). AND IT FOLLOWS FROM A CONTRACT OF THE PORT: the theorem `filter_map_claim_follows` (the section "Two claims about OCaml's List follow from two contracts of the port") | `decl/List.v` declares the names from the compiled interface of the standard library of THE OCAML THAT BUILT THE COMPILER, and not from this tree's `stdlib/` (the head of that file; `../PROVENANCE.md`, last section). The text of the library that a given build links was not read |
| `length_is_length` | the declared `List.length`, if it returns, returns the length of the list | the standard library of OCaml | READ, WITH THE SAME BOUND: lines 25 to 29 of the same file. AND IT FOLLOWS FROM A CONTRACT OF THE PORT: the theorem `length_claim_follows` (the same section) | the same |

ONE KNOWN NUMBER, AND WHY. In 2, 3, 6 and 7 the rule of the fold is
given for the list of the one number `c`. WHAT THE PORT'S `add`
COMPUTES: on the EMPTY set, `add` of `Simple other_side` is the set of
that one element, and it calls nothing: no comparison. On a set that has
`Simple other_side` already, `add` of it would compare the element with
itself by the DECLARED `Simple.compare`; if that did not return 0 the
set would have two elements. Of a set of two elements the port's text of
the check gives `original_term` to the declared `SPR.create`, and no
contract here says what that maker returns of an arbitrary term. So a
statement for two known numbers that both have the answer
`The_other_side` would need more: a claim that the comparison of a
simple with itself returns 0 would be enough, and it is not stated. WHAT
THE RULE GIVES FOR ONE NUMBER: of a fold that returns, the accumulator
has the invariant for a list that is `c` in some order, which is the
list of `c` itself. It does not say that the set `nums` has one number,
that the step was called once, nor which calls of the table the fold
made. THE INVARIANT OF THE PROOF is for ANY list seen, as the rule asks:
nothing seen, the accumulator is the empty set; one number seen, it is
the set of the one element `Simple other_side`; two or more seen,
nothing is said.

IN 2, 3, 6 AND 7 THE RESULT OF THE RUN IS LOOKED AT. That is the
difference from the section before, where a run that returns is there
only for the calls before the fold and the fold.

THE OTHER PREMISES OF 2 AND 3: the rule of the fold for the list of `c`
(a claim that is not proved, of the section "Where the ported Simplify
answers Invalid"), and the six premises of the case, as in the section
before, the sixth for the one number `c`. Each premise of the case says
what one call returns IF IT RETURNS, for every state and every fuel, and
holds of a call that never returns. NOT A PREMISE OF 1, 2 AND 3: the
four contracts of the table. The premise of the case says what the table
returns; what that answer means for the numbers is not needed to say
what `simplify` returns.

BOTH TOGETHER: WHAT 6 AND 7 SAY, AND WHAT THEY DO NOT. Their premises
are those of 2 (or 3) and those of the theorem of the section before at
the list of the one number `c`: the four contracts of the table, the
clause `known_result_covers` of the prover's contract, that `c` is
compatible, the reading of the typing environment and of the two types,
the model's `argument_type` twice and `types_well_formed tenv`. And
`simple_reads n s s_m`, A THIRD RELATION OF THE READING, between a
`Simple.t` of the compiler and a simple of the model, at the same
numbering: a variable, of which nothing is assumed.

- WHAT A READING OF A SIMPLE WOULD BE. A simple of the model is a
  variable, a symbol or a constant, and it has no coercion. The reading
  that is meant is the function `simple_to_model` of the converter of
  the model's tests
  (`middle_end/flambda2/tests/semantics/types/type_converter.ml`, with
  the numbering of names of `model_names.ml`, in OCaml). What its text
  shows to a reader: a variable or a symbol goes to its number under the
  numbering of names; a constant goes to the model's constant,
  constructor for constructor, and the string of a poison constant is
  dropped; a `Simple.t` with a coercion that is not the identity is
  refused, so UNDER THAT CONVERTER it has no reading. The converter is
  OCaml of the model's tests: trusted, and not verified. Rocq does not
  have it. NOTHING HERE TIES `simple_reads` TO IT. The relation of the
  statements is any relation: no premise keeps it from relating a
  `Simple.t` that has a coercion.
- THE SAME NUMBERING AS THE ENVIRONMENT. By the model's definitions a
  simple has `argument_type` under `tenv` only if the model's
  `mem_simple` at the normal name mode is true of it: of a constant it
  always is; of a variable only if `tenv` binds it with a name mode of
  at least the normal one; of a symbol only if it is among the defined
  symbols of `tenv`. THE NAME MODE THERE IS THE SCOPED ONE
  (`scoped_name_mode` of `types/env/FlambdaBindingTime.v` of the model):
  a variable that `tenv` bound at `Binding_time.earliest_var` or later,
  and before its minimal binding time, is out of scope and counts at
  the mode for types, whatever mode it was bound with. An earlier
  binding time keeps its mode. The model's condition
  `binding_times_in_range` (`types/env/FlambdaTypingEnvInvariantSpec.v`)
  excludes one for every variable of the environment; it is not a
  premise here. The test `mem_simple` is a part of the premise
  `argument_type`: a reading does not give it. So a reading of a simple
  means something only under the same numbering of names as the reading
  of the environment and of the types. The one `n` of the three
  relations records that this is meant, and proves no coherence.
- WHAT IT IS THERE FOR. The theorem of the section before is for ANY two
  simples of the model that have the two model types. 6 is for EVERY two
  simples that the relation relates to the two arguments of `simplify`.
  It is a relation and not a function: it may give an argument no
  simple, or more than one. So 6 has, in one sentence, the term that the
  port returns (`arg1`) and the model's target (the `Let` of a simple
  that reads `arg1`). Each instance of 6 has ONE `arg1_m`, in the source
  and in the target of the refinement.
- THE PROOFS DO NOT USE THE TWO PREMISES `simple_reads`. 6 follows from
  2 and from the theorem of the section before, on one run. Without the
  two premises the statement would be stronger. They say which simples
  of the model it is about, and no more.
- IT IS NOT A THEOREM THAT THE COMPILER'S REWRITING IS RIGHT. Nothing
  ties `simple_reads` to `type_reads` or to the model's `argument_type`:
  that a simple that reads `arg1` has the model type that reads
  `arg1_ty` is a premise, and not a consequence of the reading. The
  `Let` is of the model: nothing says that it is a reading of the term
  that the compiler had, nor of the one that it builds from the result.
  With a relation that relates nothing, 6 says nothing.
- EVERY LIMIT OF THE SECTION BEFORE IS A LIMIT OF 6 AND 7. FIRST:
  NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH POISON
  EXEMPT. The model's conclusion is about the states of the model's
  machine that satisfy `tenv` STRICTLY (the model's decision D26).
  Strict is not free of poison: a name may hold poison where its type
  has it. The Spec file of the section "The model's term where the
  ported Simplify answers Invalid" has this limit with the model's own
  words. THEN: what is asked of the types of the environment
  (`types_well_formed tenv`, the model's decision D32); the 64-bit
  target; the four things that are kept apart. The section before has
  these.

WHAT THEY DO NOT SAY. The head of the Spec file has each of these in
full.

- NOT THAT `simplify` RETURNS, and not which runs take the case.
- NOT THE CONVERSE: 2 and 3 do not say that a result that is the term of
  a simple comes from this case. It does not: `simplify` also returns
  such a term where every known number gives one and the same number.
- NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the `dacc` that
  comes back, of `try_reify`, of the cost or of the free names.
- NOT MORE THAN ONE KNOWN NUMBER, not the other answers of the table,
  and not the case with `Invalid` among the answers.
- NOT THAT A DECLARED FUNCTION IS ITS PORTED TEXT (4 and 5), and not
  that the library that a build links is this tree's text.
- Each statement is of the form `if_returns`: nothing of a run that
  raises or is out of fuel, and nothing of the compiler's state. That
  the extracted OCaml does what the Rocq text of the port says is not
  proved here.

WHAT `Print Assumptions` SHOWS of these seven today, AND WHAT IT DOES
NOT. Of 2, 3, 6 and 7: 99 names each, the same 99 as of the two theorems
of the section before. Of 1: 65 names, each among those 99. Of 4: 39
names, the same 39 as of `ported_create_is_not_invalid`; one of them is
the declared `Simplified_named.create`, which the port's text of
`create` calls and of which the premise of 4 speaks (the target writes
it `SimplifyPort.decl.Simplified_named.create`, and the port's text of
that function `SimplifyPort.Simplified_named.create`: the section "How
it is checked"). Of 5: 42 names. EIGHT OF THEM ARE IN NO LIST OF THE
SECTIONS BEFORE: `Code_size.t`, `Code_size.simple`, `Code_size.prim`,
`Cost_metrics.zero`, `Cost_metrics.from_size`, `Format.formatter`, and
`print` and `free_names` of the module `Named` of `Flambda`. WHERE THEY
COME FROM: the port's text of `Simplified_named.create` names them, in
the arm of `Simple` and in its other arms: the size of the code, the
cost, the free names, and what the two arms that end with a fatal error
print. A list has every name of the text, also of an arm that the
statement is not about. ALL ARE PARAMETERS of `decl/`, of the kit and of
the ported `Simplify_binary_primitive.v`, as in the sections before. NO
NAME OF THE MODEL IS IN THE LISTS: the proofs of 6 and 7 use the
theorems of the section before, and those add nothing. WHAT A LIST DOES
NOT SHOW: the four new claims, which are premises, and every other
premise of a statement; the premise of 4 on the declared maker; and, of
6 and 7, all that the section before says that a list does not show.

## The model's term where the port's table answers Exactly

`FlambdaPortIntArithExactlySpec.v` and
`FlambdaPortIntArithExactlyProofs.v`. Two theorems about THE PORT'S
TABLE AND THE PROVER'S CLAUSE that end with the FIRST conclusion of the
model's `let_int_arith_tagged_statement`: a `Let` of the model refines
the `Let` of a constant. THEY ARE TO THE FIRST CONCLUSION WHAT THE
SECTION "The model's term where the port's table answers The_other_side"
IS TO THE SECOND AND THE THIRD: the same premises but one, and another
conclusion. That section has in full what is short here. THEY SAY
NOTHING OF WHAT `simplify` RETURNS: a run of `simplify` that returns is
in them to show that the calls before its fold returned and that the
fold returned. The result of the run is not looked at.

| theorem | statement | says |
|---|---|---|
| `term_exactly_right_known` | `term_exactly_right_known_statement` | where the prover of the left argument does not know, the prover of the right answers the set `nums`, and each call of `op_lhs_unknown` on a number of `known`, if it returns, returns `Exactly e` for a number `e` with `value e = result`: on every run of `simplify` that returns, whatever it returns, the model's `Let` of the operation on `arg1_m` and `arg2_m` refines the `Let` of `Simple (Const (Tagged_immediate result))` under `tenv` (`model_let_is_the_constant`) |
| `term_exactly_left_known` | `term_exactly_left_known_statement` | the mirror: the left argument has the known numbers, the table is `op_rhs_unknown`, and the conclusion is the same |

THE CONSTANT IS THE MODEL'S, AND NO CONSTANT OF THE COMPILER IS READ.
`result` is an integer of the statement. What ties it to the port is one
equation in the premise of the case, `value e = result`, where `value`
is the reading of a number that the reader gives. The term that the
compiler makes of such a number is in no statement, and nothing says
that it reads as that constant of the model. THE CONCLUSION IS A
REFINEMENT, ONE WAY: the `Let` of the primitive is the source and the
`Let` of the constant the target.

THE CASE, AND ITS NEW PREMISE. One argument has known numbers, the other
is not known, AND EACH CALL OF THE TABLE ON A NUMBER OF `known`, IF IT
RETURNS, RETURNS `Exactly e` FOR A NUMBER `e` WITH `value e = result`.
The last is a premise, for every state and every fuel, in the place of
the sixth premise of the section named above; the five others are here
too. It is an assumption about a function of the port's own text, and it
names the reader's reading of a number. ONE `result` FOR ALL THE NUMBERS
OF `known`, as the model's premise has one; the number `e` may be
another at each call. It holds of a call that never returns. WHERE
`known` IS EMPTY it holds for every `result`, and each theorem then
gives the refinement for every `result`: on a run whose first calls
return, the clause of the prover leaves no integer that the known side
may be, so the model's premise holds of every `result`. No theorem says
which inputs of `simplify` are in the case.

THE LINES OF THE PORT'S TABLE THAT HAVE THE ANSWER `Exactly`, as a
reader finds them in the port's text, and no statement: the right
argument known, `Mul` and 0, `And` and 0, `Or` and -1, `Mod` and 1, the
signed `Mod` and -1; the left argument known, `Mul` and 0, `And` and 0,
`Or` and -1. The number of the answer is a zero, but for `Or`, where it
is a minus one. The signed `Mod` has two known numbers (1 and -1) with
the answer of one integer. NO LINE WITH `Exactly` HAS A ZERO DIVISOR:
where the premise of the case holds of calls that return, the model's
decision D14 is not met.

WHAT THE MODEL'S FIRST CONCLUSION COVERS THAT THESE TWO DO NOT REACH.
Where BOTH arguments have known numbers (the operation on the pairs of
numbers). And THE WIDER CASE of one argument known: some known numbers
have the answer `Exactly`, with one and the same number, and the others
`Invalid` (`Mod` with the two divisors 0 and 1); the model's premise
takes it as it is, and it brings D14 in. AND THE MODEL'S STATEMENT IS
WIDER THAN WHAT SIMPLIFY DOES: its first conclusion asks nothing of how
many numbers there are, where Simplify computes the operation on the
pairs only where each argument has no more than ten numbers.

WHAT IS ASSUMED, each a premise and none a theorem. NO NEW CLAIM ABOUT
THE COMPILER: no contract on a declared function but the four contracts
of the table, the rule of the fold and the clause `known_result_covers`
of the prover's contract, which the sections before have. THERE IS A NEW
PREMISE: the sixth of the case. The reader chooses the numbering, the
two relations and `n`; the machine width, `value`, `compatible`, `nums`,
`known`; `result`; the model's `tenv`, two types and two simples. A
condition on what the reader gives: every number of `known` is
compatible; the inputs are related at `n`. The premises of the model are
those of the section named above: `argument_type` for each of the two
simples, and ONE `types_well_formed tenv`; that section says why one
premise stands for the model's `well_formed_input` twice, and what
evidence it has (for one ingredient of it, and not for the premise).

WHAT THE PROOFS DO NOT NEED, AND WHAT THAT DOES NOT SAY.

- NO CONTRACT ON A COMPARISON IS NEEDED. The step, for the answer
  `Exactly e`, calls the port's `add` of a possible result. On a set
  that has an element already, `add` calls the port's comparison, which
  for two numbers is the declared comparison of numbers. The proofs take
  whatever set `add` returns. That is not a claim that no comparison is
  called.
- NO CLAIM ABOUT A FUNCTION OF A LIST IS NEEDED FOR THESE PROOFS. After
  its fold `simplify` calls the port's check of the possible results,
  which calls declared functions of lists. What the check returns is not
  looked at. Of a run that returns: the calls of functions of lists that
  its path made, returned. Its path may make none: the check asks first
  whether the set is empty. That is apart from the calls of the table by
  the fold, of which a run that returns shows nothing.
- NOTHING IS ASKED OF `known` AND OF `result` but what the premises say.
  `known` may be empty. `result` need not be in the range of the tagged
  immediates: the model's first conclusion does not ask it either.

HOW IT IS PROVED. As in the section named above, with another property
of a known number `c`: for every `j` in range, the model's operation on
`j` and `value c` is `Some result`. A step of the fold keeps it by two
facts of one call of the table: the answer is sound (the theorem about
the table, under the four contracts) and it is `Exactly e` with `value e
= result` (the case). With the clause of the prover on the same run,
that is more than the premise of the model's first conclusion asks,
which also allows no result. No claim about a maker of a result or of a
constant is used.

WHAT THEY DO NOT SAY. The head of the Spec file has each of these in
full.

- FIRST: NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH
  POISON EXEMPT (the model's decision D26). Strict is not free of
  poison: a name may hold poison where its type has it. It is a limit of
  the model's theorem; it is not to be lost at the crossing.
- NOT WHAT `simplify` RETURNS: not that it answers a constant, and not
  that it answers anything.
- NO READING OF A CONSTANT: no statement says that a constant of the
  compiler reads as the constant of the model.
- A COROLLARY ABOUT TERMS OF THE MODEL. `arg1_m` and `arg2_m` are ANY
  two simples of the model that have the two model types in `tenv`;
  nothing says that they are readings of the arguments that `simplify`
  was given. They are in the source of the refinement only.
- NOT SHOWN: that related inputs exist; that the premises hold together
  with calls that return; that the two relations are the converter and
  the replay of the model's tests.
- NOT THE OTHER ANSWERS OF THE TABLE that make another primitive, not
  where both arguments are known, and not the wider case with `Invalid`
  among the answers.
- `types_well_formed tenv` asks of every type of the environment more
  than the compiler checks (the model's decision D32). The model is of
  the 64-bit target. Nothing of the type that the result variable gets.
  Nothing of a run that raises or is out of fuel.

WHAT `Print Assumptions` SHOWS of these two today, AND WHAT IT DOES NOT.
Of each: 99 names, the same 99 as of `term_other_side_right_known`. No
name is in them that is in no list of the sections before. ALL ARE
PARAMETERS of `decl/`, of the kit and of the ported
`Simplify_binary_primitive.v`. NO NAME OF THE MODEL IS IN THE LISTS: the
model's theorem `let_int_arith_tagged`, which the proofs use, adds
nothing to them. WHAT A LIST DOES NOT SHOW: the premises of the
statement (the contracts, the rule of the fold, the clause, the case
with its new premise, the reading, the model's premises); that the two
are about the model's definitions, which the model's files give as to be
reviewed against the compiler; and that they stand on choices of the
model that are marked for the human: D26 (strict satisfaction, and
poison) and D32 (what is asked of a well-formed type). THE COUNT: with
these two the target prints 39 theorems, where it printed 37; of each of
the 37 it prints, line for line, what it printed before; the twelve
older files of this folder were not touched.

## Two claims about OCaml's List follow from two contracts of the port

`FlambdaPortListClaimsSpec.v` and `FlambdaPortListClaimsProofs.v`.
NOTHING OF THE MODEL IS IN THESE TWO THEOREMS. They are about two claims
of the section "What the ported Simplify returns where its table answers
The_other_side", which five of its theorems (1, 2, 3, 6 and 7) have as
premises: `length_is_length` and `filter_map_of_none`. They are in this
folder because the two claims are definitions of this folder, which the
port's own build does not read.

| theorem | statement | says |
|---|---|---|
| `length_claim_follows` | `length_claim_follows_statement` | if the declared `List.length` runs as its text (`length_is_its_text` of `../contracts/List.v`), then `length_is_length`: for every type and every list, `List.length`, if it returns, returns the length of the list |
| `filter_map_claim_follows` | `filter_map_claim_follows_statement` | if the declared `List.filter_map` runs as its text (`filter_map_is_its_text` of the same file), then `filter_map_of_none`: with a function that IS `ret None` on every element of the list, `List.filter_map`, if it returns, returns the empty list |

THE TWO CONTRACTS are in the port's `../contracts/List.v`
(`../contracts/README.md`, the section "A contract that says: the
function runs as this text"). That file gives a TEXT: `length` and
`filter_map` of this tree's `stdlib/list.ml`, written in the port's
monad. Each contract says that the declared function runs as that text:
for every type, every argument, every fuel and every state, its run has
the result of the run of the text. What the text returns is proved of
the text, in that file.

WHAT CHANGES BY THESE TWO THEOREMS, AND WHAT DOES NOT.

- THE FIVE THEOREMS ARE NOT TOUCHED. Their statements keep the two
  claims as premises. A reader who takes the two contracts has the two
  claims by these two theorems.
- WHAT IS GAINED. A claim was a sentence about the library that a reader
  compared with the library's text by reading. It is now a lemma about a
  text that stands in the port, and what stays to be trusted of each
  function is ONE sentence: the declared function runs as that text.
- WHAT IS NOT GAINED: LESS TO ASSUME. A CONTRACT IS STRONGER THAN ITS
  CLAIM. It is an equality of runs: at every fuel and from every state,
  the run of the declared function has the result of the run of the
  text. So with the value it fixes the state after the call, the
  exception of a run that raises, and when a run is out of fuel. The
  claim says what is returned, if the call returns. (A contract is not a
  statement of how the declared function is implemented, or of a trace
  of its calls: the order and the number of the calls of a function that
  is given are what the text does.)
- THE BOUND STAYS. `decl/List.v` declares the two functions from the
  compiled interface of the standard library of the OCaml that built the
  compiler, and not from this tree's `stdlib/`. Nothing says that the
  library that a build links is this text. A contract is a premise; that
  it is true of OCaml's function is proved nowhere.
- THE INTEGERS. The port reads OCaml's `int` as Rocq's `Z`, which does
  not wrap. The length of the first theorem is Rocq's, for a list of any
  length; it is not a law of the machine's integers.
- THE TWO OTHER CLAIMS of that section, about the two makers of a term,
  stay claims.

WHAT THE TARGET PRINTS OF THESE TWO: the claim, unfolded (it is a
definition of a Spec file of this folder), and THE CONTRACT BY ITS NAME
(`SimplifyPort.contracts.List.length_is_its_text`): it is a definition
of `../contracts/List.v`, which the target does not unfold. Read it
there.

WHAT `Print Assumptions` SHOWS of each of the two today: TWO names, both
parameters. One is the declared function that the theorem is about, of
`decl/List.v`: `SimplifyPort.decl.List.length` for the first,
`SimplifyPort.decl.List.filter_map` for the second. One is of the kit:
`ocaml_state`. The contract is a premise: it stands in the statement,
and the list does not show it. No name of the model is in the lists.

THE COUNT. With these two the target prints 41 theorems, where it
printed 39; of each of the 39 it prints, line for line, what it printed
before; the fourteen older files of this folder were not touched.

## What the port's check returns on the set of the one number

`FlambdaPortIntArithExactlyKernelSpec.v` and
`FlambdaPortIntArithExactlyKernelProofs.v`. ABOUT THE PORT ALONE:
NOTHING OF THE MODEL IS NAMED IN THIS THEOREM, and no constant is read
into the model. WHAT IT IS FOR: where the port's table answers `Exactly
e`, the fold of `simplify` puts the possible result `Exactly e` into a
set, and `simplify_check_possible_results` looks at the set. The section
"The model's term where the port's table answers Exactly" says what the
model's `Let` refines, and nothing of what `simplify` returns. This
theorem is the piece that the theorems of the section "What the ported
Simplify returns where its table answers Exactly" need: what the check
returns on the set of the one element `Exactly i`. It is to them what
the first theorem of the section "What the ported Simplify returns where
its table answers The_other_side" is to the two after it. No statement
here is about `simplify` or about a fold.

| theorem | statement | says |
|---|---|---|
| `check_of_one_number` | `check_of_one_number_statement` | for every relation `num_simple` between a number and a simple of the compiler, and under seven premises: the port's `simplify_check_possible_results` at the tagged immediates, on the set of the one element `Exactly i`, if it returns `r`, THERE IS A SIMPLE `s` WITH `num_simple i s` OF WHICH `r` IS THE TERM (`is_simple_result s r`, of the section "What the ported Simplify returns where its table answers The_other_side"). For every `i`, and any function in the place of `result_invalid` |

THE PATH (the head of the Spec file has it call by call, with the lines
of the port). The port's set is a list. On the list of the one element
`Exactly i` the port's text: calls the declared `term_unboxed i`;
filters the numbers of the set with the declared `List.filter_map`,
which should return the list of `i`; compares the two declared lengths,
which should be 1 and 1; makes a set of numbers of that list with the
declared `of_list`; and calls its own `these` of that set, which calls
the declared `these_unboxed`, `get_singleton`, and, if that answers a
number, `to_const` and `Simple.const`. Then TWO WAYS. A simple was
answered: the result is made of it, by the two declared makers. None was
answered: the result is made of what `term_unboxed i` returned. THE
CHECK MAKES NO EXPLICIT CALL OF A COMPARISON OF NUMBERS on this path
(the test on the two lengths is a comparison of two integers of Rocq;
what a declared function calls inside is not said).

`num_simple` IS THE READER'S: a variable of the statement, `Num.t ->
Simple.t -> Prop`, read "the simple is a simple of the constant of the
number". It is a relation that MAY hold. Nothing is supplied for it, and
no statement says that it is the relation that is meant. It is a
relation and not a function because a constant of the compiler is a
number in a table that a reference holds: the theorem does not fix one
simple for a number, the same in every state (a caution: the table was
not read). THE SIMPLE OF THE TERM AND THE SIMPLE OF THE CONSTANT ARE NOT
ASKED TO BE ONE SIMPLE. With a relation that relates everything the
theorem says only that the result is the term of some simple.

THE SEVEN PREMISES, each a premise and none a theorem.

| premise | what it says | what evidence it has |
|---|---|---|
| `length_is_its_text`, `filter_map_is_its_text` | the two CONTRACTS of `../contracts/List.v`: the declared `List.length` and `List.filter_map` run as a text that that file gives. Not the two claims of the section "What the ported Simplify returns where its table answers The_other_side": on this path the function that the filter is given returns a number, and `filter_map_of_none` says nothing of it | `../contracts/README.md`, the section "A contract that says: the function runs as this text": what such a contract is, and what stays trusted |
| `create_simple_is_simple`, `create_of_simple_is_simple` | the two LANDED CLAIMS on the makers, as they are | the section "What the ported Simplify returns where its table answers The_other_side" |
| `set_of_one_number` (NEW) | the declared `of_list` of the sets of numbers, of the list of the one number `i`, if it returns, returns a set of which the declared `get_singleton`, FROM EVERY STATE AND FOR EVERY FUEL, if it returns, answers no number or the number `i`. It is in the form that holds across a call: the port calls `these_unboxed` between the two | READ, WITH A BOUND: `middle_end/flambda2/algorithms/container_types.ml` (lines 268 to 270, 278 to 282, 299 to 312), over `Set.Make` of OCaml's standard library, of which THIS TREE's `stdlib/set.ml` was read (`singleton`, `is_empty`, `fold`, `choose_opt`). By those texts the answer is `i`; the claim asks less. THE BOUND: which implementation of `Set.Make` a build of the compiler links was not identified and not read |
| `term_of_a_number num_simple` (NEW) | the declared `term_unboxed i`, if it returns, returns the named `Simple s` for a simple `s` with `num_simple i s` | for the relation that is meant: READ, `middle_end/flambda2/simplify/number_adjuncts.ml`, lines 288 to 289, with one line each of `terms/flambda.ml` and `identifiers/reg_width_const.ml` and three of `identifiers/int_ids.ml`. The table of constants was not read. The port has the text of the function (the ported `Number_adjuncts.v`), and the path calls the DECLARED one: nothing says that a declared function is its ported text |
| `constant_of_a_number num_simple` (NEW) | the declared `to_const i`, and then the declared `Simple.const` of the constant THAT THAT CALL RETURNED, if both return, return a simple `s` with `num_simple i s`. The two calls one after the other, as the port's text has them | for the relation that is meant: READ, `number_adjuncts.ml`, line 256, and `int_ids.ml`. The same bound |

EACH LINE THAT THE HEAD NAMES was read by the writer of the file AND BY
A SECOND READER, who found that the lines say what the head says of
them, within the bounds that it says. NO TOOL COMPARES THESE CLAIMS WITH
THE LINES THAT SUPPORT THEM, and no new check is added for them. A guard
of a donor's text that the port has still applies where a file is
registered: `make follows` stops if `simplify/number_adjuncts.ml`
changes, since it is the donor of the ported `Number_adjuncts.v`. That
guard is of the bytes of a file, and not of a claim.

WHAT IS NOT SAID.

- NOT THAT THE CHECK RETURNS, and nothing of `simplify`: no statement
  here says that a run of `simplify` reaches this set.
- NOT WHICH OF THE TWO WAYS IS TAKEN, and not what the simple is: only
  that the reader's relation relates the number to it. NOT THAT IT READS
  AS A CONSTANT OF THE MODEL: that is the law of the section "What the
  ported Simplify returns where its table answers Exactly", a premise
  with a name.
- Nothing of the type that the result variable gets, of the `dacc` that
  comes back, of `try_reify`, of the cost or of the free names.
- Not a set of more than one element, and not the six other kinds of
  integer.
- Not that a contract or a claim is true; not that the library that a
  build links is this tree's text; not that a declared function is its
  ported text.

WHAT THE TARGET PRINTS OF THIS THEOREM: the three new claims and the two
landed ones, unfolded (they are definitions of Spec files of this
folder), and THE TWO CONTRACTS BY THEIR NAMES
(`SimplifyPort.contracts.List.length_is_its_text`,
`SimplifyPort.contracts.List.filter_map_is_its_text`): they are
definitions of `../contracts/List.v`, which the target does not unfold.
Read them there.

WHAT `Print Assumptions` SHOWS of it today: 65 names, THE SAME 65 as of
`check_of_one_simple`. The two theorems are about one definition of the
port, and the list has the declared entries that the definition names,
also in the branches that this path does not take (`Named.create_prim`,
`T.alias_type_of`). 64 are parameters of `decl/`, and one is of the kit:
`ocaml_state`. No name of the model is in the list. The contracts and
the claims are premises: they stand in the statement, and the list does
not show them.

THE COUNT. With this one the target prints 42 theorems, where it printed
41; of each of the 41 it prints, line for line, what it printed before;
the sixteen older files of this folder were not touched.

## What the ported Simplify returns where its table answers Exactly

`FlambdaPortIntArithExactlyResultSpec.v` and
`FlambdaPortIntArithExactlyResultProofs.v`. The section "The model's
term where the port's table answers Exactly" says what the model's `Let`
refines, and nothing of what `simplify` returns. The section "What the
port's check returns on the set of the one number" says what the port's
check returns on a set of one number, and nothing of `simplify` or of a
fold. These four theorems say what `simplify` returns, in a narrower
case than the first of those two sections: where one argument has ONE
known number, the other is not known, and the call of the port's table
on that number, if it returns, returns `Exactly` a number, `simplify`,
if it returns, returns a result that is THE TERM OF A SIMPLE THAT A
RELATION OF THE READER RELATES TO SUCH A NUMBER. The first two are about
the port alone: nothing of the model and no reading into the model is in
them. The last two have that answer TOGETHER WITH the model's refinement
of the section "The model's term where the port's table answers
Exactly", on one run, UNDER ONE NEW PREMISE: a law between relations of
the reader, which nothing supplies.

NO NEW CLAIM ABOUT THE COMPILER IS IN THESE FOUR. Their claims about the
compiler are those of the sections before: the seven premises of
`check_of_one_number` and the rule of the fold; in 3 and 4 also the four
contracts of the table and the clause of the prover. No claim about a
comparison is made. THAT NO CLAIM IS NEW DOES NOT MEAN THAT NOTHING IS
ASSUMED: each statement has those premises, whole.

| theorem | statement | says |
|---|---|---|
| `gives_exactly_right_known` | `gives_exactly_right_known_statement` | 1. ABOUT THE PORT ALONE. For every relation `num_simple` and every property `number_has` of a number, under the seven premises of `check_of_one_number` and the rule of the fold for the list of ONE number `c`: where the prover of the left argument does not know, the prover of the right answers the set `nums`, and the call of `op_lhs_unknown` on `c`, if it returns, returns `Exactly e` for a number `e` with `number_has e`: if `simplify` returns `r`, THERE ARE A NUMBER `e` AND A SIMPLE `s` with `number_has e` and `num_simple e s`, and `r` is the term of `s` (`is_simple_result s r`) |
| `gives_exactly_left_known` | `gives_exactly_left_known_statement` | 2. The mirror: the left argument has the one known number, the table is `op_rhs_unknown`, and the conclusion is the same |
| `both_exactly_right_known` | `both_exactly_right_known_statement` | 3. BOTH TOGETHER. Under the premises of 1 with the property `fun e => value e = result`, those of `term_exactly_right_known` at the list of the one number `c`, AND THE LAW `constants_read_as_constants`: if `simplify` returns `r`, THERE IS A SIMPLE `s` of which `r` is the term and which reads, at `n`, as the model's constant `Const (Tagged_immediate result)`, AND the model's `Let` of the operation on `arg1_m` and `arg2_m` refines the `Let` of that constant under `tenv` (`model_let_is_the_constant`) |
| `both_exactly_left_known` | `both_exactly_left_known_statement` | 4. The mirror, with `op_rhs_unknown` and `term_exactly_left_known` |

IN ALL FOUR THE RESULT OF THE RUN IS LOOKED AT. That is the difference
from the section "The model's term where the port's table answers
Exactly", where a run that returns is there only for the calls before
the fold and the fold.

THE PATH. Where the prover of one argument answers known numbers and the
prover of the other does not know, `simplify` gives the declared fold of
the set of known numbers a function that asks the table about the number
that it is given. For the answer `Exactly e` that function calls the
port's `add` of the possible result `Exactly e` to the set so far. ON
THE EMPTY SET `add` computes the set of that one element, and it calls
nothing: no comparison. Then `simplify_check_possible_results` looks at
the set, and on the set of the one element `Exactly e` that is the
theorem of the section "What the port's check returns on the set of the
one number".

A PROPERTY OF A NUMBER, IN 1 AND 2 (`number_has`). The sixth premise of
the case says of the call of the table on `c`: if it returns, it returns
`Exactly e` for a number `e` with `number_has e`. `number_has` is ANY
property of a number: the reader chooses it. WHY A PROPERTY, and not the
equation `value e = result` of the section "The model's term where the
port's table answers Exactly": the port's half needs nothing of a
reading of a number as an integer, so 1 and 2 name no `value` and no
`result`. With the property `fun e => value e = result` the premise is
the sixth premise of that section at the one number `c`: that is how 3
and 4 use 1 and 2. With a property that every number has, 1 says only
that the result is the term of a simple that `num_simple` relates to
some number. WHAT 1 AND 2 DO NOT SAY OF THE NUMBER OF THEIR CONCLUSION:
that it is the number of an answer that the table gave on this run. The
rule of the fold says nothing of the calls of the step.

ONE KNOWN NUMBER, AND WHY. The rule of the fold is given for the list of
the one number `c`. On a set that has a number `Exactly e'` already, the
port's `add` of `Exactly e` compares the two by the DECLARED comparison
of numbers; only if that returned 0 would the set stay a set of one
element. Of a set of two numbers the port's check makes the declared set
of the two numbers, and, if that set answers no one number, gives
`original_term` to the declared maker of a result: no contract here says
what that maker returns of an arbitrary term. So THIS ARGUMENT does not
reach two known numbers that both have the answer `Exactly`: its
invariant says nothing of the set after a second number. One premise
that could carry it further is a claim about the declared comparison of
numbers; another is a law of what the declared maker returns of
`original_term`. Neither is stated, and nothing here says that one of
them is needed. THE PORT'S TABLE HAS SUCH A CASE: the signed `Mod` with
the two divisors 1 and -1, each with the answer of a zero. It is not
reached here. THE INVARIANT OF THE PROOF is for any list seen, as the
rule asks: nothing seen, the empty set; one number seen, the set of the
one element `Exactly e` for a number `e` that has the property; two or
more seen, nothing is said. So no claim about the comparison is needed.

THE LAW (`constants_read_as_constants`): THE ONE NEW PREMISE, in 3 and 4
only. CONSTANTS READ AS CONSTANTS.

| premise | what it says | what evidence it has |
|---|---|---|
| `constants_read_as_constants numbering simple_reads n value num_simple` (NEW) | for every number `e` and every simple `s` of the compiler: if `num_simple e s`, then `simple_reads n s (Const (Tagged_immediate (value e)))`. A simple that `num_simple` relates to a number reads, at `n`, as the model's constant of the tagged immediate that the number reads as | for the three that are meant: READ, WITH A BOUND. The simple that is meant for a number `e` is `Simple.const` of `Reg_width_const.tagged_immediate e` (`middle_end/flambda2/simplify/number_adjuncts.ml`, line 256 and lines 288 to 289). The reading of a simple that is meant is `simple_to_model` of the converter of the model's tests (`middle_end/flambda2/tests/semantics/types/type_converter.ml`): a constant goes to `Const` of `const_to_model` of it (line 451), which sends a constant whose description is `Tagged_immediate i` to `Tagged_immediate (z_of_target_int i)` (line 388), and `z_of_target_int i` is `N.z_of_int64` of `Target_ocaml_int.to_int64 i` (lines 172 to 173). So, for those two, the law asks that `value e` is `z_of_target_int e` FOR EACH NUMBER `e` THAT THE RELATION THAT IS MEANT RELATES TO A SIMPLE, IF what was not read is as it is taken to be; it is not an equality of two functions on every number. THE SAME CONVERTER READS THE NUMBERS OF A TYPE WITH THE SAME FUNCTION (`head_of_kind_naked_immediate_to_model`, lines 546 to 556: a set of numbers that is known goes to the list of `z_of_target_int` of its elements, line 555); how a type of tagged immediates comes to that head was not read. NOT READ: the table of constants; the compiler's `Simple.pattern_match'`; what `N.z_of_int64` calls in `model_numbers.ml` of the tests; `Target_ocaml_int.to_int64`. The converter is OCaml of the model's tests: trusted, and not verified |

EACH LINE THAT IS NAMED was read by the writer of the file AND BY TWO
SECOND READERS, who found that the lines say what the head says of them,
within the bound that it says; lines 546 to 556 of the converter by the
writer and by one of the two. NO TOOL COMPARES THE LAW WITH THE LINES.

- WHAT KIND OF PREMISE IT IS. It is not a claim about a declared
  function of the compiler, and it is not a premise of the model: it
  names no declared function. It is A CONDITION ON THREE THINGS THAT THE
  READER GIVES (`simple_reads` at `n`, `value`, `num_simple`): that they
  agree. IT IS THE FIRST LAW OF COHERENCE BETWEEN TWO RELATIONS OF THE
  READER in this folder. Each contract or claim of the sections before
  that has a relation of the reader is about a declared function. Until
  these theorems no proof used a premise about `simple_reads`: the last
  two theorems of the section "What the ported Simplify returns where
  its table answers The_other_side" have two, that it relates the two
  arguments of `simplify` to two simples of the model, and their proofs
  do not use them.
- NOTHING SUPPLIES IT. No definition of `num_simple`, of `simple_reads`
  or of `value` is in Rocq, and no statement says that the law holds of
  the ones that are meant. It is a premise and not a theorem. `Print
  Assumptions` does not show it.
- ONE DIRECTION, AND AT THE ONE `n`. It does not say that a simple that
  reads as that constant is a simple of the number; not that
  `num_simple` relates a number to some simple; and nothing of a simple
  that `num_simple` relates to no number. Nor that the simple has no
  other reading: `simple_reads` is a relation, and not a function.
- FOR EVERY NUMBER, compatible or not. The proofs use it at the number
  of the conclusion of 1 (or 2), and no premise says that that number is
  compatible: `value e = result` does not. So with a law for the
  compatible numbers only THESE PROOFS would have no instance of it.
  That is said of the proofs as they are: it is not said that the number
  could not be shown compatible in another way.
- THE SAME `value` is in the four contracts of the table, in the clause
  of the prover and in the sixth premise of the case. So the law asks
  that the reading of a number that those have is the one that the
  reading of a simple gives to a constant.
- TWO INSTANCES THAT SAY LITTLE. With a `simple_reads` that relates
  everything the law holds, and 3 says of the simple only that there is
  one. With a `num_simple` that relates nothing the law holds, and then,
  under the premises of 1, `simplify` does not return in the case: 1
  itself says so, and 3 then says nothing.

BOTH TOGETHER: WHAT 3 AND 4 SAY, AND WHAT THEY DO NOT.

- THE TWO HALVES ARE TIED ONLY BY THE LAW. The port's half (1 or 2)
  gives a number `e` with `value e = result` and a simple that
  `num_simple` relates to `e`, of which the result is the term. The
  model's half gives the refinement to the `Let` of the constant
  `result`. The integer `result` is in both. THAT THE SIMPLE OF THE
  PORT'S HALF READS AS THE CONSTANT OF THE MODEL'S HALF IS THE LAW, and
  nothing else gives it.
- `simple_reads` IS IN THE LAW AND IN THE CONCLUSION, and nowhere else.
  ANY TWO SIMPLES OF THE MODEL THAT HAVE THE TWO MODEL TYPES IN `tenv`
  are in the source of the refinement, as in the section "The model's
  term where the port's table answers Exactly": NOTHING TIES THEM TO THE
  `arg1` AND `arg2` THAT `simplify` WAS GIVEN. The last two theorems of
  the section "What the ported Simplify returns where its table answers
  The_other_side" have two premises `simple_reads` that say which
  simples of the model they are about: their target names one of them.
  Here the target names neither, and the two premises are not written:
  with them the statement would say less.
- IT IS NOT A THEOREM THAT THE COMPILER'S REWRITING IS RIGHT. The `Let`
  is of the model, for every variable, declared kind and body of the
  model: nothing says that it is a reading of the term that the compiler
  had, nor of the one that it builds from the result. The reading of the
  simple of the result is a relation of the reader, tied to the port's
  half by a law that is a premise. Nothing ties `simple_reads` to
  `type_reads` or to the model's `argument_type`.
- EVERY LIMIT OF THE MODEL'S HALF IS A LIMIT OF 3 AND 4: nothing of a
  state that satisfies the environment only with poison exempt (the
  model's decision D26); what is asked of the types of the environment
  (`types_well_formed tenv`, the model's decision D32); the 64-bit
  target; the four things that are kept apart. The section "The model's
  term where the port's table answers Exactly" has these. `result` need
  not be in the range of the tagged immediates: nothing asks it.

WHAT IS ASSUMED, each a premise and none a theorem. THE READER CHOOSES:
in 1 and 2, `num_simple`, `number_has`, the machine width, `nums`, `c`;
in 3 and 4, `num_simple`, the numbering, the three relations of the
reading and `n`, the machine width, `value`, `compatible`, `nums`, `c`,
`result`, and the model's `tenv`, two types and two simples. CONTRACTS
AND CLAIMS THAT ARE NOT PROVED, all of the sections before: in all four,
the seven premises of `check_of_one_number` (the section "What the
port's check returns on the set of the one number" has each with its
evidence) and the rule of the fold for the list of `c`; in 3 and 4 also
the four contracts of the table and the clause `known_result_covers` of
the prover's contract, for the list of `c`. A NEW PREMISE THAT IS NOT
PROVED, in 3 and 4: the law. THE PREMISES THAT SELECT THE CASE: six, the
sixth for the one number `c`; each says what one call returns IF IT
RETURNS, and holds of a call that never returns. IN 3 AND 4 also: that
`c` is compatible, that the inputs are related at `n`, and the premises
of the model (`argument_type` twice, `types_well_formed tenv`). NOT A
PREMISE OF 1 AND 2: the four contracts of the table, the clause of the
prover, the law, and anything of the model.

WHAT THEY DO NOT SAY. The head of the Spec file has each of these in
full.

- NOT THAT `simplify` RETURNS, and not which runs take the case.
- NOT MORE THAN ONE KNOWN NUMBER: not the signed `Mod` with the two
  divisors 1 and -1; not the wider case with `Invalid` among the
  answers; and not the case in which both arguments have known numbers.
- NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the `dacc` that
  comes back, of `try_reify`, of the cost or of the free names.
- NOT WHAT THE SIMPLE IS. In 1 and 2: only that the reader's relation
  relates to it a number that has the property. In 3 and 4: only that it
  reads, at `n`, as the model's constant. Not that it is a constant of
  the compiler.
- NOT THE CONVERSE: not that a result that is the term of such a simple
  comes from this case.
- NOT THAT THE LAW IS TRUE of the relations that are meant; not that a
  contract or a claim is true; not that a declared function is its
  ported text.
- Each statement is of the form `if_returns`: nothing of a run that
  raises or is out of fuel, and nothing of the compiler's state. That
  the extracted OCaml does what the Rocq text of the port says is not
  proved here.

WHAT THE TARGET PRINTS OF THESE FOUR: the law, the five claims and the
other premises unfolded (they are definitions of Spec files of this
folder), and THE TWO CONTRACTS BY THEIR NAMES
(`SimplifyPort.contracts.List.length_is_its_text`,
`SimplifyPort.contracts.List.filter_map_is_its_text`): they are
definitions of `../contracts/List.v`, which the target does not unfold.
Read them there. What it prints of 1 and 2 has no name of the model.

WHAT `Print Assumptions` SHOWS of the four today: 99 names each, THE
SAME 99 as of the two theorems of the section "The model's term where
the port's table answers Exactly" and as of 2, 3, 6 and 7 of the section
"What the ported Simplify returns where its table answers
The_other_side". 96 are parameters of `decl/`; two are of the kit
(`ocaml_state`, `print_fatal_message`); one is of the ported
`Simplify_binary_primitive.v`. NO NAME OF THE MODEL IS IN THE LISTS: the
proofs of 3 and 4 use the two theorems of the section "The model's term
where the port's table answers Exactly", and those add nothing. WHAT A
LIST DOES NOT SHOW: the law, which is a premise, and every other premise
of a statement; and, of 3 and 4, all that that section says that a list
does not show.

THE COUNT. With these four the target prints 46 theorems, where it
printed 42; of each of the 42 it prints, line for line, what it printed
before; the eighteen older files of this folder were not touched.

## What the ported Simplify returns where both arguments have one known number

`FlambdaPortIntArithBothKnownSpec.v` and
`FlambdaPortIntArithBothKnownProofs.v`. ABOUT THE PORT ALONE: NOTHING OF
THE MODEL IS NAMED IN THIS THEOREM, and no constant is read into the
model. The section "What the ported Simplify returns where its table
answers Exactly" says what `simplify` returns where ONE argument has one
known number and the other is not known, and names, as not said, the
case in which both arguments have known numbers. This theorem says it
for ONE NUMBER ON EACH SIDE: where the prover of each argument answers a
set, each `cardinal`, if it returns, returns at most 10, and the call of
the port's own operation on the two numbers, if it returns, returns a
number that has a property that the reader chooses, `simplify`, if it
returns, returns a result that is THE TERM OF A SIMPLE THAT A RELATION
OF THE READER RELATES TO A NUMBER THAT HAS THE PROPERTY. That answer
together with a conclusion of the model is NOT here: it needs what the
port's operation on two numbers means for the model's operation, and
nothing here says that. (The section "The port's operation on two known
numbers against the model's operation", after this one, says it for the
port's operation alone, under ten more claims. The section "What the
ported Simplify returns where both arguments have one known number,
together with the model's refinement", after that one, has the two
together.)

ONE NEW CLAIM ABOUT THE COMPILER IS IN THIS THEOREM:
`cross_product_of_one_number_each`, about two declared functions. No
claim about a comparison is made, and none about the ten declared
functions of the numbers that the port's operation calls.

| theorem | statement | says |
|---|---|---|
| `gives_number_both_known` | `gives_number_both_known_statement` | ABOUT THE PORT ALONE. For every relation `num_simple` and every property `number_has` of a number, under the seven premises of `check_of_one_number`, the new claim, and the rule of the fold for the list of ONE number for each of the two sets (`c1`, `c2`): where the prover of each argument answers its set, each `cardinal`, if it returns, returns at most 10, and the call of the port's `op` on `c1` and `c2`, if it returns, returns a number `e` with `number_has e`: if `simplify` returns `r`, THERE ARE A NUMBER `e` AND A SIMPLE `s` with `number_has e` and `num_simple e s`, and `r` is the term of `s` (`is_simple_result s r`) |

THE PATH (the head of the Spec file has it call by call). Where the
prover of each argument answers known numbers, `simplify`: asks
`ok_to_evaluate`, which is the port's own text at the integers and
answers yes; asserts, of each set, that the declared `is_empty` answers
no; calls the declared `cardinal` of the first set and, if that is not
more than the port's bound (`max_num_possible_results`, 10), the
declared `cardinal` of the second; where neither is more than the bound,
calls the declared `cross_product` of the two sets; and gives the
declared fold of the set of pairs a function that, for a pair of
numbers, asks the declared `DE.machine_width`, calls the port's `op` on
the two numbers and, if `op` answers a number `e`, calls the port's
`add` of the possible result `Exactly e` to the set so far. ON THE
EMPTY SET `add` computes the set of that one element, and it
calls nothing: no comparison. Then `simplify_check_possible_results`
looks at the set, and on the set of the one element `Exactly e` that is
the theorem of the section "What the port's check returns on the set of
the one number". THERE IS NO CALL OF THE PORT'S TABLE ON THIS PATH: the
table is for one unknown argument. NO CLAIM ABOUT `is_empty` IS NEEDED:
an assertion that fails raises, and the statement is about a run that
returns.

THE PORT'S `op`, AND WHAT IS NOT SAID OF IT. `op` is the port's own
text (`Int_ops_for_binary_arith`). For each operation it calls ONE
declared function of the numbers: ten in all. Six of them return a
number IF THEY RETURN, and the port then wraps it in `Some`. The four of
division and remainder return an optional number, if they return.
NOTHING HERE IS A CLAIM ABOUT THOSE TEN FUNCTIONS. The eighth premise of
the case says what the call of `op` on the pair returns, if it returns:
a number that has the property. What that number is for the integers
that the two numbers read as is not needed to say what `simplify`
returns.

A PROPERTY OF A NUMBER (`number_has`), as in 1 and 2 of the section
"What the ported Simplify returns where its table answers Exactly". The
reader chooses it. With a property that every number has, the theorem
says only that the result is the term of a simple that `num_simple`
relates to some number. WHAT IS NOT SAID OF THE NUMBER OF THE
CONCLUSION: that it is the number that `op` answered on this run. The
rule of the fold says nothing of the calls of the step.

ONE NUMBER ON EACH SIDE, AND WHY. The rule of the fold of the sets of
numbers is given twice, for each of the two sets, each time for the list
of ONE number. The two lists are the reader's: the rule does not say
that a set has one number. The new claim then gives the rule of the fold
OF PAIRS for the set that `cross_product` returns and the list of the
one pair `(c1, c2)`. THE INVARIANT OF THE PROOF is for any list of pairs
seen, as the rule asks: nothing seen, the empty set; one pair seen, the
set of the one element `Exactly e` for a number `e` that has the
property; two or more seen, nothing is said. WITH MORE THAN ONE NUMBER
ON A SIDE there is more than one pair, and the port's `add` of a
possible result to a set that is not empty compares it with the first
by the port's comparison of possible results, which for two numbers is
the DECLARED comparison of numbers. NO LAW OF THAT COMPARISON IS NEEDED
IN THIS PROOF: `add` on the empty set computes without one, and after a
second pair the invariant asks nothing. That is not a promise that no
run makes a comparison: a fold that calls the step more often, and does
not keep what those calls return, has the rule.

THE NEW CLAIM (`cross_product_of_one_number_each`): A CLAIM ABOUT THE
COMPILER THAT IS NOT PROVED. It is a premise and not a theorem.

| premise | what it says | what evidence it has |
|---|---|---|
| `cross_product_of_one_number_each` (NEW) | for two sets of numbers of which the declared fold has the rule for the list of one number each, `c1` and `c2`: the declared `cross_product` of the two sets, if it returns, returns a set of pairs of which the declared fold of pairs has, FROM EVERY STATE AND FOR EVERY FUEL, the rule for the list of the one pair `(c1, c2)`. It is in the form that holds across a call: the step of the fold calls the declared `DE.machine_width` and, through `op`, a declared function of the numbers | READ, WITH A BOUND. `middle_end/flambda2/numbers/target_ocaml_int.ml`: lines 628 to 632 (`cross_product` is a fold of the first set, in which a fold of the second set calls the `add` of the set of pairs on the pair of the two elements; the first accumulator is the empty set of pairs), lines 621 to 626 (the pairs are pairs of two numbers, and their sets are `Container_types.Make` of the pairs) and line 613 (the sets of numbers are `Container_types.Make` of the numbers). `middle_end/flambda2/simplify/number_adjuncts.ml`: lines 197 to 199 (the numbers of the tagged immediates include that file); lines 200 to 291 name no `cross_product` and no pair. `middle_end/flambda2/algorithms/container_types.ml`: lines 268 to 270 and 316 to 321 (the set of a `Container_types.Make` is `Set.Make` of OCaml's standard library with functions added, lines 271 to 313, none of which is a `fold`, an `add` or an `empty`). THIS TREE's `stdlib/set.ml`, in `Make` (line 77): `add` of an element to the empty set is the node of that one element, before any comparison (lines 136 to 137); `empty` (line 247); `fold` of the node of one element calls the function once, on that element (lines 385 to 388). By those lines, for two sets that are each the library's set of ONE number, `cross_product` returns the set of the one pair, and a fold of it calls its function once, on that pair. THAT READING DOES NOT DISCHARGE THE CLAIM: the points below |

WHO READ EACH LINE, AND WHAT IS NOT READ. Each line that the table
names was read by the writer of the file AND BY A SECOND READER. READ
BY THE WRITER ONLY, and not by the second reader: the comparison of
pairs (`container_types.ml`, lines 19 to 24); the lines of `add` on the
empty set and of `fold` that were read do not call it, and nothing here
rests on it. NOT READ, by either: which implementation of `Set.Make` a
build of the compiler links (`stdlib/set.ml` of this tree has the
functions a second time, in `MakePortable`, line 629); the order in
which a fold of a set gives its elements, which matters only for more
than one. NO TOOL COMPARES THE CLAIM WITH THE LINES, and no new check is
added for it.

- THE READING DOES NOT DISCHARGE THE CLAIM. The claim starts from the
  rule of the fold for `c1` and for `c2`, and the rule does not say that
  a set holds one number. To pass from the rule to a set of one number,
  this is needed, and nothing here proves it: that the native fold with
  the step that notes each element returns, and returns the stored
  elements; and that the declared folds of the port, which are in the
  monad, do what those native folds do. So the claim stays a premise.
- IT DOES NOT FOLLOW FROM THE TWO RULES OF THE FOLD, and nothing here
  says that it does. The rule is about what a fold RETURNS: not about
  its calls, and not about which numbers a set holds. A fold of numbers
  that raises or is out of fuel on every run has the rule for every
  list, so for `c1` and for `c2` whatever the two are; and then the two
  rules say nothing that ties the set that `cross_product` returns to
  the pair `(c1, c2)`. That shows why the claim is a premise of its own.
  It is not a statement about the functions of the compiler.
- ITS FORM: THE RULE OF THE FOLD INSIDE AN `if_returns`. The rule is a
  property of the returned set as a value, from every state and for
  every fuel. So the claim, where it is assumed, can be used whatever is
  called between `cross_product` and the fold, and whatever the step of
  the fold calls. THAT STRENGTH IS ASSUMED WITH THE CLAIM: it is not a
  theorem that a set which a declared function returned has the rule
  from every later state. `set_of_one_number` of the section "What the
  port's check returns on the set of the one number" has the same form.
- IT IS FOR EVERY TWO SETS AND TWO NUMBERS, and it takes the rule of
  the fold for each set as a hypothesis. So no choice of the reader is
  in the claim: the two lists come into the statement by the rule.
- WHAT IT DOES NOT SAY: that `cross_product` returns; anything of two
  sets of which a fold has the rule for a longer list; in which order a
  fold of pairs gives its pairs; that the declared `cross_product` is a
  ported text (the port has none: the entry is declared).

THE TWO PREMISES ON `cardinal` SELECT THE CASE. Each says: the declared
`cardinal` of the set, if it returns, returns at most 10. THE BOUND IS
ON EACH SET, and not on a product: the port's text tests the first, and
then the second (lines 696 to 701 of `../Simplify_binary_primitive.v`,
which follow lines 245 to 247 of the compiler's
`simplify_binary_primitive.ml`; 10 is the port's
`max_num_possible_results`, line 459, the compiler's line 133). THE 10
IS WRITTEN AS A NUMBER, so that the reader sees the scope of the
statement. No check of its own watches the port's bound. The proof uses
that Rocq computes the port's bound to 10: if the port's bound changes,
the proof may have to change. With a greater bound of the port the two
premises would still be enough for the statement. IF A CALL OF
`cardinal` THAT A RUN REACHES RETURNS MORE THAN 10, the branch of the
bound calls `simplify_result_unknown` (lines 702 to 703; the compiler's
line 248), and nothing here is said of that. It is not what follows
where a premise does not hold: a premise is for every state and every
fuel, so it can fail at a state or a fuel that is not of the run, and a
run need not reach the call or return from it. OUTSIDE ITS PREMISES THE
STATEMENT GIVES NO CONCLUSION. The two are not claims about `cardinal`:
no premise says that the `cardinal` of a set of one number is 1, and
none that a `cardinal` is not negative.

WHAT IS ASSUMED, each a premise and none a theorem. THE READER CHOOSES:
`num_simple`, `number_has`, the machine width, the two sets and the two
numbers `c1` and `c2`. CONTRACTS AND CLAIMS THAT ARE NOT PROVED, of the
sections before: the seven premises of `check_of_one_number` (the
section "What the port's check returns on the set of the one number" has
each with its evidence) and the rule of the fold of the sets of numbers,
twice, each for the list of one number. ONE NEW CLAIM THAT IS NOT
PROVED: `cross_product_of_one_number_each`. THE PREMISES THAT SELECT THE
CASE: eight. What `DA.denv`, `DE.typing_env`, the two provers, the two
`cardinal` and `DE.machine_width` return, and what the port's `op`
returns on the pair. Each says what one call returns IF IT RETURNS, for
every state and every fuel, and holds of a call that never returns. NOT
A PREMISE: anything of the ten declared functions of the numbers that
`op` calls; anything of a comparison; the four contracts of the port's
table; the clause of the prover; anything of the model.

WHAT IT DOES NOT SAY. The head of the Spec file has each of these in
full.

- NOT THAT `simplify` RETURNS, and not which runs take the case.
- NOT MORE THAN ONE NUMBER ON A SIDE: an `add` to a set that is not
  empty calls the port's comparison, which for two numbers is the
  declared one, and no law of it is here.
- NOT THAT THE SET OF A PROVER HAS ONE NUMBER: the two lists are the
  reader's.
- NOT THE CASE IN WHICH `op` ANSWERS NO NUMBER. One of the four declared
  functions of division and remainder may return none. WHAT WAS READ OF
  THAT, by the writer of the file and by a second reader: in the
  compiler's `number_adjuncts.ml`, lines 216 to 229, each of the four is
  ONE WRAPPER around a function of the numbers. The wrapper asserts that
  the two numbers have the same machine width; it answers none where the
  `equal` of the numbers answers yes on the second number and the `zero`
  of the machine width of the first; otherwise it answers `Some` of the
  result of the function, if that function returns. NOT READ: that
  `equal`, that `zero`, the four functions, and the representation of
  the numbers under them. So this is no contract, and no claim about the
  numbers for which a division answers none. THE NEIGHBOUR, NOT STATED:
  where `op` answers no number the step of the one pair leaves the set
  as it is, and the check of the empty set answers what
  `simplify_result_invalid` returns. A statement that the result is then
  Invalid would need the same claim and rules, the case with the other
  answer of `op`, and the landed claim `create_invalid_is_invalid` of
  the section "The model's term where the ported Simplify answers
  Invalid"; it would not need the theorem of the section "What the
  port's check returns on the set of the one number".
- NOT THE CASE IN WHICH A `cardinal` IS MORE THAN 10.
- NOTHING OF THE MODEL: not that the number of the result is the model's
  result of the operation on what the two numbers read as, and not that
  the simple reads as a constant of the model. Both need premises that
  are not here.
- NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the `dacc` that
  comes back, of `try_reify`, of the cost or of the free names.
- NOT WHAT THE SIMPLE IS: only that the reader's relation relates to it
  a number that has the property. Not that it is a constant of the
  compiler.
- NOT THE CONVERSE: not that a result that is the term of such a simple
  comes from this case.
- NOT THAT A CONTRACT OR A CLAIM IS TRUE; not that the library that a
  build links is this tree's text; not that a declared function is its
  ported text.
- The statement is of the form `if_returns`: nothing of a run that
  raises or is out of fuel, and nothing of the compiler's state. That
  the extracted OCaml does what the Rocq text of the port says is not
  proved here.

THE PROOF WRITES NO FUNCTION OF THE PORT'S TEXT. One lemma of the Proofs
file is for ANY fold, ANY step and ANY first accumulator: if the fold
has the rule for the list of one element, and the step on that element
and the first accumulator, if it returns, returns an accumulator that
has a property, then the fold, if it returns, returns an accumulator
that has the property. The theorem gives the lemma the fold and the step
of the port's `simplify`, which Rocq takes from the goal.

WHAT THE TARGET PRINTS OF THIS THEOREM: the new claim, the three claims
of `check_of_one_number` and the two landed ones on the makers, and the
rule of the fold, unfolded (they are definitions of Spec files of this
folder), and THE TWO CONTRACTS BY THEIR NAMES
(`SimplifyPort.contracts.List.length_is_its_text`,
`SimplifyPort.contracts.List.filter_map_is_its_text`): they are
definitions of `../contracts/List.v`, which the target does not unfold.
Read them there. THE 10 OF THE TWO PREMISES IS PRINTED AS ROCQ'S BINARY
NUMBER, `Z.pos (xO (xI (xO xH)))` with each name in full: that is 10,
its binary digits from the lowest being 0, 1, 0 and 1. What the target
prints of this theorem has no name of the model.

WHAT `Print Assumptions` SHOWS of it today: 99 names, THE SAME 99 as of
each of the four theorems of the section "What the ported Simplify
returns where its table answers Exactly". 96 are parameters of `decl/`;
two are of the kit (`ocaml_state`, `print_fatal_message`); one is of the
ported `Simplify_binary_primitive.v`. NO NAME OF THE MODEL IS IN THE
LIST. The contracts and the claims are premises: they stand in the
statement, and the list does not show them.

THE COUNT. With this one the target prints 47 theorems, where it printed
46; of each of the 46 it prints, line for line, what it printed before;
the twenty older files of this folder were not touched. THE NEW THEOREM
IS THE FIRST OF THE TEXT, and not the last: the target takes the Proofs
files in the order of their names.

## The port's operation on two known numbers against the model's operation

`FlambdaPortIntArithTwoNumbersSpec.v` and
`FlambdaPortIntArithTwoNumbersProofs.v`. NOTHING HERE SAYS WHAT THE
PORTED `simplify` RETURNS, and no theorem here has a call of a prover.
The three theorems are about the port's own operation on two numbers of
the tagged immediates (`op`, the text that `simplify` calls on a pair of
known numbers), about ten declared functions of the numbers, and about
the model's operation and terms.

EVERY CLAIM AND EVERY RESULT OF THIS SECTION THAT IS ABOUT ARITHMETIC IS
FOR THE 64-BIT MACHINE WIDTH ONLY. The equation `machine_width =
Target_system.Machine_width.mk_Sixty_four` is the first premise of each
of the ten claims below, and a premise of the first and of the third
theorem. `mk_Sixty_four` IS A DECLARED NAME of the port: a maker of
`../decl/Target_system.v`, a value of the declared type of the machine
widths, which the port's extraction replaces by the compiler's
constructor `Sixty_four`. IN THESE THEOREMS THE EQUATION IS ABOUT THE
READER'S `machine_width`: it says that the machine width that the reader
gives is equal to that fixed maker. It is not a condition on a typing
environment of the model, and not a condition on a run of the compiler:
neither is in that premise. A 32-BIT TARGET IS OUTSIDE EVERY THEOREM
THAT HAS THE EQUATION. That is not a new limit of the model: it is the
model's decision D17, that the target has 64 bits, which is open
(`DECISIONS.md` of the model, line 61).

TEN NEW CLAIMS ABOUT THE COMPILER ARE PREMISES OF THE FIRST AND OF THE
THIRD THEOREM, one about each of the ten declared functions. THEY ARE
NOT PROVED. The second theorem has no claim.

WHAT WAS OPEN, AND WHAT THE THEOREMS SAY, EACH UNDER ITS OWN PREMISES.
The section "What the ported Simplify returns where both arguments have
one known number" says what `simplify` returns in that case: the term of
a simple that a relation of the reader relates to a number that has a
property of the reader. It makes no claim about the ten declared
functions, and so it does not say what that number is for the model's
operation. THESE THEOREMS SAY IT, FOR `op` ALONE. THE FIRST, under the
equation and the ten claims, for two compatible numbers WHOSE READINGS
ARE IN THE RANGE of the model's tagged immediates: where `op` answers a
number, every result of the model's `eval_int_arith` on what the two
numbers read as is what that number reads as. THE THIRD, under the
equation and the ten claims, for two compatible numbers, WITH NO PREMISE
ON THE RANGE: where `op` answers a number, the model's `Let` of the
operation on two arguments refines the `Let` of the constant that the
number reads as, for every typing environment of the model, every two
types of which the two numbers are the covers there (for the type of
each argument, no number is possible in the model but what its number
reads as), and every two arguments of the model that have those types,
if the types of the environment are well formed. THE SECOND has no
equation and no claim: for the six operations that are no division and
no remainder, `op`, if it returns, answers a number. A theorem that has
`simplify` with these is not here. (It is in the section "What the
ported Simplify returns where both arguments have one known number,
together with the model's refinement", after this one.)

| theorem | statement | says |
|---|---|---|
| `op_of_two_numbers_sound` | `op_of_two_numbers_statement` | THE PORT'S `op` IS SOUND FOR THE MODEL'S OPERATION ON TWO NUMBERS. For a machine width that is equal to the maker, under the ten claims, for every operation and every two compatible numbers `c1` and `c2` whose readings are in the range of the model's tagged immediates: if the call of `op` on them returns `Some e`, then EVERY RESULT of `eval_int_arith tagged_width (int_arith_op_of_port op) (value c1) (value c2)` is `value e`. Nothing is said of an answer `None`, and it is not said that the model's operation has a result |
| `op_answers_a_number` | `op_answers_a_number_statement` | UNDER NO CLAIM, at any machine width and on any two numbers: for the six operations that are no division and no remainder (`is_not_a_division`), the call of `op`, if it returns, returns `Some` of a number. It is the port's own text, which wraps what the declared function returned |
| `model_let_of_two_numbers` | `model_let_of_two_numbers_statement` | THE MODEL'S TERM. For a machine width that is equal to the maker, under the ten claims, for every operation and every two compatible numbers `c1` and `c2`: if the call of `op` on them returns `Some e`, then `e` has the property `model_let_is_the_number value op c1 c2`: for every typing environment `tenv` of the model, every two types of the model of which `c1` and `c2` are the covers (below), and every two simples of the model that have those types in `tenv`, if the types of `tenv` are well formed, the model's `Let` of the operation on the two simples REFINES the `Let` of the constant `value e` (`model_let_is_the_constant` of `FlambdaPortIntArithExactlySpec.v`). No premise asks that the two readings are in the range |

THE PORT'S SIDE. `op` of `Int_ops_for_binary_arith` of
`../Simplify_binary_primitive.v`, at the tagged immediates: the port's
own text (its lines 824 to 842). It does not use the machine width that
it is given. For each operation it calls ONE declared function of the
numbers (`Number_adjuncts.For_tagged_immediates.Num` of
`../decl/Number_adjuncts.v`, lines 3110 to 3167). For `Add`, `Sub`,
`Mul`, `And`, `Or` and `Xor` it calls `Num.add`, `Num.sub`, `Num.mul`,
`Num.and_`, `Num.or_` and `Num.xor`: each returns a number IF IT
RETURNS, and the port then wraps it in `Some`. For the signed `Div` and
`Mod` it calls `Num.div` and `Num.mod_`, and for the unsigned ones
`Num.unsigned_div` and `Num.unsigned_mod`: each returns an optional
number, if it returns, and `op` answers what it returned. THE TEN ARE
DECLARED: Rocq knows the type of each and no more. The port has a text
of the module (the ported `../Number_adjuncts.v`), and `op` does not
call it. Nothing here says that a declared function is its ported text.

THE MODEL'S SIDE. `semantics/FlambdaPrimitiveSpec.v`, `eval_int_arith`:
the model's integer operation, which answers an optional integer. THE
SPEC FILE NAMES IT AND WRITES NO SENTENCE OF IT AGAIN. It is called at
`tagged_width` of `simplify/FlambdaSimplifyArithSpec.v`, the width of
the model's tagged immediates, 63, and at the port's operation read as
the model's (`int_arith_op_of_port`). The model's division and remainder
have NO RESULT on a zero divisor (the model's decision D14). And
`simplify/FlambdaSimplifyArithSpec.v`, `let_int_arith_tagged_statement`,
its first conclusion: if, on every two numbers that are possible for the
two types (`possible_tagged_immediate`), the operation HAS NO RESULT OR
ITS RESULT IS `result`, the `Let` of the primitive refines the `Let` of
the constant `result`. The model proves that statement
(`let_int_arith_tagged`); the third theorem uses it as it is and ends
with ITS conclusion.

THE EQUATION OF THE MACHINE WIDTH: WHAT IT DOES, AND WHAT IT DOES NOT.

- THE NAME. `Target_system.Machine_width.mk_Sixty_four` is declared in
  the module `Machine_width` of `../decl/Target_system.v`, and the
  port's extraction replaces it by the compiler's constructor
  `Sixty_four` (`utils/target_system.mli`, line 52). The name with `mk_`
  is the port's, as the names of the other makers of `../decl/` are
  (`../decl/README.md`); the compiler has no such name. Rocq knows the
  type of the maker and no more: not that it differs from the two other
  machine widths of the compiler, which `../decl/` does not name. No
  file of the ported Simplify uses the maker.
- WHAT IT DOES. A claim begins `machine_width =
  Target_system.Machine_width.mk_Sixty_four -> ..`. At a machine width
  that is not equal to the maker the claim says nothing, and so it is
  true there whatever the compiler does. A theorem that has a claim as
  a premise has the equation as a premise also, and the target prints
  it: the reader of the statement sees the limit in the statement. IN
  THE FIRST AND THE THIRD THEOREM THE EQUATION DOES ONE THING ONLY: it
  lets the proof use the ten claims. The port's `op` ignores the machine
  width that it is given.
- WHAT IT DOES NOT. IT FIXES THE CASE OF THIS INTERFACE, NOT THE WIDTH
  OF THE TWO NUMBERS. The ten declared functions take no machine width.
  `value` and `compatible` stay the reader's, and nothing ties them to
  the equation. The equation alone gives no instance of a claim, and it
  does not prove that a compatible number is a number of 63 bits.
- WHY IT IS THERE. In the compiler a number has one of three forms, of
  31, 32 and 63 bits, and an operation on two numbers of one form
  computes in that form (the lines are in the table below). The model's
  operation here is at 63 bits. For the `value` and the `compatible`
  that are meant at one of the two other machine widths a claim without
  the equation WOULD BE FALSE of the compiler, by a reading: by lines
  113, 264 and 454 of `target_ocaml_int.ml` and lines 137 and 210 of
  `one_bit_fewer.ml`, if OCaml's functions of 32-bit integers are what
  their names say, the sum of the two numbers of the 31-bit form that
  read as 2^30 - 1 and as 1 reads as -2^30; and the model's sum at 63
  bits is 2^30. The four claims of the section "What is assumed"
  (`zero_is_0`, `one_is_1`, `minus_one_is_m1`, `equal_is_equality`) are
  made at every machine width: these ten are the first claims on the
  numbers that are made at one only.

THE TEN CLAIMS: EACH IS A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED.
Each is a named proposition of the Spec file and a premise of the first
and of the third theorem. None is a theorem. `value` and `compatible`
are the reader's, as in the section "What is assumed". `OP` is the
port's operation read as the model's.

| claim | the declared entry (`../decl/Number_adjuncts.v`), and the port's operation | what is assumed, after the equation of the machine width |
|---|---|---|
| `add_is_sound`, `sub_is_sound`, `mul_is_sound`, `and_is_sound`, `or_is_sound`, `xor_is_sound` | `Num.add`, `Num.sub`, `Num.mul`, `Num.and_`, `Num.or_`, `Num.xor` of `Number_adjuncts.For_tagged_immediates`; `Add`, `Sub`, `Mul`, `And`, `Or`, `Xor` | the form `result_is_sound`: on two compatible numbers `a` and `b` whose readings are in the range of `tagged_width`: if the call returns the number `c`, then `eval_int_arith tagged_width OP (value a) (value b) = Some (value c)` |
| `div_is_sound`, `mod_is_sound`, `unsigned_div_is_sound`, `unsigned_mod_is_sound` | `Num.div`, `Num.mod_`, `Num.unsigned_div`, `Num.unsigned_mod`; the signed `Div` and `Mod`, and the unsigned ones | the form `some_result_is_sound`: on the same two numbers: if the call returns `Some c`, then EVERY RESULT of `eval_int_arith tagged_width OP (value a) (value b)` is `value c` |

- WHAT THE FOUR DO NOT SAY. That the model's operation HAS a result
  where the declared function returns `Some c`: if the model has none,
  the claim holds, since there is no result to speak of. And NOTHING
  WHERE THE DECLARED FUNCTION RETURNS `None`. This weaker direction is
  what the model's first conclusion asks (no result, or the chosen
  result). It does not cover Invalid: a statement that needs a result of
  the model to exist, or that needs something of `None`, must have it
  from another premise.
- WHY `compatible`, AND WHY THE RANGE. In the compiler each of the ten
  functions of `target_ocaml_int.ml`, on two numbers of different forms,
  ends in a fatal error (its dispatch). The four of division and
  remainder of the numbers of the tagged immediates are the wrappers of
  `number_adjuncts.ml`, and a wrapper FIRST ASSERTS that the two machine
  widths are equal (lines 216 to 218): it may stop there, before the
  function under it is called. So the claims are made on the compatible
  numbers, as `equal_is_equality` is. The readings are asked to be in
  the range because the model's operation is the model's word only
  there: its unsigned reading of an integer is one only in the range.
  For the numbers that are meant every reading is in the range: the
  premise makes each claim a smaller one.
- WHAT NO CLAIM SAYS. That a call returns: a function that never returns
  has its claim. That a call does not raise, and anything of the state.
  That the number that is returned is compatible. Anything of `Num.zero`
  or of `Num.equal`, which the wrapper of the four calls in the
  compiler. NOT THAT THESE ARE THE WEAKEST CLAIMS THAT WOULD DO. NOT
  THAT THE CLAIMS ARE NOT EMPTY: no theorem here gives a `value` and a
  `compatible` that have the ten claims and a compatible number. (The
  four claims of the section "What is assumed" have such a theorem,
  `contracts_have_a_model`; these ten have none.)

THE EVIDENCE OF THE TEN: READ, WITH A BOUND. The lines are of this tree.

| file | lines, and what was read there |
|---|---|
| `middle_end/flambda2/simplify/number_adjuncts.ml` | lines 198 to 199: the numbers of the tagged immediates include `Target_ocaml_int`. Lines 200 to 291 define no `add`, `sub`, `mul`, `and_`, `or_` or `xor`, so those six are the ones of that file. Lines 216 to 229: each of the four of division is ONE WRAPPER around the function of that file: it asserts that the two numbers have the same machine width, answers none where the `equal` of the numbers answers yes on the second number and the `zero` of the machine width of the first, and otherwise answers `Some` of the result of the function |
| `middle_end/flambda2/numbers/target_ocaml_int.ml` | lines 19 to 22: a number has one of three forms, `Int31`, `Int32` and `Int63`, over a 32-bit, a 32-bit and a 64-bit integer of OCaml. Lines 264 to 265: the operations of `Int31` and of `Int63` are `One_bit_fewer.Make` of the 32-bit and of the 64-bit ones. Lines 272 to 275: the machine width of a number of the form `Int63` is `Sixty_four`, and it is so of no other form. Lines 452 to 562: each of the ten functions, on two numbers of one form, computes in that form, and on two numbers of different forms it is a fatal error. Lines 232 to 256: the 64-bit operations and shifts are those of OCaml's `Int64` (`add`, `sub`, `mul`, `rem`, `unsigned_rem`, `div`, `unsigned_div`, `logand`, `logor`, `logxor`, `shift_left`, `shift_right`, `shift_right_logical`) |
| `middle_end/flambda2/numbers/one_bit_fewer.ml` | lines 137 and 139: `sign_extend` and `zero_extend` are `shift_left` by one bit and then `shift_right` or `shift_right_logical` by one bit. Lines 210 to 214: `add`, `sub` and `mul` are `sign_extend` of the 64-bit operation. Line 217: `mod_` is the 64-bit one. Line 222: `div` is `sign_extend` of the 64-bit one. Lines 219 to 220 and 224 to 225: `unsigned_mod` and `unsigned_div` are `sign_extend` of the 64-bit unsigned operation on the `zero_extend` of each. Lines 227 to 231: `and_`, `or_` and `xor` are the 64-bit ones |

WHAT THE LINES GIVE, AND UNDER WHAT. For two numbers of the form
`Int63`, and for the reading that is meant (the integer of the 64-bit
integer that holds the number), each of the ten has the shape of the
model's sentence at 63 bits, and the four answer none only through the
wrapper. THAT IS A READING, AND NOT A PROOF. It takes each function of
OCaml's `Int64` to be what its name says, and it takes the comparison of
each shape with the model's sentence (the wrap at 63 bits against the
sign extension; the unsigned reading against the zero extension; the
least integer divided by minus one) as an argument of arithmetic that
nothing here proves. The owner of the model's statement compared, BY A
CALCULATION that it wrote, a transcription of these lines with the ten
sentences of the model, on pairs in the range, and found no difference:
that is a calculation, not a run of the compiler and not a proof.

WHO READ EACH LINE, AND WHAT IS NOT READ. Each line that the table names
was read by the writer of the file, AND BY TWO SECOND READERS, each in
its own bounds. THE OWNER OF THE MODEL'S STATEMENT read every line of
the table, and line 52 of `utils/target_system.mli`; it says that each
is as is said here. That is a reading also, and not a proof. Of the
files of the port that are named here it says nothing. THE PORT'S
REVIEWER opened lines 198 to 291 of `number_adjuncts.ml`; lines 19 to
22, 113, 232 to 256, 264 to 265, 272 to 275 and 452 to 562 of
`target_ocaml_int.ml`; lines 137 to 139 and 210 to 231 of
`one_bit_fewer.ml`; and lines 49 to 52 of `utils/target_system.mli`.
What it gives are OBSERVATIONS OF THE SHAPE OF THE SOURCE, WITH A BOUND:
not a proof that the wrap is the same, nothing of what a build links,
and not the claims for an actual `value` and `compatible`. It did not
read or run the calculation of the owner of the model's statement, and
it made no calculation and no test of its own. BOTH READINGS WERE MADE
on the files of earlier commits of this branch, and Git finds no
difference between those files there and in this tree. NO TOOL COMPARES
A CLAIM WITH THE LINES, and no new check is added for the ten. NOT READ,
BY ANY OF THE THREE: the functions of OCaml's `Int64` and `Int32`; the
`equal` and the `zero` of the numbers; what a declared entry of the port
is linked to in a build. NOT AUDITED: the arithmetic under the forms
`Int31` and `Int32`, beyond the one sum that is said above. The branches
of the dispatch for two numbers of one of those forms are in lines 452
to 562 of `target_ocaml_int.ml`, which were read.

THE TWO COVERS (`one_number_covers`), in the third theorem. The model's
first conclusion is over the numbers that are possible for the two
types. `one_number_covers value tenv ty c` says: every number that is
possible in the model for the type `ty` in `tenv` is `value c`. IT IS
WHAT THE CLAUSE OF THE PROVER GIVES, at the list of the one number `c`,
of a call of the prover that returned the known set
(`known_result_covers` of `FlambdaPortIntArithInvalidTermSpec.v`). THE
CLAUSE ITSELF IS NOT A PREMISE HERE: it is about what a call of the
prover returns, if it returns, and no theorem here has a call of a
prover. A cover is a condition inside the conclusion of the third
theorem: the reader, or a later theorem that has a run of `simplify`,
supplies it. Nothing here says that a cover holds. A cover does not say
that a number is possible: where no number is possible for a type,
every number covers it, and the model's conclusion then holds of every
constant. THAT IS WHY THE THIRD THEOREM HAS NO PREMISE ON THE RANGE: a
number that is possible in the model is in the range, and where a
reading is out of the range no number is possible for its type.

WHAT IS ASSUMED, each a premise and none a theorem. THE READER CHOOSES:
the machine width, `value` and `compatible`, as in the section "What is
assumed"; the operation and the two numbers; in the third theorem also
what is inside the property: the typing environment, the two types and
the two simples of the model. THE EQUATION OF THE MACHINE WIDTH, in the
first and the third. TEN CLAIMS THAT ARE NOT PROVED, in the first and
the third. In the first and the third: that `c1` and `c2` are
compatible. In the first: that the two readings are in the range. INSIDE
THE PROPERTY OF THE THIRD: the two covers, and the premises of the
model, as the theorems of the section "The model's term where the port's
table answers Exactly" have them (`argument_type` twice,
`types_well_formed tenv`). NOT A PREMISE: the four claims of the section
"What is assumed"; the clause of the prover; the rule of the fold;
anything of `simplify`, of a prover, of a comparison or of a set. In the
second theorem: one premise, that the operation is one of the six.

WHAT IT DOES NOT SAY. The head of the Spec file has each of these in
full.

- NOT THAT A CLAIM IS TRUE of the compiler, and not that the claims are
  not empty.
- NOT THE FORMS OF 31 AND OF 32 BITS: at a machine width that is not
  equal to the maker, the first and the third theorem say nothing.
- NOTHING OF AN ANSWER `None` of `op`: not that the model's operation
  then has no result, and not that the term is Invalid. That is the
  fourth conclusion of the model's statement and the model's decision
  D14; it is not stated here.
- NOT THAT THE MODEL'S OPERATION HAS A RESULT where `op` answers a
  number. The first theorem says what every result is, and not that
  there is one.
- NOT THAT `op` RETURNS, and nothing of a run that raises or is out of
  fuel: each statement is of the form `if_returns`.
- NOT MORE THAN ONE NUMBER ON A SIDE: the third theorem is for two types
  of each of which one number is the cover.
- NOTHING OF `simplify`, of a prover, of the set of possible results or
  of what the compiler builds: no theorem here says that the compiler's
  rewriting is right. Not that the simple that the compiler makes of `e`
  reads as the constant `value e`: that is the law
  `constants_read_as_constants` of the section "What the ported Simplify
  returns where its table answers Exactly", a premise with a name, which
  is not here.
- EVERY LIMIT OF THE MODEL'S FIRST CONCLUSION IS A LIMIT OF THE THIRD
  THEOREM: nothing of a state that satisfies the environment only with
  poison exempt (the model's decision D26); what is asked of the types
  of the environment (D32); the 64-bit target (D17); and any two simples
  of the model that have the two types are in the source. The section
  "The model's term where the port's table answers Exactly" has these.
- NOT THE SIX OTHER KINDS OF INTEGER, and not the shifts.
- That the extracted OCaml does what the Rocq text of the port says is
  not proved here.

THE PROOFS WRITE NO FUNCTION OF THE PORT'S TEXT. The first theorem is by
cases on the operation: Rocq computes the port's `op` at each, and each
case is one of the ten claims at the two numbers. The third is from the
first and one lemma of `FlambdaPortIntArithExactlyProofs.v`
(`model_constant`, the first conclusion of the model's theorem at the
port's operation read as the model's), in three cases: both readings in
the range; the second out of it; the first out of it.

WHAT THE TARGET PRINTS OF THESE THREE. The two forms, the ten claims,
the cover, the property and the model's conclusion
(`model_let_is_the_constant`) are definitions of Spec files of this
folder: the target unfolds them, and `if_returns` with them. So THE
EQUATION STANDS ELEVEN TIMES in what it prints of the first and of the
third theorem: once as the premise of the theorem, and once at the head
of each of the ten claims. THE MODEL'S NAMES ARE PRINTED BY THEIR NAMES,
in full (`OxCamlFlambda2.FlambdaPrimitiveSpec.eval_int_arith`,
`OxCamlFlambda2.FlambdaPrimitiveSpec.in_range`,
`OxCamlFlambda2Types.FlambdaSimplifyArithSpec.tagged_width`,
`OxCamlFlambda2Types.FlambdaSimplifyArithSpec.possible_tagged_immediate`,
and the model's terms): the target does not unfold a definition of the
model. Read them there. `int_arith_op_of_port` is printed by its name
also: it is no proposition. THE PREMISE OF THE SECOND THEOREM IS PRINTED
AS A `match` on the operation: `False` at `Div` and at `Mod`, `True` at
the others.

WHAT `Print Assumptions` SHOWS of the three today. Of the first and of
the third: 14 names each, THE SAME 14. Thirteen are parameters of
`decl/`: the type `Num.t` of `Number_adjuncts.For_tagged_immediates`,
the ten declared functions, the type `Target_system.Machine_width.t`
and THE MAKER `Target_system.Machine_width.mk_Sixty_four`. One is of the
kit: `ocaml_state`. Of the second: 13 names, those 14 without the
maker. THE LIST OF THE SECOND HAS ALL TEN FUNCTIONS, the four of
division and remainder too: the port's `op` names them, and the theorem
is about `op`. NO NAME OF THE MODEL IS IN A LIST: the model's theorem
that the third uses brings none. The equation, the ten claims and the
other premises stand in the statements, and the lists do not show them.
THE MAKER IN A LIST IS A DECLARED VALUE, AND NOT A CLAIM: what is
assumed with it is the equation, which is in the statement.

THE COUNT. With these three the target prints 50 theorems, where it
printed 47; of each of the 47 it prints, line for line, what it printed
before; the twenty-two older files of this folder were not touched. THE
THREE ARE NOT THE LAST OF THE TEXT: the target takes the Proofs files in
the order of their names, and the block of this file stands after the
block of `FlambdaPortIntArithTableProofs.v` and before the block of
`FlambdaPortListClaimsProofs.v`. (That was so when the three came. The
block of the pair of the section after this one now stands between
the two.)

## What the ported Simplify returns where both arguments have one known number, together with the model's refinement

`FlambdaPortIntArithTwoNumbersResultSpec.v` and
`FlambdaPortIntArithTwoNumbersResultProofs.v`. BOTH TOGETHER, where EACH
argument has ONE known number, about one run of the ported `simplify`
that returns: if `simplify` returns `r`, THERE IS AN INTEGER `result`
such that `r` is the term of a simple that reads, at `n`, as the
model's constant of the tagged immediate `result`, AND the model's
`Let` of the operation on two arguments of the model refines the `Let`
of that constant. Each of the two sections before this one says that a
theorem with the two together is not in it. THESE TWO THEOREMS HAVE THE
TWO TOGETHER.

EVERY RESULT OF THIS SECTION IS FOR THE 64-BIT MACHINE WIDTH ONLY. The
equation `machine_width = Target_system.Machine_width.mk_Sixty_four` is
a premise of both theorems, and the first premise of each of the ten
claims that they have (the section before this one has the maker and
the claims). HERE THE EQUATION SAYS TWO THINGS. It lets the proof use
the ten claims. AND, with the premise of the case on the call of the
declared `DE.machine_width`, it says that IF THAT CALL RETURNS, ITS
ANSWER IS THE MAKER. It does not say that the call is made on a run. A
32-BIT TARGET IS OUTSIDE BOTH THEOREMS. That is the model's decision
D17, that the target has 64 bits, which is open (`DECISIONS.md` of the
model, line 61).

NO NEW CLAIM ABOUT THE COMPILER IS MADE HERE, and the Spec file has no
definition but the two statements. THAT DOES NOT MEAN THAT NOTHING IS
ASSUMED. Each statement has, whole: the seven premises of
`check_of_one_number`; the claim `cross_product_of_one_number_each`;
the rule of the fold, twice; THE TEN CLAIMS of the section before this
one, each after the equation; the clause of the prover
(`known_result_covers`), twice; THE LAW `constants_read_as_constants`
between relations of the reader, WHICH NOTHING SUPPLIES; and the
premises that select the case. NONE IS PROVED, and a reader of a
theorem reads them in its statement. One premise of the case is in a
weaker form than in the section "What the ported Simplify returns where
both arguments have one known number": that the call of the port's own
operation on the two numbers, if it returns, returns `Some` of a
number, without a property of that number.

| theorem | statement | says |
|---|---|---|
| `both_of_two_numbers` | `both_of_two_numbers_statement` | BOTH TOGETHER, FOR EVERY OPERATION. For a machine width that is equal to the maker, under the seven premises of `check_of_one_number`, the claim `cross_product_of_one_number_each`, the ten claims, THE LAW `constants_read_as_constants`, and, for each of the two sets and the list of its ONE number (`c1`, `c2`, both compatible), the rule of the fold and the clause of the prover (`known_result_covers`): where the prover of each argument answers its set, each `cardinal`, if it returns, returns at most 10, the call of `DE.machine_width`, if it returns, returns `machine_width`, and THE CALL OF THE PORT'S `op` ON `c1` AND `c2`, IF IT RETURNS, RETURNS `Some` OF A NUMBER; for every typing environment `tenv` and every two types of the model that the typing environment and the types of the two arguments read as, at `n`, and every two simples `arg1_m` and `arg2_m` of the model that have those types in `tenv`, if the types of `tenv` are well formed: if `simplify` returns `r`, THERE IS AN INTEGER `result` such that there is a simple `s` of which `r` is the term and which reads, at `n`, as the model's constant `Const (Tagged_immediate result)`, AND the model's `Let` of the operation on `arg1_m` and `arg2_m` refines the `Let` of that constant under `tenv` (`model_let_is_the_constant`) |
| `both_of_two_numbers_no_div` | `both_of_two_numbers_no_div_statement` | THE SAME FOR THE SIX OPERATIONS that are no division and no remainder (`is_not_a_division`), WITHOUT THE PREMISE ON `op`: for those the port's text wraps what the declared function returned (`op_answers_a_number` of the section before this one) |

THE TWO HALVES, AND WHAT TIES THEM. Both are about one run of
`simplify` that returns.

- THE PORT'S HALF is `gives_number_both_known`, with ITS PROPERTY OF A
  NUMBER NO LONGER THE READER'S: it is `model_let_is_the_number value op
  c1 c2` of the section before this one. That theorem asks that the call
  of `op` on `c1` and `c2`, if it returns, returns a number that has the
  property. `model_let_of_two_numbers` gives the property of a number
  that `op` returned, under the equation, the ten claims and that `c1`
  and `c2` are compatible. That `op` returns `Some` of a number, if it
  returns, is a premise of the case in the first theorem; in the second
  it is `op_answers_a_number`. So the port's half gives a number `e`
  that has the property, and a simple `s` that `num_simple` relates to
  `e`, of which the result is the term.
- THE COVERS, ON THE RUN. The property of `e` asks two covers: that
  `c1` and `c2` are the covers of the two model types
  (`one_number_covers`). THE CLAUSE OF THE PROVER GIVES THEM, twice. The
  first four calls of `simplify` are `DA.denv`, `DE.typing_env` and the
  prover of each argument. The premises of the case say that each call
  of a prover, if it returns, returns the known set; and the clause says
  that a call that returned the known set has the cover, for the list of
  the one number. So on a run of `simplify` that returns, both covers
  hold. The clause is of the form `if_returns`: without a run in which
  the prover returned it gives nothing.
- THE MODEL'S HALF. With the two covers, the two arguments of the model
  that have the two model types, and the types of the environment well
  formed, the property of `e` is the model's refinement to the `Let` of
  the constant `value e` (`model_let_is_the_constant`).
- THE LAW ties the simple to the constant: `s`, which `num_simple`
  relates to `e`, reads at `n` as the model's constant of the tagged
  immediate `value e`. THE TWO HALVES ARE TIED ONLY BY THE LAW AND BY
  THE COVERS. The integer `result` of the conclusion is `value e`.

THE INTEGER OF THE CONCLUSION (`result`): WHAT IS SAID OF IT, AND WHAT
IS NOT. The conclusion says that there is one: a constant that the
simple of the result reads as, at `n`, is the constant of the model's
refinement. It does not say that the simple has no other reading:
`simple_reads` is a relation, and not a function. In the theorems of
the section "What the ported Simplify returns where its table answers
Exactly" the integer is given before the run, by a premise on the
table. Here no premise gives it: the port's `op` is in the monad, and
nothing says that two calls of it return the same number. The number
and `num_simple` are not in the conclusion. NOT SAID, by the conclusion
or by the proof: that `result` is the reading of the number that `op`
answered on this run (the rule of the fold says nothing of the calls of
the step); that `result` is a result of the model's operation on what
`c1` and `c2` read as (the model's first conclusion is for an operation
that has no result, or the chosen one); that `result` is in the range
of the tagged immediates.

THE EQUATION OF THE MACHINE WIDTH HERE: TWO THINGS, AND A CAVEAT.

- AS IN THE SECTION BEFORE THIS ONE: the equation is about the
  `machine_width` that the reader gives, it is the first premise of each
  of the ten claims, and it lets the proof use them.
- NEW HERE: THE CASE HAS THE PREMISE that the call of `DE.machine_width`
  of the environment, if it returns, returns `machine_width`. With the
  equation that says WHAT THAT CALL RETURNS, IF IT RETURNS: THE DECLARED
  MAKER, which the port's extraction replaces by the compiler's
  constructor `Sixty_four`. An environment of which that call can return
  a machine width that is not equal to the maker is not in the case. IT
  DOES NOT SAY THAT THE CALL IS MADE: the call of `DE.machine_width`
  whose answer the port's `op` is given is in the function that
  `simplify` gives the declared fold of the set of pairs; and that
  `simplify` returns, and the rule of the fold, are no evidence that the
  declared fold called that function. That premise is of the case of
  `gives_number_both_known` as it is: `DE.machine_width` is declared,
  and nothing says what it returns. It is for every state and every
  fuel, as each premise of the case.
- THE CAVEAT STANDS. `value` and `compatible` stay the reader's, and
  nothing ties them to the equation or to what the environment answers.
  The equation gives no instance of a claim, and it does not prove that
  a compatible number is a number of 63 bits.

WHAT IS ASSUMED, each a premise and none a theorem. The head of the
Spec file has each with the file that defines it. THE READER CHOOSES:
the relation `num_simple`; the numbering, the three relations of the
reading (`env_reads`, `type_reads`, `simple_reads`) and `n`; the
machine width, `value` and `compatible`; the two sets and the two
numbers; the operation and what `simplify` is given; and the model's
`tenv`, two types and two simples. CONTRACTS AND CLAIMS THAT ARE NOT
PROVED, ALL OF THE SECTIONS BEFORE: the seven premises of
`check_of_one_number` (the two contracts of `../contracts/List.v`, the
two claims on the makers, and the three claims of the section "What the
port's check returns on the set of the one number"); the claim
`cross_product_of_one_number_each`; the rule of the fold, for each set
and the list of its one number; the ten claims, each after the
equation; the clause of the prover, for each set and the list of its
one number. The clause is ONE claim about ONE declared prover, which
the port calls for both arguments at the tagged immediates. THE
EQUATION. THE LAW, a condition on three things that the reader gives:
the proof uses it at the number of the port's half, of which no premise
says that it is compatible. A CONDITION ON WHAT THE READER GIVES: `c1`
and `c2` are compatible; the typing environment and the two types read,
at `n`, as `tenv` and the two model types. THE PREMISES THAT SELECT THE
CASE: in the first theorem eight; in the second seven, and that the
operation is one of the six. Each says what one call returns IF IT
RETURNS, for every state and every fuel, and holds of a call that never
returns. THE PREMISES OF THE MODEL: `argument_type` twice and
`types_well_formed tenv`. NOT ASSUMED: the four contracts of the port's
table (this path has no call of the table); anything of a comparison;
that the two readings are in the range.

WHAT IT DOES NOT SAY. The head of the Spec file has each of these in
full.

- IT IS NOT A THEOREM THAT THE COMPILER'S REWRITING IS RIGHT. The `Let`
  is of the model, for every variable, declared kind and body of the
  model: nothing says that it is a reading of the term that the compiler
  had, nor of the one that it builds from the result. ITS SOURCE IS
  ABOUT ANY TWO SIMPLES OF THE MODEL that have the two model types in
  `tenv`: NOTHING TIES THEM TO THE `arg1` AND `arg2` THAT `simplify` WAS
  GIVEN. The reading of the simple of the result is a relation of the
  reader, tied to the port's half by a law that is a premise.
- NOT THAT `simplify` RETURNS, and not which runs take the case. No
  theorem here says which inputs of `simplify` are in the case.
- NOTHING OF AN ANSWER `None` OF `op`: not that the term is then
  Invalid. In the first theorem the premise of the case is about the
  call of `op` on `c1` and `c2` that it names, for every state and every
  fuel: where that call can return `None` the premise does not hold, and
  so a division or a remainder whose declared function returns none is
  not here. That is the fourth conclusion of the model's statement and
  the model's decision D14; it is not stated. The premise is no evidence
  that, on a run, the declared fold called its step on the pair of `c1`
  and `c2`, nor that it called its step on no other pair.
- NOT MORE THAN ONE NUMBER ON A SIDE, and NOT THE CASE IN WHICH A
  `cardinal` IS MORE THAN 10.
- NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the `dacc` that
  comes back, of `try_reify`, of the cost or of the free names.
- NOT WHAT THE SIMPLE IS: only that it reads, at `n`, as the model's
  constant. Not that it is a constant of the compiler. NOT THE CONVERSE:
  not that a result that is the term of such a simple comes from this
  case.
- NOT THAT THE MODEL'S OPERATION HAS A RESULT on what the two numbers
  read as, and not what `result` is (above).
- NOT THAT THE LAW IS TRUE of the relations that are meant; not that a
  contract, a claim or the clause is true; NOT THAT THE CLAIMS ARE NOT
  EMPTY; and not that a declared function is its ported text.
- EVERY LIMIT OF THE MODEL'S FIRST CONCLUSION IS A LIMIT OF BOTH
  THEOREMS: nothing of a state that satisfies the environment only with
  poison exempt (the model's decision D26); what is asked of the types
  of the environment (D32); the 64-bit target (D17). The section "The
  model's term where the port's table answers Exactly" has these.
- FOUR THINGS, KEPT APART, as in the sections before: the conditional
  theorem, yes; that related inputs exist, not shown; that the premises
  hold together with calls that return, not shown; that the relations
  are the converter and the replay of the model's tests, not shown.
- NOT THE FORMS OF 31 AND OF 32 BITS, not the six other kinds of
  integer, and not the shifts.
- Each statement is of the form `if_returns`: nothing of a run that
  raises or is out of fuel, and nothing of the compiler's state. That
  the extracted OCaml does what the Rocq text of the port says is not
  proved here.

THE PROOFS WRITE NO FUNCTION OF THE PORT'S TEXT. The first theorem puts
three facts about one run of `simplify` together, by the lemma for two
facts of one computation (`if_returns_both` of
`FlambdaPortIntArithInvalidTermProofs.v`: one computation, from one
state, with one fuel; it does not compare two runs). THE TWO COVERS: the
first four calls of `simplify` are passed, each prover with its answer
and the clause, and what follows them is whatever it is. The proof
names `simplify` to unfold it, and writes no line of it. THE PORT'S
ANSWER: `gives_number_both_known` at the property
`model_let_is_the_number value op c1 c2`, with
`model_let_of_two_numbers` for the call of `op`. Then the property at
the two covers is the model's refinement, and the law is used once. The
second theorem is the first, with `op_answers_a_number` in the place of
the premise on `op`.

WHAT THE TARGET PRINTS OF THESE TWO. The claims, the rule of the fold,
the clause, the law and the model's conclusion are definitions of Spec
files of this folder: the target unfolds them, and `if_returns` with
them. So THE EQUATION STANDS ELEVEN TIMES in what it prints of each
theorem: once as the premise of the theorem, and once at the head of
each of the ten claims. THE TWO CONTRACTS ARE PRINTED BY THEIR NAMES
(`SimplifyPort.contracts.List.length_is_its_text`,
`SimplifyPort.contracts.List.filter_map_is_its_text`), and THE MODEL'S
NAMES BY THEIR NAMES, in full: the target does not unfold a definition
of `../contracts/` or of the model. Read them there. THE CLAUSE IS
PRINTED TWICE, with the declared prover by its name (`unboxed_prover`
of `Number_adjuncts.For_tagged_immediates`): once with the list of
`c1`, once with the list of `c2`. The two premises of the case on the
provers are printed with the port's names `prover_lhs` and
`prover_rhs`, each of which is that declared prover by its definition
(`../Simplify_binary_primitive.v`, lines 780 and 783). THE 10 OF THE TWO
PREMISES ON `cardinal` IS PRINTED AS ROCQ'S BINARY NUMBER, as the
section "What the ported Simplify returns where both arguments have one
known number" says. THE PREMISE OF THE SECOND THEOREM THAT THE OPERATION
IS ONE OF THE SIX IS PRINTED AS A `match` on the operation: `False` at
`Div` and at `Mod`, `True` at the others.

WHAT `Print Assumptions` SHOWS of the two today: 100 names each, THE
SAME 100. They are the 99 of `gives_number_both_known` AND THE MAKER
`Target_system.Machine_width.mk_Sixty_four`, and no name more. 97 are
parameters of `decl/`; two are of the kit (`ocaml_state`,
`print_fatal_message`); one is of the ported
`Simplify_binary_primitive.v`. THE TEN DECLARED FUNCTIONS OF THE NUMBERS
ARE AMONG THE 99: the port's `op` names them, and `simplify` calls `op`.
So the ten claims bring no name that was not there, and the maker is
the one name more. NO NAME OF THE MODEL IS IN A LIST: the model's
theorem that `model_let_of_two_numbers` uses brings none. The contracts,
the claims, the rule, the clause, the law and the equation are
premises: they stand in the statements, and the lists do not show them.
THE MAKER IN A LIST IS A DECLARED VALUE, AND NOT A CLAIM: what is
assumed with it is the equation, which is in the statement.

THE COUNT. With these two the target prints 52 theorems, where it
printed 50; of each of the 50 it prints, line for line, what it printed
before; the twenty-four older files of this folder were not touched.
THE TWO ARE NOT THE LAST OF THE TEXT: the target takes the Proofs files
in the order of their names, and the block of this file stands after
the block of `FlambdaPortIntArithTwoNumbersProofs.v` and before the
block of `FlambdaPortListClaimsProofs.v`.

## A direct proof: the interface

THE FORM OF A THEOREM, ONE FOR EACH FUNCTION OF SIMPLIFY: on inputs that
read as the model's inputs, if the function returns, its result reads
as a decision that is right in the model's sense. The sections before
this one have statements case by case; they stay, and their theorems
are lemmas where they help. THE INTERFACE IS FIXED ONCE, in three Spec
files. BY ITSELF IT PROVES NOTHING ABOUT SIMPLIFY.

- THE READINGS (`SimplifyReadingsSpec.v`). A record `readings` of what
  Rocq cannot define, because it has the compiler's types as declared
  names only: a number as an integer, and which numbers fit; a set as
  the list of its contents; a simple and a type as what each reads as in
  the model, if it reads; a typing environment (the one relation); the
  type that an accumulator has for a variable. DEFINED from it, by the
  constructors that Rocq has: the reading of a primitive, of a term, of
  the inputs of a binary primitive, and of A RESULT as a decision. No
  result reads as "not known". TWO PREMISES ABOUT THE RUN are there, of
  each statement about arithmetic, and are no contracts: `width_is_64`
  (the model's decision D17, which is open), and `answer_fits`, for the
  type of each argument: the numbers that the prover answers on the run
  fit the machine. That is an invariant that nothing here checks. It is
  not made as a claim of every environment and type: a type that holds
  numbers of another width reads too.
- WHAT IS RIGHT (`SimplifyOutcomeSpec.v`, which names the model only).
  `outcome_right` is the model's `outcome_sound`, stated again branch
  for branch, so that it is reviewed as a statement; the theorem
  `outcome_right_is_the_models` says that the two say the same.
  `decision` adds the one answer of Simplify that the model's `outcome`
  has not: the term becomes another primitive, and its variable has a
  type.
- THE CONTRACTS (`SimplifyContractsSpec.v`): EVERY CLAIM ABOUT THE
  COMPILER, 42 fields in five groups (`numbers`, `sets`, `lists`,
  `makers`, `provers`). EACH IS ASSUMED: a field has a line of what it
  says and a line of evidence (read, tested, or none). A theorem takes
  the groups that its proof uses. THE TARGET PRINTS A GROUP BY ITS NAME
  (`numbers R`): what a group holds is read in that file. The claims of
  the sections before are there again: in the form that landed, in a
  stronger one where sets of any size need it (a fold runs as the fold
  of the list of the contents), or in a weaker one (the provers, under
  the model's `well_formed_input`). The head of that file has the limits
  of every theorem over them. THE TWO FIELDS OF THE PROVERS ASK MORE
  THAN SOUNDNESS of the compiler's prover: the numbers that are
  possible are by the answer of the model's prover, so the fields ask
  that the model's prover knows at least what the compiler's knows,
  where the compiler's answers a set or Invalid. THE CLAIM OF
  `DA.add_variable` LEAVES TWO CASES OUT, AND HAS TWO FIELDS. It is
  made only where the environment that the accumulator reads as is not
  bottom, and of a variable for which the accumulator has no type yet:
  a typing environment of the compiler that is bottom answers the
  bottom type for every name, and what the compiler does to a variable
  that is bound was not read. `make_variable` is for a type that shows
  no one constant. `make_variable_of_one_constant` is for a type that
  is no alias but shows one: the compiler then records an alias to the
  constant, in the place of the type. A test outside this tree, of the
  first field against the compiler, found that case; it then ran both
  fields as they stand and found no failure (the evidence of each field
  has what it ran).

`SimplifyTactics.v` has the monad's rules as lemmas, six tactics, and
two lemmas on the type that the variable of a result gets: the two
fields of `DA.add_variable` together give the accumulator a type that
every value of the type given satisfies, by two theorems of the model
(`must_be_singleton_satisfied`, `this_const_satisfied`).

THE FOUR FILES OF THE MODEL: `FlambdaModelIntArithOtherPrimitiveSpec.v`
and `FlambdaModelIntArithTheseTypedSpec.v`, each with its Proofs file.
They name the model only, and their owner is the owner of the model's
`simplify/FlambdaSimplifyArithSpec.v`, which they continue. Each head
says what its statements are and that the file moves to the model.

THE COUNT. With this section the target prints 56 theorems, where it
printed 52: one of `SimplifyOutcomeProofs.v` and three of the model's
two Proofs files.

## The arithmetic of tagged immediates is right

ONE THEOREM OF THE WHOLE FUNCTION, `simplify_arith_tagged_right`
(`SimplifyIntArithTaggedSpec.v`): `simplify` of Simplify's
`Binary_arith_like` at the integer operations of the tagged immediates.
For every reading and under the five groups of contracts: if the
accumulator, the two arguments, their two types and the term read as
the model's, the model's two `argument_type` and two `well_formed_input`
hold, the machine width of the accumulator's environment is the 64-bit
one where the call for it returns (`width_is_64`), the numbers that the
prover answers for the type of each argument fit (`answer_fits`), the
environment is not bottom, the accumulator has no type yet for the
variable of the result, and `simplify` returns, THEN ITS RESULT READS AS
A DECISION THAT IS RIGHT of the model's term of the operation on the two
arguments: the
`Let` is Invalid; or it refines the `Let` of a simple, or of the
negation or the complement of an argument; or the term stays and every
value of it has the type that the result gives its variable. FOR EVERY
ANSWER OF THE TWO PROVERS, AND FOR ANY SETS OF KNOWN NUMBERS ON WHICH
`simplify` RETURNS.

WHAT IT RESTS ON. The premises of the statement, which are not proved:
the five groups, all 42 fields. The model's lemmas, used by name:
`check_possible_results_sound` (Invalid, a constant, the other
argument), `int_arith_tagged_any`, and the three theorems of the model's
files of this folder. Of the sections before: the two theorems of the
tables (`op_lhs_unknown_sound`, `op_rhs_unknown_sound`), and lemmas of
their Proofs files for the rules of the monad. Of the interface: the
lemma of `SimplifyTactics.v` on the type that the variable gets, at
each of the four places where Simplify gives the variable a type. WHAT
THE TARGET PRINTS
UNDER `Axioms:` for the theorem: 100 names, the same 100 as for
`both_of_two_numbers`. Each is a name that Simplify's Rocq text
declares and does not define: 97 of `decl/`, two of the monad, and one
of `Simplify_binary_primitive.v`. No name of the model and no name of
this folder is in the list.

NOT COVERED, by four premises of the statement. A run on which a prover
answers a number that does not fit (`answer_fits`, twice). An
accumulator whose typing environment is bottom, and a variable of the
result for which the accumulator has a type already: the claim of
`DA.add_variable` is not made of them (`make_variable` of
`SimplifyContractsSpec.v`). Under an environment of the model that is
bottom nothing has to be kept (the model's
`bottom_refines_under_statement`).

WHAT IT DOES NOT SAY: that `simplify` returns. At three places the text
of Simplify asserts that a set of known numbers is not empty; a run in
which such an assertion fails does not return, and the theorem says
nothing of it. Not that Simplify's answer is the answer of the model's
own function: where Simplify answers the negation or the bitwise
complement of the other argument, the model's function answers that it
cannot simplify. Not what the caller does with the result. Nothing of a
run of another machine width. Where the term becomes a simple, and
where the result is Invalid, the type that Simplify gives the variable
is not read, and the theorem says nothing of it.

THE COUNT. With this section the target prints 57 theorems.

## Physical equality is right

SimplifyPhysEqualSpec.v (proof: SimplifyPhysEqualProofs.v): the whole
function simplify_phys_equal of Simplify is right. Under the readings,
the group makers and four new fields in two new groups, each ASSUMED
(the shared group accumulator, SimplifyAccumulatorContractsSpec.v: one
field, of DA.typing_env; the group physical_equality,
SimplifyPhysEqualContractsSpec.v: three fields, of
T.prove_physical_equality, Simple.untagged_const_bool and the type of
Target_ocaml_int.all_bools), if the inputs read, the prover's premises
hold, the environment is not bottom and the variable of the result is
fresh, a result that is returned reads as a decision that is right of
the model's physical equality: Proved b gives the constant (the model's
let_phys_equal_statement), Unknown keeps the term with the type of the
two booleans (the model's yields_bool_sound). Not covered: two
arguments whose types are both the alias type of the poison constant of
one kind; an accumulator whose typing environment is bottom.

THE TWO NEW FILES OF CONTRACTS. `SimplifyAccumulatorContractsSpec.v`
has the group `accumulator`, one field, which other theorems share: the
typing environment that `DA.typing_env` returns of an accumulator that
reads as an environment of the model reads as that environment.
`SimplifyPhysEqualContractsSpec.v` has the reading of the term of a
physical equality, the case that is left out, and the group
`physical_equality`, three fields. EACH FIELD IS ASSUMED, and has a line
on its evidence. The field of the prover leaves out the one case in
which the claim is known to be false of the compiler (two poison
constants of one kind and two names: the compiler tells them apart, the
model's constant has no name); that the two provers agree where they
answer `Proved` outside that case remains assumed.

WHERE A RUN OF THE MODEL'S TERM HAS NO VALUE, NOTHING IS ASKED OF THE
DECISION; the result must still read as one. A run compares tagged
immediates, imported exceptions and locations of the heap (objects with
an identity), each with the others and with an immutable allocated
value. On two immutable allocated values, and on null or poison against
anything, it has no value (the model's decision D19, which is open).

THE COUNT. With this section the target prints 58 theorems.

## Four unary primitives are right outside relations

SimplifyUnaryPrimitivesSpec.v states, of four whole functions of
Simplify_unary_primitive (simplify_tag_immediate, simplify_box_number,
simplify_is_int, simplify_get_tag), that if the inputs read as the
model's and the function returns, its result reads as a decision that is
right of the model's term of the primitive, OR, in the relational cases
(Is_int with variant_only, Get_tag where the prover does not prove an
immediate), the result holds the primitive that was given, and nothing
is said of the type that its variable gets nor of what the accumulator
has become (kept_type_not_read: NOT COVERED, the relation goes through
the meet). SimplifyUnaryPrimitivesProofs.v proves the four. The reading
of the four primitives and two new groups of contracts (unary_makers,
unary_provers) are in SimplifyUnaryContractsSpec.v; among them
add_variable_no_singleton_answer: DA.add_variable with a type of which
the model's must_be_singleton has no answer (the compiler's fatal error
"Immediates case returned wrong kind of constant") does not return. The
statements also take the shared group accumulator
(SimplifyAccumulatorContractsSpec.v). Each statement has the premises
that the accumulator's environment is not bottom and that the variable
of the result is fresh. Not here: simplify_is_null, which is relational
in every case.

THE CONTRACTS. `SimplifyUnaryContractsSpec.v` has the two groups. EACH
FIELD IS ASSUMED, and has a line on its evidence. The two fields about
the type that the accumulator has for the variable after
`DA.add_variable` and after `SPR.create_unknown` leave out an
environment that is bottom and a variable that the accumulator has
already, as `make_variable` of `SimplifyContractsSpec.v` does; the
statements show both as premises. `Tag_immediate` of an argument whose
type shows one constant is covered: there the compiler records an alias
to the tagged constant, by the interface's field
`make_variable_of_one_constant`, and every value of the primitive is
that constant.

THE MODEL'S LEMMA. `FlambdaModelIsIntProvedSpec.v` and its Proofs file
name the model only, are by the owner of the model's
`simplify/FlambdaSimplifyPrimitivesSpec.v`, and move to the model's
folder later.

THE COUNT. With this section the target prints 64 theorems: four of
`SimplifyUnaryPrimitivesProofs.v` and two of the model's Proofs file.

## The simples of a term are read right

SimplifySimpleSpec.v (proofs: SimplifySimpleProofs.v): the simples of a
term are read right. Under the readings, the shared group accumulator
(SimplifyAccumulatorContractsSpec.v) and the group simples
(SimplifySimpleContractsSpec.v: four fields, each ASSUMED, of
TE.type_simple_in_term_exn, Simple.coercion with Coercion.is_id,
List.fold_right and Name_mode.normal), a type and a simple that
simplify_simple returns, for a simple that the model's environment has,
read as the type and the canonical element that the model's
Typing_env.type_simple_in_term_exn answers at the same name mode; at
the normal mode, for a simple bound at it (a premise from the caller),
that is the model's argument_type and canonical_in_terms. The second
statement says it of simplify_simples, in Forall2 form, for the
theorems of the primitives and of the rewrites to canonical elements.
Not covered: a name that the model's environment has not, as a name of
another compilation unit, of which the compiler answers and the model,
which has one unit, does not.
SimplifySimpleContractsSpec.v transcribes the four lines of the
library's fold_right (stdlib/list.ml 131 to 134) as fold_right_text; a
CR under its head asks what notice that mixed file should carry.

WHAT IT IS FOR. Every theorem of a primitive has the model's
`argument_type` of each argument as a premise. `simplify_simple` is
the function of Simplify that reads the arguments, and these two
theorems give that premise of what it returns; a theorem that rewrites
arguments to their canonical elements takes `canonical_in_terms` from
them.

THE CONTRACTS. EACH OF THE FOUR FIELDS IS ASSUMED, and has a line on
its evidence. The field of `TE.type_simple_in_term_exn` asks that the
compiler's function agrees with the model's on what reads; the tests
compare the canonical element, not the type returned. It leaves out a
name that the model's environment has not: of a symbol of another
compilation unit that only a term names, and at one name mode of such
a variable, the compiler answers and the model does not (read, and
seen by a test outside this tree).

THE COUNT. With this section the target prints 66 theorems.

## The comparison of tagged immediates is right

ONE THEOREM OF THE WHOLE FUNCTION, `simplify_comp_tagged_right`
(`SimplifyIntCompTaggedSpec.v`): `simplify` of Simplify's
`Binary_arith_like` at the comparisons of the tagged immediates, for
BOTH FORMS of a comparison: the one that yields a boolean, and the one
that behaves as the compare functions do. It is not
`recover_comparison_primitive`. The premises are those of the theorem
of the arithmetic (the section before), with the term read in the
unit's own file. THEY ARE ALL PREMISES OF THE STATEMENT: the reading of
the inputs does not give the four of the model (`argument_type` and
`well_formed_input`, each of the two arguments), which a caller has to
show. THEN THE RESULT READS AS A DECISION THAT IS RIGHT of the model's
term of the comparison on the two arguments: the `Let` is Invalid; or
it refines the `Let` of the constant of a naked immediate; or the term
stays and every value of it has the type that the result gives its
variable. That type is the type of the naked immediates of a list.
Where both provers answer sets and neither set has more numbers than
the bound of Simplify's text (`max_num_possible_results`), the list has
the results of the comparison on the pairs. Where nothing more is
known, and where a set has more numbers than the bound, it has 0 and 1,
or -1, 0 and 1.

THE LIST COVERS THE RESULTS, AND MAY HAVE MORE. The claims about the
sets of result numbers (`result_all_bools`,
`result_zero_one_and_minus_one`, `result_set_of_list`) say which
numbers a set has, and not that it has no other. So the theorem does
not say that the list is the results exactly, nor that it is the least
list. (Of one number the model's type of the naked immediates of a list
is the alias type of that constant, and of no number the bottom type,
as the compiler's. The theorem does not say how many numbers the list
has.)

WHAT THE UNIT HAS BESIDE THE INTERFACE (`SimplifyIntCompContractsSpec.v`).
The reading of a primitive of the interface has no comparison, so the
unit reads its own term (`int_comp_inputs_read`): it is the comparison
of two simples that read as the two arguments. The reading of a result
of the interface is used as it is. A SECOND RECORD OF READINGS,
`result_readings`: the result of a comparison is a number of the
compiler's `Target_ocaml_int`, which Rocq has as a declared type that
is not the type of the numbers of the arguments. THREE NEW GROUPS OF
CONTRACTS, 11 fields, EACH ASSUMED, with a line on its evidence:
`comparisons` (the two compare functions of the numbers of the
arguments: what each returns says what the model's three-way comparison
of the two integers is, as signed and as unsigned), `results` (seven
fields: the numbers of a boolean and of -1, 0 and 1, the two sets of
them, and the compare, the set of a list and the one number of a set of
result numbers) and `result_makers` (the type of the naked immediates
of a set, and the constant of a naked immediate). No field is added to
a group of the interface; of its five groups the theorem takes four
(`sets`, `lists`, `makers`, `provers`). EACH OF THE ELEVEN WAS ALSO RUN
BY A TEST OUTSIDE THIS TREE, at the 64-bit width, on 98 numbers: none
fails. The head of the file says what that test ran and what it did
not; a test shows nothing of the other numbers, and the fields stay
assumed.

WHAT IT RESTS ON. The premises of the statement, which are not proved:
the seven groups. Four theorems of the model, of
`FlambdaModelIntCompPossibleSpec.v`, which names the model only and
moves to the model (its owner is the owner of the model's
`simplify/FlambdaSimplifyPrimitivesSpec.v`, which it continues):
`let_int_comp_tagged_none` (Invalid), `let_int_comp_tagged_one` (the
constant), `int_comp_tagged_these_typed` (the type of a list) and
`int_comp_values` (the lists of 0 and 1, and of -1, 0 and 1, have every
result). Of the interface: the lemma of `SimplifyTactics.v` on the type
that the variable gets, at each of the two places where Simplify gives
the variable a type. ONE MORE THEOREM OF THE MODEL, WHICH NO PROOF
HERE USES: `unsigned_compare_by_signs`
(`FlambdaModelUnsignedCompareSpec.v`, by the same owner; it is a mixed
file, in this folder with a question open at its head). It is the
arithmetic behind the evidence of the field
`compare_unsigned`: the order by signs, which the lines read of the
compiler have, is the order of the model's unsigned readings on two
integers in the range of the tagged immediates. The field stays an
assumption about the compiler's function. WHAT THE TARGET PRINTS UNDER
`Axioms:` for the
theorem: 89 names, each a name that Simplify's Rocq text declares and
does not define: 87 of `decl/` and two of the monad. No name of the
model and no name of this folder is in the list.

HOW THE PROOF GOES. As that of the arithmetic, on Simplify's functor at
another module of operations: the lemmas of that proof are about its
own use of the functor, so the three central ones are proved again
here. Two things are simpler: every element of the set of possible
results is a number, and the two tables always answer that they cannot
simplify. So where one argument only is known the term stays; and if
the set of known numbers reads as empty, the result is Invalid, and
then no number is possible for that argument.

NOT COVERED, by four premises of the statement, as for the arithmetic:
a run on which a prover answers a number that does not fit; an
accumulator whose typing environment is bottom; a variable of the
result for which the accumulator has a type already.

WHAT IT DOES NOT SAY: that `simplify` returns (the three assertions of
the section before are in this function too). Not that Simplify's
answer is the answer of the model's own function: for the form that
behaves as the compare functions do, the model's function gives the
variable the kind only, where Simplify gives it the type of -1, 0 and
1. Not what the caller does with the result. Nothing of a run of
another machine width. Where the term becomes a constant, and where the
result is Invalid, the type that Simplify gives the variable is not
read.

THE COUNT. This unit adds six theorems to what the target prints: one
of `SimplifyIntCompTaggedProofs.v`, four of
`FlambdaModelIntCompPossibleProofs.v` and one of
`FlambdaModelUnsignedCompareProofs.v`. The target
then prints 72 theorems.

## The unary primitives that record a kind, and the dispatcher

SimplifyUnaryKindsSpec.v states, of the unary primitives of which
Simplify records only the kind (Opaque_identity; the shared function of
the unary Int_arith and its seven instances; String_length; the seven
Num_conv from an integer kind, to an integer kind; the reinterpretation
of a tagged integer as a naked int64), that if the inputs read as the
model's and the function returns, its result reads as a decision that is
right of the model's term (the term stays with the unknown type of its
kind), OR one of three NOT COVERED parts holds, shown in the conclusion:
the term is kept and its type is not read (computed_type_not_read), the
result is Invalid (invalid_not_shown), or the term became the argument
(argument_not_shown). THESE DISJUNCTIONS DO NOT SAY WHEN THE RIGHT
DECISION HOLDS; a second statement of each function but Opaque_identity
does, with no disjunction, under the premise need_meet_answered on the
call of the prover that the function makes: from any state, wherever
that call returns, it answers Need_meet. It is asked of the prover on
each typing environment that DA.typing_env of the run's own
accumulator answers, from any state of that call (nested if_returns,
a little more than a premise on the two calls in turn); for the
reinterpretation, on the nested calls of the getters and the prover,
DA.denv, DE.typing_env and the prover, as Simplify makes
DE.machine_width between them. No premise writes two calls as one
program. For Num_conv kinds_differ is the same of the test of the two
kinds. These are not facts seen in one run, and neither says that the
call returns. It
states the dispatcher simplify_unary_primitive case by case
(unary_answer), KEEPING THE DISJUNCTIONS: for the four primitives of
SimplifyUnaryPrimitivesSpec.v and the functions of this file, the
conclusion of their statements; for every other primitive, not_covered
with the reason (through the meet; the model has not the primitive; a
lemma of the model is missing; no value in the model's machine; a
reading not given), which says nothing. No statement without
disjunction is given of the dispatcher: the seventeen are of the
functions only. SimplifyUnaryKindsProofs.v proves the 36 statements.
The reading of the five primitives and the group kind_contracts are in
SimplifyUnaryKindsContractsSpec.v. Each statement has the premises that
the accumulator's environment is not bottom and that the variable of
the result is fresh.

WHAT THE DISPATCHER'S THEOREM IS FOR. It is the list, which Rocq
checks, of what is covered of `simplify_unary_primitive` and of what is
not, with the reason for each primitive that is not. IT IS NOT A
THEOREM THAT THE DISPATCHER IS RIGHT: where its answer is `not_covered`
the conclusion is `True`.

THE COUNT. With this section the target prints 108 theorems:
thirty-six of `SimplifyUnaryKindsProofs.v`.

## The dispatcher of the binary primitives

ONE THEOREM, `binary_primitive_right` (`SimplifyBinaryPrimitiveSpec.v`),
about `simplify_binary_primitive` of Simplify: the function that calls,
by the primitive, the function that simplifies it. The statement has
the form of the one of the dispatcher of the unary primitives. UNDER
ALL THE PREMISES OF THE STATEMENT, IF IT RETURNS, ITS RESULT HAS
`binary_answer` OF THE PRIMITIVE, which is a table. For the arithmetic
of two tagged immediates, for their comparison in both forms and for
physical equality, it is the conclusion of the theorem of the function
that the dispatcher calls (the three sections before): the result reads
as a decision that is right of the model's term of the primitive on
what the two arguments read as. FOR EVERY OTHER PRIMITIVE IT IS
`binary_not_covered` WITH THE REASON, WHICH IS `True`: the theorem says
nothing of it.

THE PREMISES. THE TEN GROUPS OF CONTRACTS ARE PREMISES OF EVERY CASE:
also of physical equality, whose theorem takes three of them, and of
the cases of which nothing is said. Then, of every case: the
accumulator, the two arguments and their types read; the primitive that
Simplify is given is the binary primitive on two simples that read as
the two arguments read; the four premises of the model on the types of
the arguments; the environment is not bottom; the variable of the
result is fresh. Then those of one case (`binary_premises`): of the
premises that are not groups, each covered case has the others of its
own theorem, and not those of another case.

NOT COVERED: `recover_comparison_primitive` ANSWERING A PRIMITIVE.
Before it dispatches, Simplify asks that function whether the primitive
tests the result of a three-way comparison that it has recorded; if it
answers a primitive, Simplify goes on with that one. The premise
`recovers_nothing` says that it answers none. It is a premise only for
physical equality and for the comparison of tagged immediates that
yields a boolean. For every other primitive the text answers none, and
that is proved.

WHY A CASE IS NOT COVERED (`binary_gap`): the model has the primitive
and no theorem of this folder is about the function that Simplify
calls for it (the arithmetic and the comparison of the six other kinds
of integers, the shifts, the load from an array, the load from a
string or a bigstring), or the theorem of the dispatcher does not use
the one that is (the store in a block: `simplify_block_set_binds`, in
the section "The load and the store of a field of a block, for the
`Let`"); or the model has not the primitive
(the arithmetic and the comparison of floats, the load from a bigarray
and its alignment, the atomic load, the poke, the read at an offset).

WHAT IT RESTS ON. The three theorems, with their groups of contracts as
premises: ten groups in all (`numbers`, `sets`, `lists`, `makers`,
`provers`; `comparisons`, `results`, `result_makers`; `accumulator`,
`physical_equality`). The proof itself uses one field of `makers`:
that `Named.create_prim` returns the term of the primitive. NO NEW
READING AND NO NEW CONTRACT. WHAT THE TARGET PRINTS UNDER `Axioms:` for
the theorem: 434 names, each a name that Simplify's Rocq text declares
and does not define: 430 of `decl/`, three of the monad and one of
`Simplify_binary_primitive.v`. They are many because the text of the
dispatcher names the function of every binary primitive. No name of the
model and no name of this folder is in the list.

WHAT IT DOES NOT SAY: that `simplify_binary_primitive` returns; what
the caller does with the result. What each of the three theorems does
not cover and does not say holds here too.

THE COUNT. This unit adds one theorem to what the target prints. The
target then prints 109 theorems.

## The binding of the variable of a result

ONE THEOREM, `add_variable_starts` (`SimplifyBindingSpec.v`), about
`DA.add_variable` of Simplify: the function by which a result gives its
variable a type. It is what a theorem about a `Let` needs of that call.
The model's rules for a `Let` ask one thing of the environment that
follows it (`let_starts`, `FlambdaModelExitsSpec.v`), under three
premises: from a start under the environment of the `Let`, where the
defining expression has run in range to a value, and the value is of
the kind of the `Let`, SOME valuation starts a run under the
environment that follows, with the variable bound to the value. THE
THEOREM GIVES THAT of an environment that the accumulator returned
reads as. IT DOES NOT SAY WHICH ENVIRONMENT OF THE MODEL THAT IS. No
claim here says that what the compiler records equals an environment
that the model makes: the compiler records what it has normalised, and
a claim of equality was found false twice.

HOW IT IS SHOWN: by what the two calls of the text of `DA.add_variable`
mean. The text defines the variable in the typing environment
(`TE.add_definition`) and adds the equation of its type
(`TE.add_equation`). Of the definition, the group `definitions` says:
the environment answered reads; a valuation that satisfied the one
given, with the variable bound to a value of the kind, satisfies it;
its simples and its names are those of the model's definition; it keeps
the one given, if that one fits. Of the equation, the shared group
`environments` says that it loses no valuation. The model's rule
`let_starts_extended` makes the start from the two.

WHAT THE UNIT HAS BESIDE THE INTERFACE. Three readings, as arguments:
a name, a variable and a kind of the compiler as the model's. Two
claims of text, `binding_texts`: `DA.add_variable` and `DE.add_variable`
run as their texts. ONE GROUP OF CONTRACTS, `definitions`, 8 fields,
EACH ASSUMED, with a line on its evidence: the name of a variable; a
bound variable made at the normal mode; the kind of a type; and five
about `TE.add_definition` of a variable that the environment has not
(it reads; it loses no valuation; its simples; its names; it keeps the
environment). THE GROUP IS SHARED: the theorems about the parameters of
a handler take it too. `definition_kept` IS A LOCAL ASSUMPTION THAT THE
DEFINITION KEEPS THE ENVIRONMENT; it is not that the `Let` is right.

WHAT WAS TESTED, on 27 November 2026, outside the tree: each of the
eight fields and each of the two claims of text; none fails. The line
of evidence of each field says on which inputs. Types, simples, names,
variables and kinds were read as the model's by
`tests/semantics/types/type_converter.ml`; the typing environments by a
copy, outside the tree, of the replay of
`tests/semantics/types/provers_of_compilations.ml`; for
`definition_ok`, that a value has a type and that a valuation satisfies
an environment was decided by a program outside the tree, which nobody
but its writer has read; for the two texts, the compiler's function
was compared with the OCaml that the build extracts from the text.
`definition_kept` WAS TESTED IN PART: its line says which parts a run
reaches and which it does not. A test is no proof.

THE PREMISES THAT NO CLAIM GIVES, each shown in the statement. The
environment and the type fit (`typing_env_fits`, `type_fits`): SHOWN
AND NOT DISCHARGED, the model does not claim it of the environments of
the compiler. What the equation answers keeps the environment
(`binding_keeps`): A NEST OF PREMISES ON WHAT EACH CALL OF THE TEXT
RETURNS, each asked at every fuel and in every state of whatever the
call before it returned; it is not one trace of one run. It is a
premise and no field, since the like is known false of some meets. The
property of the valuation of a start says that the static environment
is valid and that no name under a `Get_tag` relation holds an immediate
(`good_valid`); the same of the type once the defining expression has
run in range (`type_tags_hold`); the property asked after the `Let`
holds of a valuation that an equation gives (`good_kept_by_binding`:
IT GIVES THAT PROPERTY ONLY, and not that there is a valuation, which
the claims of the definition and of the equation give). Every value of
the defining expression has the type (`runs_typed`), and the free
variables of the type may occur in terms. The variable is fresh and at
the normal name mode.

WHAT IT RESTS ON. The premises of the statement, which are not proved.
Four theorems of the model: `let_starts_extended`, `starts_parts` and
`starts_satisfies` (`FlambdaModelExitsSpec.v`) and
`type_satisfied_in_valuation` (`FlambdaModelPrimitiveRunsSpec.v`). Five
lemmas of `SimplifyApplyContProofs.v` on a function that runs as its
text, and the lemma of `SimplifyDefineVariableLemmas.v`: a file of one
lemma, which is neither a Spec file nor a Proofs file, and of which
the target prints nothing. WHAT THE
TARGET PRINTS UNDER `Axioms:` for the theorem: 173 names, each a name
that Simplify's Rocq text declares and does not define: 170 of `decl/`,
two of the monad and one of `Simplify_simple.v`. No name of the model
and no name of this folder is in the list.

WHAT IT DOES NOT SAY: that `DA.add_variable` returns (the compiler
stops where the variable is of another compilation unit or of another
kind than the type). Nothing of a variable at another name mode, and
nothing of a variable that the environment has already. Not that a
premise on what the calls return holds on a run of the compiler.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 254 before it and prints 255 with it.

## The binding of the variable of a result, with every list of outer places kept

ONE THEOREM, `add_variable_starts_fully`
(`SimplifyBindingFullySpec.v`), about `DA.add_variable` of Simplify:
the function of the section before this one. It has the premises and
the groups of claims of `add_variable_starts`, word for word, AND NO
NEW CLAIM, and it concludes more. The statement of
`add_variable_starts` follows from it (the lemma
`add_variable_starts_follows` of `SimplifyBindingFullyProofs.v`).

WHY. The way down of a term says its exits with every list of outer
places kept (`exits_shown_all`, `FlambdaModelExitsSpec.v`), and the
model's rule for the exits of a `Let` asks that the environment after
it follows it (`let_starts`) at the property that is kept. So a
statement about a `Let` needs that at every such list, OF THE ONE
ENVIRONMENT THAT ITS BODY IS RUN UNDER. `add_variable_starts` gives,
for two properties, SOME environment that follows the `Let` at the
two: an environment for each two properties, which it does not name.

WHAT IS CONCLUDED, if `DA.add_variable` returns an accumulator.
- THE RECORD OF THE USES OF CONTINUATIONS of that accumulator is the
  record of the accumulator given (`cue_of`,
  `SimplifyExprReadingsSpec.v`).
- THERE IS ONE ENVIRONMENT that the accumulator reads as, of which:
  it keeps the environment given (`typing_env_kept`,
  `FlambdaMeetKeepsSpec.v`: it fits, `typing_env_fits`; what fitted
  the environment given, was of a kind in it or was known to it, is
  so in this one); the variable may occur in terms under it
  (`in_scope_in_terms`, `FlambdaTypingEnvSpec.v`: it knows the
  variable at the normal name mode), which `typing_env_kept` does not
  give; and it follows the `Let` at the two properties with any list
  of outer places kept (`let_starts_all`), for every list that the
  environment given knows.
IT DOES NOT SAY WHICH ENVIRONMENT OF THE MODEL THAT IS, nor that
`DA.add_variable` returns.

TWO DEFINITIONS are in `SimplifyEnvironmentAfterSpec.v`, a file of
definitions with no statement. THE CONCLUSION NAMES ONE,
`let_starts_all`: `let_starts` at the two properties with a list of
outer places kept (`within_all`), for every list that the environment
knows (`outers_known`). IT DOES NOT NAME THE OTHER,
`knows_names_of tenv tenv'` (the environment `tenv'` knows every name
that `tenv` knows, at any name mode): that is the fourth part of
`typing_env_kept`, which the conclusion has, and the proof uses it of
the environment with the variable defined. The two are apart so that
the units that follow the binding take them without the statements of
a `Let`.

HOW IT IS SHOWN. The proof of `add_variable_starts` makes its
environment from the claims of the definition and of the equation
BEFORE it uses the three premises on the two properties
(`good_valid`, `type_tags_hold`, `good_kept_by_binding`); so that one
environment serves every two properties that have them. Each step
keeps what the environment before it knew and which simples may
occur in terms, and the definition is at the normal name mode (the
model's lemma `add_variable_definition_in_scope`); and the text of
`DA.add_variable` changes the environment of the accumulator and
nothing else of it. With a list of outer places kept, the three
premises hold of the properties with the list kept: such a property
has no more starts than the property; and where the valuation of a
start with the variable bound is extended, the list is kept (the
model's `within_all_defined` and `within_all_extended`). THE THREE
PREMISES ARE ASKED OF THE TWO PROPERTIES GIVEN, not of the properties
with a list kept.

THE PREMISES are those of `add_variable_starts`: the section before
this one says each, and what was observed of them on test calls.

REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of
`environments` (coverage and conditions: the input environment, which
fits, with its one variable in its own cache, the name and the type of
the equation, and a faithful reading of the modes of the environment
answered), which fails as specified in its entry (the section "Claims
that do not hold of the compiler"). A reading outside an entry's
coverage and conditions is not classified by that entry; another entry
may still apply.

ON RUNS: reach not shown. By a count outside this tree (version 7 of the
table of reach, row add_variable_starts), on runs of Simplify on the
tree's test units the premises that it checks hold together on 12021 of
the 12473 calls of `DA.add_variable` that it checked (of 15493;
`type_fits` and `binding_keeps` in part). On the others the environment
or the type does not read as one of the model's. It does not check
`runs_typed` nor the three premises on the two properties.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 516 before it and prints 517 with it.

## The binding of the variable of a result, with what may occur in terms

ONE THEOREM, `add_variable_keeps_terms` (`SimplifyBindingTermsSpec.v`),
about `DA.add_variable` of Simplify: the function of the two sections
before this one. ITS STATEMENT IS THAT OF `add_variable_starts_fully`
WITH ONE THING MORE IN ITS CONCLUSION, and that statement follows from
it. It has the premises and the groups of claims of that statement, word
for word, AND NO NEW CLAIM.

WHAT IS MORE. Of the ONE environment that the accumulator returned reads
as: every simple that may occur in terms under the environment given may
occur in terms under it (`terms_kept`: the environment has it at the
normal name mode). The statement of `add_variable_starts_fully` says
that the environment keeps the one given (`typing_env_kept`, which
speaks of names at any mode) and that the variable of the binding may
occur in terms; it does not say this of the simples that the environment
given has.

WHY. A statement of the way down of a term tells, of the environment of
each new use of a continuation, that it keeps the environment at the
entry and that what may occur in terms under that one may occur in terms
under it. A `Let` has it of the uses of its body from the environment
that the body is run under; so it needs the same from the environment
given to that one. IT IS SAID OF THE SAME ENVIRONMENT as the other parts
of the conclusion: so the statement is said again whole, and not as a
statement of this part alone.

WHICH STATEMENT TO TAKE. This one, where what may occur in terms is
needed after the binding. It concludes all that
`add_variable_starts_fully_statement` concludes.

WHAT IT DOES NOT SAY: which environment of the model the accumulator
reads as; that `DA.add_variable` returns.

THE PREMISES are those of `add_variable_starts_fully_statement`, which
are those of `add_variable_starts_statement`, word for word: the section
"The binding of the variable of a result" says each, and what was
observed of them on test calls.

REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of
`environments` (coverage and conditions: the input environment, which
fits, with its one variable in its own cache, the name and the type of
the equation, and a faithful reading of the modes of the environment
answered), which fails as specified in its entry (the section "Claims
that do not hold of the compiler"). A reading outside an entry's
coverage and conditions is not classified by that entry; another entry
may still apply.

ON RUNS: reach not shown. By a count outside this tree (version 10 of
the table of reach, row add_variable_starts), on runs of Simplify on the
tree's test units the premises that it checks hold together on 12021 of
the 12473 calls of `DA.add_variable` that it checked (of 15493;
`type_fits` and `binding_keeps` in part). On the others the environment
or the type does not read as one of the model's. It does not check
`runs_typed` nor the three premises on the two properties.

HOW IT IS SHOWN. The proof is the proof of `add_variable_starts_fully`,
line for line, with one part more. The claims of the definition and of
the equation say that the simples that may occur in terms under the
environment returned are those of the model's environment with the
variable defined at the normal name mode; and the definition of a
variable takes no simple away (the lemma `defined_keeps_terms` of
`SimplifyBindingTermsProofs.v`: a variable by the model's
`add_variable_definition_in_scope`; a symbol, because the definition
does not change the symbols that are defined; a constant may occur under
every environment).

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 544 before it and prints 545 with it.

## What a result gives the `Let`

WHY A SECOND FORM OF CONCLUSION. The theorems of the functions on a
primitive conclude that the result reads as a decision that is right of
a `Let` (`decision_right`, `SimplifyOutcomeSpec.v`). The model's rules
for a `Let` (`FlambdaModelExitsSpec.v`) speak of RUNS of the defining
expression, and the model has no rule from the first to the second.
`SimplifyResultBindsSpec.v` says what a result gives those rules. IT
HAS NO THEOREM: definitions, and one group of two claims.

`result_binds`, of a result, the defining expression `d` of the `Let`,
its variable and its kind. A result that is Invalid: `d` has no value
(`never_runs`), so the `Let` goes wrong. A result with a term: the term
reads as some `d'`, `d` runs as `d'` (`runs_as`), and the accumulator
of the result reads as SOME environment that follows the `Let`
(`let_starts`): from a start, where `d` has run in range to a value of
the kind, a run starts under it with the variable bound. A RESULT THAT
IS REWRITTEN IS REJECTED: `result_binds` is false of it. It is not a
case that is left uncovered. THE TYPE OF THE VARIABLE IS NOT READ BACK,
and no environment of the model is named: the section before this one
says why.

THE TERM OF A RESULT (`result_term_reads`): a simple, or a primitive
that reads in one of four ways, side by side: as the interface reads
it; as one of the three binary primitives of the theorems (the
arithmetic and the comparison of tagged immediates, physical equality);
as a unary primitive of `SimplifyUnaryContractsSpec.v`; as one of
`SimplifyUnaryKindsContractsSpec.v`. No other term reads.

THE FLAG `try_reify` IS NOT IN `result_binds`: a result gives the `Let`
the same with either value of it. `does_not_reify` IS A CONDITION ON
THE CONSTRUCTOR AND ON THE FLAG, and no more: the result is not
rewritten, and is Invalid or has the flag false, so that it asks for no
reification. Of an Invalid result the flag is not constrained. WHAT THE
FUNCTION THAT TAKES THE RESULT THEN DOES IS NOT SAID: a file of
definitions proves nothing of it.

ONE GROUP OF CONTRACTS, `result_flags`, 2 fields, EACH ASSUMED, each
with a line of evidence, and each tested outside the tree. THEY SPEAK
OF A RESULT THAT IS `Simplified`: where the result of
`Simplify_primitive_result.create` is one, its flag is the flag given;
where the result of `create_unknown` is one, its flag is false. THE TWO
FIELDS ALONE DO NOT EXCLUDE A `Rewritten` RESULT: of one they say
nothing. A proof has that from the claims of the other files on those
two functions, which do not speak of the flag.

THE PREMISES ON THE BINDING, IN ONE FORM (`binds_premises`): what the
theorem of the binding asks and no claim gives, for every theorem that
concludes `result_binds`. The variable of the result reads at the
normal mode, and the environment has it at no mode. The environment is
well formed and fits (`typing_env_fits`: SHOWN BY NO THEOREM). What the
equation of the variable answers keeps the environment
(`binding_keeps`), ASKED FOR EVERY TYPE THAT READS AS ONE THAT THE
FUNCTION MAY GIVE THE VARIABLE AND FOR NO OTHER: it is a family of
premises, one for each such type, and not what one call was seen to
do; each is a nest of premises on what the calls return, and not one
trace of a run. The
property of the valuation is valid (`good_valid`) and is kept by the
binding (`good_kept_by_binding`, at the kind; it gives that property
only). Which types a function may give is an argument of the form.

THE COUNT. This file adds no theorem to what the target prints.

## A witness for the premises on the model's side

FIVE THEOREMS (`SimplifyBindsWitnessSpec.v`). A WITNESS, NOT A RESULT
ABOUT SIMPLIFY: four are lemmas about the model alone, proved under no
claim, and one only rearranges the premises on the binding in two
sides. NO THEOREM HERE ESTABLISHES A PREMISE OF THE SIDE ON CALLS. WHY
THEY ARE HERE: the
theorems that carry a result to its `Let` are under premises that no
theorem shows, and a premise that nothing can satisfy makes a theorem
that says nothing. These five show that the premises that are about
the model are satisfied together, of two closed instances.

THE TWO SIDES. `binds_premises` (`SimplifyResultBindsSpec.v`) has seven
conjuncts. Two are about what calls return (`binds_calls_side`: the
variable reads at the normal mode; `binding_keeps`, a nest on what the
calls of the text of `DA.add_variable` return). Five are about the
model alone (`binds_model_side`: the environment has not the variable;
it is well formed; it fits, `typing_env_fits`; `good_valid`;
`good_kept_by_binding`). `binds_premises_split` says that the premises
are those two sides and no more.

THE PROPERTY. `valid_with_tags`: the static environment is valid, and
no name under a `Get_tag` relation of the environment holds an
immediate. With it before and after the `Let`, the two premises on the
property hold of every environment, every variable, every kind and
every defining expression (`property_side_holds`): FOR THIS PROPERTY
THEY ARE THEOREMS, and a caller that takes it owes neither.

THE ARGUMENTS. `argument_side` is what the theorems ask of an argument
and of its type on the model's side. Every constant has it under every
environment whose types are well formed, with the type of that one
constant and at the kind of the constant (`constant_side`).
`argument_typed`, in it, is the model's account of the type that
Simplify has for an argument; it is no proof of which type Simplify
returned.

THE TWO INSTANCES. `model_side_at_start`: the environment that knows
nothing; any variable for the result, any defining expression and any
kind; two tagged immediates, any two numbers, and any constant.
`model_side_with_a_variable`: the environment in which one variable is
defined, of the kind of values and at the normal name mode; another
variable for the result; the variable of the environment and a tagged
immediate, and any constant. OF EACH, IN ONE STATEMENT: the model's
side of the premises on the binding, with the property; the side of
each argument; the types of the environment are well formed; the types
of the first two arguments are not two poisons of one kind; AND A
START EXISTS under the environment with the property, so the premises
that begin from a start are not true for want of one.

WHAT THEY DO NOT SHOW. That the premises hold of an environment that
Simplify builds: `typing_env_fits` is shown of the two environments of
the instances only, and of no environment with an equation, an alias,
a symbol or a relation. That the premises on the calls hold: what can
hold of a declared call is seen on test calls of the compiler's
functions, on states built by hand, and the head of each Spec file of
a theorem for a `Let` says what was seen; a test decides parts of
them on the test calls tried and on no other. NO JOINT INSTANCE HAS
BEEN ESTABLISHED, HERE OR BY THE TESTS: none is shown to have all the
premises of a theorem for a `Let` at once. That the premises of the
theorem of the binding that are about a
run of the defining expression and a type hold (`runs_typed`,
`type_tags_hold`): they are not in `binds_premises`.

WHAT THEY REST ON. Of the model: that the environment that knows
nothing has the invariant, has types that are well formed and is
kinded, and that the definition of a variable keeps each
(`FlambdaTypingEnvInvariantSpec.v`, `FlambdaTypingEnvKindedSpec.v`);
`create_satisfied`; and `starts_always`, `starts_defined`,
`tags_create` and `tags_defined` (`FlambdaModelExitsSpec.v`). WHAT THE
TARGET PRINTS UNDER `Axioms:`: for `binds_premises_split`, 106
names, each a name that Simplify's Rocq text declares and does not
define (105 of `decl/` and one of the monad): they are the types that
the statement names, and no claim.
For each of the four others: `Closed under the global context`.

THE COUNT. This unit adds five theorems to what the target prints. The
target printed 342 before them and prints 347 with them.

## The binary primitives, for the `Let`

FOUR THEOREMS, each about a function of Simplify that has a theorem
already, and each with the conclusion of the section before this one
(`result_binds` and `does_not_reify`) in the place of `decision_right`:
`simplify_comp_tagged_binds`, `simplify_arith_tagged_binds`,
`simplify_phys_equal_binds` and, over the three,
`binary_primitive_binds`, the dispatcher. THE FIRST THEOREMS STAY. They
read the result as a decision, BY ITS CONSTRUCTOR: where the term stays
or becomes another primitive, the decision has the type that the
variable gets; where the result is Invalid or becomes a simple (a
constant, an argument), no type is read. These say what the `Let`
needs. Each new proof goes the way of the first one, step for step.

WHAT THE CONCLUSION IS. The result is Invalid and the primitive has no
value; or the result has a term that reads as SOME term of the model,
the primitive runs as that term, and the accumulator of the result
reads as SOME environment that follows the `Let` (`let_starts`: from a
start under the environment given, where the primitive has run in
range to a value of the kind, a run starts under it with the variable
bound to the value). And `does_not_reify`: the result is not rewritten,
and it is Invalid or its flag is false. Where the primitive has no
value, the two obligations on the run and on the start are empty, AND
NO OTHER, FOR AN OK RESULT (a result with a term): its term still
reads, its accumulator still reads as an environment, and its flag is
false. FOR AN INVALID RESULT `result_binds` asks only that the
primitive has no value (`never_runs`): no reading of data, and the
flag is not constrained.

WHAT CHANGES IN THE PREMISES, in all four. The type of each argument is
asked by `argument_typed` (`FlambdaModelPrimitiveRunsSpec.v`), which
asks less than `argument_type`: the type may be that of a simple of
which the argument is the canonical element. NO PREMISE says that the
environment is not bottom, and none reads the type of the variable of
the result: the claim `make_variable` about `DA.add_variable` is not
used. In its place the theorem of the binding (`add_variable_starts`)
is used, and its premises that no claim gives are ONE premise of each
statement, `binds_premises` (the section before this one): the variable
of the result reads as the model's variable at the normal mode; the
environment is well formed, has not the variable, and fits
(`typing_env_fits`: SHOWN, NOT DISCHARGED); the property of the
valuation is valid (`good_valid`) and is kept by the binding
(`good_kept_by_binding`); and what the equation of the variable answers
keeps the environment (`binding_keeps`: a nest of premises on what the
calls return, not one trace of a run), ASKED FOR THE TYPES THAT THE
FUNCTION MAY GIVE THE VARIABLE AND FOR NO OTHER: the naked immediates
of a list for the comparison and for physical equality; for the
arithmetic, the tagged immediates of a list, any tagged immediate, and
the alias type of one of the two arguments (`arith_result_type`).

THE ARITHMETIC HAS TWO MORE PREMISES. Where the operation is one of
its arguments (as an addition of 0), Simplify gives the variable the
alias type of that argument. For that type the theorem of the binding
needs that the argument is of the kind of the values and may occur in
terms. So the statement asks that the type of each argument is of the
kind of the values (a caller has it from the check of the kinds of the
arguments). That the argument may occur in terms is no premise: in a
well-formed environment it follows from `argument_typed`, by a lemma of
the model (`FlambdaModelArgumentInTermsSpec.v`). ONE NEW GROUP,
`alias_types`, 1 field, ASSUMED and tested outside the tree: the alias
type that Simplify makes there reads as the model's alias type at the
kind of the values.

PHYSICAL EQUALITY takes the group `unary_makers`
(`SimplifyUnaryContractsSpec.v`) for ONE field of it, `type_this_bool`:
the type that Simplify gives the variable where the prover proves a
boolean reads as the model's type of that one number.

WHAT THE TEXT OF SIMPLIFY DOES, WHICH THE CONCLUSIONS DO NOT ENCODE.
Of an Ok result (a result with a term) `result_binds` says that its
term reads as SOME term of the model; it does not say which. Of an
Invalid result it asks only `never_runs`. By the text, the result of
the comparison is Invalid, or has the constant of a naked immediate,
or the comparison given. That of the arithmetic is
Invalid, or has a constant, one of the two arguments, the negation or
the complement of one of them, or the operation given. That of
physical equality has the term given, or a constant where the prover
proves a boolean `b`: the constant of `b` for the test of equality and
that of `negb b` for the test of inequality. The text makes no Invalid
result of physical equality; the conclusion does not exclude one. A
SEPARATE FACT OF THE TEXT, about the flag: where one of these functions
makes a result with a term, it gives the flag `try_reify` false, and
`result_flags` says that the result has the flag given.
`does_not_reify` asks the flag false of a result with a term only; of
an Invalid result the flag is not constrained.

WHAT THEY REST ON. The premises of each statement, which are not
proved. The theorem of the binding. Of the model: the facts on the runs
of the three primitives (`FlambdaModelPrimitiveRunsSpec.v`), that the
types of the results fit every environment
(`FlambdaModelResultTypesFitSpec.v`), that the alias type of an
argument fits and that the argument may occur in terms
(`FlambdaModelArgumentFitsSpec.v`, `FlambdaModelArgumentInTermsSpec.v`),
and what a value of an alias type and of the type of the two booleans
is. The lemmas of the first proofs on the sets of possible results and
on the tables. WHAT
THE TARGET PRINTS UNDER `Axioms:`, each a name that Simplify's Rocq
text declares and does not define: 215 names for the comparison, 226
for the arithmetic, 208 for physical equality and 563 for the
dispatcher. No name of the model and no name of this folder is in a
list.

WHAT THEY DO NOT SAY: that a function returns; which term an Ok result
has; which type the variable of the result has (the first theorems say
it where their decision has a type); what the caller does with the
result. Nothing of a run on which a prover answers a number
that does not fit, of `recover_comparison_primitive` answering a
primitive, or of a primitive that the dispatcher's table does not
cover.

THE COUNT. This unit adds four theorems to what the target prints. The
target printed 255 before them and prints 259 with them.

## `simplify_primitive`, at a binary primitive

ONE THEOREM, `simplify_prim_binary_binds`
(`SimplifyPrimitiveBinaryBindsSpec.v`), about `simplify_primitive` of
Simplify (`Simplify_primitive.v`) where the primitive is a binary one.
It is the function that calls the dispatcher of the binary primitives.
THE CONCLUSION IS THAT OF THE DISPATCHER (`binary_binds_answer`, the
table of the section before this one), SAID OF THE MODEL'S TERM OF THE
PRIMITIVE ON THE ARGUMENTS THAT THE TERM HAS. The dispatcher's theorem
says it of the term on the canonical elements that Simplify puts for
the arguments; the model's `prim_canonical_runs` says that the two
terms run the same.

WHAT THE TEXT DOES there, and what the proof has of each step. It reads
the name mode of the variable of the result (a premise: the normal
one). It simplifies each argument (`S.simplify_simple`, a declared
call: it runs as its text, and the theorem of `SimplifySimpleSpec.v`
gives the type of the argument and its canonical element). It tests
the kind of each type against the kind that the primitive takes
(`arg_kind_mismatch`). WHERE A KIND DIFFERS: with the checks of kinds
on (`Flambda_features.kind_checks ()`) THE COMPILER STOPS WITH A FATAL
ERROR, and the theorem says nothing; with them off the result is
Invalid, and the primitive has no value, by the model's
`kind_mismatch_never_runs`. It looks the primitive up among the common
subexpressions (`try_cse`); where none is found it MAY record the
primitive there: it records one that is eligible, and otherwise
returns the accumulator unchanged. The accumulator may change; its
typing environment does not (three claims of text, and a proof). It
calls the dispatcher (a declared call: it runs as its text).

THE PREMISES ARE NESTED RETURNS ON CALLS, and none writes two calls as
one program. Outside the nest: the accumulator reads; the two arguments
read, and the model's environment has each at the normal mode; the
types of the environment are well formed; the variable of the result
reads at the normal mode. `cse_finds_nothing`, a nest of every fuel
and every state at each call, and not of one run: under what the two
calls of `S.simplify_simple` return, `apply_cse` of the text answers
none.
NOT COVERED, SO: EVERY PRIMITIVE THAT THE COMMON SUBEXPRESSIONS HAVE.
How often Simplify on a term finds one is not known: no count of that
exists (on the test calls below, on states built by hand, the check
that `apply_cse` answers none failed on 1 of 7512).
`premises_after_cse`: under those two returns and under the
return of `try_cse` of the text, the premises of the case of the
dispatcher (`binary_binds_premises`, with `binds_premises` for the term
at the canonical elements and `recovers_nothing`), of the accumulator
that `try_cse` returned. They are asked only for readings that the
theorem has shown: each type is the type of its argument, each simple
its canonical element, and each type is of the kind that the primitive
takes. So the two premises of the arithmetic on the kinds are given to
a caller, not asked of it. THAT THE ENVIRONMENT FITS (`typing_env_fits`)
IS SHOWN BY NO THEOREM. Each premise of a nest is of every fuel and
every state at its call: it is not one trace of one run.

TWO NEW GROUPS OF CLAIMS, 8 CLAIMS, EACH ASSUMED, each with a line of
evidence. `primitive_texts`, 5: `S.simplify_simple`, the declared
dispatcher, `DA.map_denv`, `DA.merge_debuginfo_rewrite` and `DE.add_cse`
run as their texts. `primitive_checks`, 3: `K.equal` answers true
exactly of two kinds that read as one; the kinds that
`P.args_kind_of_binary_primitive` returns for a primitive that reads
are those that the model's primitive takes; the kit's physical equality
of two simples answers true only of one simple.
WHAT WAS TESTED, on 27 November 2026, outside the tree: each of the
eight claims; none fails, and the line
of evidence of each says on which inputs. For a claim that a function
runs as its text, the compiler's function was compared with the OCaml
that the build extracts from the text, on the same inputs (the whole
dispatcher on 35383 inputs). A test is no proof.

THE TEST OF THE KINDS, BY A THEOREM. What an answer of
`arg_kind_mismatch` means is the theorem `arg_kind_mismatch_answer`
(`SimplifyArgKindMismatchSpec.v`), a statement about Simplify's own
Rocq text: if the function answers that a kind differs, a run of the
test of the kind of some argument returned that two kinds differ; if
it answers that none differs, for every argument a run of the test
returned that they are equal. THAT THEOREM IS UNDER FOUR PREMISES,
WHICH THIS STATEMENT TAKES AS IT HAS THEM: three contracts of the kit
(a read of a reference after it is made, and after it is written,
returns the value; `List.iter` runs as its text) and one group of
claims about the compiler, `writes_no_reference`, 3 fields: of each
call of a test, a reference that holds a value holds it still when the
call has returned or raised (it is not that the call writes nothing).
WHAT `arg_kind_mismatch` ANSWERS IS NOT ASSUMED IN THIS UNIT: it is
that theorem. The claims that a function runs as its text, and the
contracts of the kit, remain assumptions. THE FALLBACK, if one of the
four is found
false in a case, is written in the Spec file (`mismatch_not_found`, a
premise that the statement does not take): with it in the place of the
four, a run on which a kind differs is not covered,
`kind_mismatch_never_runs` is not used, and the two premises of the
arithmetic on the kinds are asked.

REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
`make_constant_of_number` and `make_zero` of `makers`;
`make_naked_constant` of `result_makers`; `make_bool_constant` of
`physical_equality`; `num_minus_one` of `numbers`, which cannot all hold
of the compiler, with no condition on the reading (the section "Claims
that do not hold of the compiler").

ON RUNS: reach not shown (the parts of the premises that a run can
decide hold together on states built by hand, in calls of
`simplify_primitive` and not in a run of Simplify on a term:
`t55_witness_primitive.txt`, outside the tree).

WITNESSES THAT PREMISES CAN HOLD, OF THE MODEL'S SIDE. A WITNESS OF
THE SIDE ON CALLS, AND ONE OF ALL THE PREMISES TOGETHER, IS NOT YET
ESTABLISHED. The premises that are about the model (the model's side
of `binds_premises`, the types of the environment, each argument at
the normal mode): PROVED TOGETHER of two closed instances
(`SimplifyBindsWitnessSpec.v`). The premises on what calls return
(`cse_finds_nothing`, the nest of `premises_after_cse`): PARTS OF THEM
SEEN ON TEST CALLS, which are calls of the function on states built by
hand, and not runs of Simplify on a term.
Tested, outside the tree, on 27 November 2026: 7512
calls of `simplify_primitive` (2 accumulators, the 24 primitives that
read, two simples of the kind of values from a pool of 12 or 13). The
two calls of `S.simplify_simple` returned on all; the call of
`apply_cse` answered none on 7511; ON 7491 TEST CALLS, AT ONCE, the
call of `apply_cse` answered none, `try_cse` answered an accumulator,
every part of `premises_after_cse` that a call can decide held of it,
and `simplify_primitive` returned. THAT IS NOT `cse_finds_nothing` NOR
`premises_after_cse`, which are of every fuel and every state. The 21
others: 20 where a comparison is recovered, and 1 where the check that
`apply_cse` answers none failed (the test seeds there a primitive that
the common subexpressions have; ITS OUTPUT DOES NOT TELL A HIT FROM AN
EXCEPTION). DECIDED IN PART ONLY: `typing_env_fits` and
`binding_keeps`. NOT FOR A TEST CALL: `good_valid`,
`good_kept_by_binding`.
`apply_cse` and `try_cse` are not exported: the test ran the
compiler's lines, copied by a script.
TEST CALLS, HOWEVER MANY, DO NOT PROVE A PREMISE THAT IS OF EVERY FUEL
AND EVERY STATE: they show that the parts of it that a call can decide
held on the calls tried.

WHAT IT RESTS ON. The premises of the statement, which are not proved.
The theorems `simplify_simple_right`, `binary_primitive_binds` and
`arg_kind_mismatch_answer`. Of the model: `kind_mismatch_never_runs`
(`FlambdaModelKindMismatchRunsSpec.v`), `prim_canonical_runs` and three
facts on the type of an argument (`FlambdaModelPrimitiveRunsSpec.v`),
`starts_satisfies` (`FlambdaModelExitsSpec.v`). The claim `kind_of_type`
of the group `definitions`. WHAT THE TARGET PRINTS UNDER `Axioms:` for
the theorem: 618 names, each a name that Simplify's Rocq text declares
and does not define: 608 of `decl/`, 8 of the monad (among them the
four of a reference, and physical equality), one of `Simplify_simple.v`
and one of `Simplify_binary_primitive.v`. No name of the model and no
name of this folder is in the list.

WHAT IT DOES NOT SAY: that `simplify_primitive` returns; anything of
`simplify_primitive` at a primitive that is not binary; what the caller
does with the result. What the dispatcher's theorem does not cover is
not covered here.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 347 before it and prints 348 with it.

## `simplify_named`, at a binary primitive

ONE THEOREM, `simplify_named_binary_binds`
(`SimplifyNamedBinaryBindsSpec.v`), about `simplify_named` of Simplify
(`Simplify_named.v`) where the defining expression is a binary
primitive and the pattern binds one variable at the normal name mode.
It is the function that calls `simplify_primitive` and makes of its
result what the function of the `Let` takes. THE CONCLUSION
(`named_binds`), WHERE THE PRIMITIVE READS (`binary_primitive_reads`
answers a primitive of the model): the answer is not Rewritten, and it
is Invalid, and the primitive has no value; or it is a result of which
TWO DECLARED GETTERS are read. IF `bindings_to_place` RETURNS, it
returns ONE binding, which keeps the pattern given, with a term that
reads as SOME term of the model that the primitive runs as (`runs_as`)
and with the defining expression given as its original. IF `dacc`
RETURNS, it returns an accumulator that reads as SOME environment that
follows the `Let` (`let_starts`: from a start under the environment
given with the property of valuations, where the primitive has run in
range to a value of the kind, a run starts under it with the variable
bound to the value). EACH OF THE TWO IS OF EVERY FUEL AND EVERY STATE:
two separate statements; neither getter is said to return, the two
are not one trace, and it is not said that `simplify_named` calls
them. OF A PRIMITIVE THAT DOES NOT READ THE CONCLUSION IS
TRUE AND SAYS NOTHING. The model's term is the primitive ON THE
ARGUMENTS THAT THE TERM HAS. Of an Invalid answer nothing is read.
WHICH OPERATIONS THE ANSWER COUNTS AS REMOVED IS NOT SAID.

WHAT THE TEXT DOES there, and what the proof has of each step. The
pattern is at the normal mode and is one variable (a premise,
`pattern_binds`, on the declared calls). The cost of specialization is
noted in the accumulator (`DA.map_denv` with
`DE.map_specialization_cost`): it changes the accumulator and not its
typing environment (two claims of text, and a proof). The debugging
information is completed (a declared call, of which nothing is
needed). `simplify_primitive` is called (a declared call: it runs as
its text, and `simplify_prim_binary_binds` says what its result is). A
result that is Invalid gives the answer Invalid. For a result with a
term: where the checks of invariants are on and the variable is not in
the environment of the result, THE COMPILER STOPS WITH A FATAL ERROR;
the statement is of a call that returns, so it holds of that run and
says nothing of it. The flag `try_reify` of the result is false
(`does_not_reify`), so the binding is kept as the result has it. UNDER
THE PREMISES, AND WHERE THE PRIMITIVE READS, THE BRANCH THAT REIFIES IS
NOT REACHED. `simplify_named`
runs that under a handler of the fatal error, which raises the error
again (the group `library`), then counts the operations removed (a
function of the text, of which nothing is needed).

TWO NEW GROUPS OF CLAIMS, 4 CLAIMS, EACH ASSUMED, each with a line of
evidence. `named_texts`, 2: `simplify_primitive` and
`DE.map_specialization_cost` run as their texts; THE FIRST IS THE WHOLE
OF `Simplify_primitive.v`, for a primitive of every arity.
`named_results`, 2: of what `Simplify_named_result.create` returns,
`bindings_to_place` returns the list of the one binding given, and
`dacc` the accumulator given.
WHAT WAS TESTED, on 27 November 2026, outside the tree: each of the
four claims; none fails, and the line of evidence of each says on
which inputs. `simplify_primitive` was compared with the OCaml that the
build extracts from its text on 199 inputs, primitives of every arity.
The two getters were tried on bindings that are kept only: no deleted
binding. A test is no proof.

THE PREMISES. Those of `simplify_prim_binary_binds` that are not
nests: the accumulator reads; the two arguments read, and the model's
environment has each at the normal mode; the types of the environment
are well formed; the variable reads at the normal mode.
`pattern_binds`: the name mode of the pattern is one that
`Name_mode.is_normal` answers true of, and
`Bound_pattern.must_be_singleton` returns the variable: nests on
declared calls. `primitive_premises`: the two nests of
`simplify_prim_binary_binds` (`cse_finds_nothing`,
`premises_after_cse`), ASKED OF WHAT THE CALLS RETURN: of the
accumulator that `DA.map_denv` returns and of the debugging information
that `DE.add_inlined_debuginfo` returns. Each call is asked at every
fuel and in every state: it is not one trace of one run.

REACH: SAYS NOTHING OF THE COMPILER AS STATED: it assumes
`make_constant_of_number` and `make_zero` of `makers`;
`make_naked_constant` of `result_makers`; `make_bool_constant` of
`physical_equality`; `num_minus_one` of `numbers`, which cannot all hold
of the compiler, with no condition on the reading (the section "Claims
that do not hold of the compiler").

ON RUNS: reach not shown (the parts of the premises that a run can
decide hold together on states built by hand, in calls of
`simplify_named` and not in a run of Simplify on a term:
`t56_witness_named.txt`, outside the tree).

WITNESSES THAT PREMISES CAN HOLD, OF THE MODEL'S SIDE. A WITNESS OF
THE SIDE ON CALLS, AND ONE OF ALL THE PREMISES TOGETHER, IS NOT YET
ESTABLISHED. The premises that are about the model: PROVED TOGETHER of
two closed instances (`SimplifyBindsWitnessSpec.v`). The premises on
what calls return (`pattern_binds`, the nests of
`primitive_premises`): PARTS OF THEM SEEN ON TEST CALLS, which are
calls of the function on states built by hand, and not runs of
Simplify on a term. Tested, outside the tree, on 27 November 2026:
7512 calls of `simplify_named` on a pattern of one variable and a
binary primitive that reads. On all: the two calls that
`pattern_binds` is of answered as it asks. On 7491: the parts of
`primitive_premises` that a call can decide held. ON THOSE 7491 TEST
CALLS ALL THE PARTS OBSERVED HELD AT ONCE, and `simplify_named`
returned. THAT IS NOT THE PREMISES THEMSELVES, which are of every fuel
and every state. The 21 others: 20 where a comparison is recovered,
and 1 where the check that `apply_cse` answers none failed (the test
seeds there a primitive that the common subexpressions have; its
output does not tell a hit from an exception).
TEST CALLS, HOWEVER MANY, DO NOT PROVE A PREMISE THAT IS OF EVERY FUEL
AND EVERY STATE: they show that the parts of it that a call can decide
held on the calls tried.

THE FIRST OPEN POINT, for the statement of the `Let` that will use this
one. The variable of the statement is the variable of the pattern that
`simplify_named` is given. Where the function of the `Let` opens the
term (`Let.pattern_match`), THE OPENING SHOWS A FRESH VARIABLE, AND NOT
THE ONE THAT THE TERM STORES (seen by a test on every opening tried).
This statement asks only that the variable reads and that the
environment has it not: it is about the variable that the opening
shows. The statement of the `Let` has to say which variable its reading
of the term has, and what joins the term stored to the term opened.

WHAT IT RESTS ON. The premises of the statement, which are not proved.
The theorem `simplify_prim_binary_binds`. Four lemmas of
`SimplifyApplyContProofs.v`, `SimplifySimpleProofs.v` and
`SimplifyBindingProofs.v` on a function that runs as its text and on a
handler. The contract of `contracts/Printexc.v` of the text, with the
group `library`. WHAT THE TARGET PRINTS UNDER `Axioms:` for the
theorem: 678 names, each a name that Simplify's Rocq text declares and
does not define: 668 of `decl/`, 8 of the monad, one of
`Simplify_simple.v` and one of `Simplify_binary_primitive.v`. No name of
the model and no name of this folder is in the list.

WHAT IT DOES NOT SAY: that `simplify_named` returns; which operations
it counts as removed; what the caller does with the answer; anything
of a defining expression that is no binary primitive (a simple, a set
of closures, static constants, a `Rec_info`, a primitive of another
arity), of a pattern at another name mode or that is not one variable,
of a result with the flag `try_reify` true (reification, and the
constants that it lifts). What `simplify_prim_binary_binds` does not
cover is not covered here.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 348 before it and prints 349 with it.

## What `simplify_named` gives a `Let`, in the forms that a `Let` takes

TWO DEFINITIONS AND FOUR THEOREMS (`SimplifyNamedBindsAsSpec.v`). NO
THEOREM OF THIS SECTION IS OF A RUN OF SIMPLIFY: each is between two
forms of what an answer of `simplify_named` says of a defining
expression of the model, or between a form and a rule of the model.
NOTHING IS ASSUMED: the file has no group of claims.

WHY. A statement of the way down or of the way up of a `Let` takes
what `simplify_named` gives as a premise. The theorem of the section
before this one concludes `named_binds`, which says, in every state
that satisfies the environment: of an Invalid answer, that the
defining expression never runs (`never_runs`,
`FlambdaModelPrimitiveRunsSpec.v`); of a result, that the term kept
reads as some term that the defining expression runs as (`runs_as`).
THE MODEL'S RULES FOR A `Let` TAKE LESS (`FlambdaModelExitsSpec.v`):
`let_wrong_statement` asks that the defining expression has, from no
start, a value of the kind in range; `let_rebuilt_statement` and
`let_rebuilt_unused_statement` ask `named_as` (the term kept does as
the defining expression does from a start, where that one has run in
range to a value of the kind). So a `Let` takes the weaker forms, and
a theorem of which only the weaker forms are true may feed it.

THE TWO DEFINITIONS.
- `named_no_value good tenv kind d`: every value that a run of `d` in
  range gives, from a start under `tenv`, is of another kind. It is
  the premise of `let_wrong_statement`, under a name.
- `named_binds_as rd good tenv kind d pattern original answer`: WHAT
  `named_binds` SAYS OF WHAT IS KEPT, with the reading of the term
  kept as an argument (`rd`) and in the two weaker forms. An answer
  that is Rewritten is rejected. An Invalid answer asks
  `named_no_value`. Of a result, `bindings_to_place`, if it returns,
  returns one binding that keeps the pattern, with the defining
  expression given as its original and a term that `rd` reads as some
  `d'` with `named_as good tenv kind d d'`. WHAT `named_binds` SAYS
  OF THE ACCUMULATOR OF A RESULT IS NOT IN IT. The text of a `Let`
  changes that accumulator by two calls more before the body is run
  under it: a statement of a `Let` asks what it needs of the
  accumulator that goes to the body.

THE FOUR THEOREMS.
- `never_runs_no_value` and `runs_as_named_as`: each of the two
  stronger forms gives the weaker one, at every property of the
  valuation. A start under an environment satisfies it (the model's
  `starts_satisfies`).
- `no_value_goes_wrong`: a `Let` whose defining expression has
  `named_no_value` goes wrong from every start under the environment
  whose static code is closed and that is in range
  (`goes_wrong_from`). Nothing is said of another start. It is the
  model's `let_wrong`.
- `named_binds_as_itself`: `named_binds` gives `named_binds_as` at
  the reading `result_term_reads` of `SimplifyResultBindsSpec.v`. So
  the theorem of the section before this one feeds a `Let` with what
  is kept. THE CONVERSE IS NOT SAID, AND IS NOT TRUE OF EVERY ANSWER.

THE PREMISES ARE NOT EMPTY. The model has theorems that conclude
`never_runs` (`FlambdaModelKindMismatchRunsSpec.v`) and `runs_as`
(`FlambdaModelPrimitiveRunsSpec.v`); `named_binds` is the conclusion
of `simplify_named_binary_binds`.

NOT SAID: that `simplify_named` gives any of the forms. That is said
by the theorems about it, under their premises.

REACH: reach not shown. No statement of this section is of a run of
Simplify: each is between two forms of what an answer says, or
between a form and a rule of the model.

THE COUNT. This unit adds four theorems to what the target prints. The
target printed 540 before them and prints 544 with them.

## What a result gives a `Let`, with more

SEVEN DEFINITIONS, ONE GROUP OF ONE CLAIM AND ONE THEOREM
(`SimplifyBindsFullySpec.v`): the forms of the stronger theorems about
the functions that bind the variable of a result, in which a `Let` takes
what a result gives WITH NO PREMISE OF ITS OWN ON WHAT FOLLOWS THE
BINDING. THE THEOREM, `named_binds_fully_gives_as`, IS OF NO RUN OF
SIMPLIFY: it is between two forms.

WHY. The statements of a `Let` take what `simplify_named` gives in the
form `named_binds_as` (`SimplifyNamedBindsAsSpec.v`), and ask more as
premises of their own: of the free names of the binding that is kept, of
the accumulator that the result has, and of the environment that follows
the `Let`. The theorems of `SimplifyNamedBinaryBindsSpec.v` and of the
files below it conclude `named_binds` and `result_binds`, which do not
give these. The forms of this section say them, so that a theorem that
concludes one of them gives a `Let` all that it asks of the binding.

WHAT IS SAID MORE, of a result that is not Invalid.
- THE FREE NAMES of the term that is kept read as the free variables of
  the term of the model that it reads as (`names_read`,
  `SimplifyExprUpReadingsSpec.v`).
- THE ACCUMULATOR OF THE RESULT KEEPS THE ACCUMULATOR GIVEN, under a
  relation `kept` that is an argument of the form. The form does not say
  what is kept: a statement that concludes the form is of EVERY relation
  that the calls of its function on the accumulator keep
  (`kept_by_add_variable`, `kept_by_map_denv`,
  `kept_by_merge_debuginfo`). These calls do not change the record of
  the uses of continuations; so the uses are kept in this way.
- THE ENVIRONMENT THAT FOLLOWS THE `Let` IS ONE, for the two properties
  of the valuation with a list of outer places kept, for every list that
  the environment before knows (`let_starts_all`,
  `SimplifyEnvironmentAfterSpec.v`). It keeps the environment before as
  a meet keeps an environment (`typing_env_kept`,
  `FlambdaMeetKeepsSpec.v`: it fits; what fitted the environment before,
  was of a kind in it or was known to it, is so in this one). And every
  simple that may occur in terms under the environment before may occur
  in terms under it (`terms_kept`, `SimplifyBindingTermsSpec.v`). These
  two are what a statement of the way down tells of the environment of a
  new use of a continuation; a `Let` owes them from its environment to
  the one of its body.
AND LESS IS ASKED of the term, as in `named_binds_as`: an Invalid result
asks `named_no_value` where `result_binds` asks `never_runs`; a result
asks `named_as` where it asks `runs_as`.

THE DEFINITIONS.
- `kept_by_add_variable kept`, `kept_by_map_denv X kept`: the relation
  holds from an accumulator to what `DA.add_variable` returns of it, and
  to what `DA.map_denv` returns of it WITH EVERY FUNCTION THAT KEEPS THE
  TYPING ENVIRONMENT of the environment that it is given. NOT WITH EVERY
  FUNCTION: a relation that says something of the typing environment
  need not be kept by a function that changes it.
- `kept_by_merge_debuginfo kept`: the same of what
  `DA.merge_debuginfo_rewrite` returns.
- `binding_after kept R good good' tenv x kind d dacc dacc'`: what is
  said of the accumulator `dacc'` of a result, `dacc` being the
  accumulator given.
- `result_binds_fully`, of a result of `simplify_primitive` and of the
  functions that it calls; `named_binds_fully`, of an answer of
  `simplify_named`. They are `result_binds`
  (`SimplifyResultBindsSpec.v`) and `named_binds_as` with what is said
  more.

THE CLAIM (the group `result_names`): the free names of the term that
`SPR.create` keeps read as the free variables of every term of the model
that the term kept reads as, UNDER A READING OF ITS OWN
(`binary_result_reads`): a simple; a binary primitive of the three
families on two simples; the arithmetic of tagged immediates and its
complement. THAT IS WHAT THE THEOREMS ABOUT THE BINARY PRIMITIVES KEEP.
IT IS NOT SAID OF EVERY TERM THAT `result_term_reads` READS, AND, WHERE
THE NAMES ARE READ AS THE COMPILER KEEPS THEM, IS FALSE OF SOME: a
primitive with an allocation mode (`Box_number`) has the variables of
the regions of the mode among its free names, and they are not free
variables of the model's term (a test outside this tree, test 72, found
it on 4 inputs of 4). A theorem about such a primitive needs a claim of
its own. It is ASSUMED, NOT PROVED, as the claims of
`SimplifyContractsSpec.v`, whose head has the limits of every theorem
over the contracts.

THE STATEMENT (`named_binds_fully_gives_as_statement`): the form with
more gives `named_binds_as`, whatever `kept` is. So a theorem that
concludes `named_binds_fully` feeds the `Let`.

WHICH FORM TO CONCLUDE. A theorem about `simplify_named` that is for a
`Let` concludes `named_binds_fully`: from `named_binds` or
`named_binds_as` alone, a statement of a `Let` keeps premises of its own
on the accumulator of the result.

REACH: reach not shown. No statement of this section is of a run of
Simplify: the one statement is between two forms of what an answer says.

NOT SAID: that a function of Simplify gives any of the forms. That is
said by the theorems that conclude them, under their premises.

WHAT WAS OBSERVED OF THE CLAIM ON TEST CALLS (tests 72 and 72b, outside
this tree, on terms built by hand, the names read as every variable of
the set at every name mode): 76 inputs of the reading, none against it
(20 simples; 40 binary primitives of the three families; 16 complements
of a tagged immediate); two controls differ on each. The tests do not
decide whether a primitive reads. The names are taken by the fold over
the set, each variable read by the tests' converter of variables. READ
IN THE SOURCES, NOT OBSERVED BY THE TESTS: the sets of the tests are
those that `Simplified_named.create` makes, the free names of the term
given, with no variable of a count of zero; on such a set the fold
visits the variables that the reading meant by `names_of` is of (those
with an occurrence at some name mode). WHAT THE 76 INPUTS SUPPORT: on
them, the names of the set and the free variables of the model's term
agree, under the tests' two converters. THEY DO NOT SHOW that the
readings of the names, of a variable, of a simple and of a primitive
fit together: the tests do not take them from the statement.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 545 before it and prints 546 with it.

## The binary primitives, for the `Let`, with more

FOUR THEOREMS (`SimplifyBinaryBindsFullySpec.v`), each about a function
of Simplify that has two theorems already, and each with the conclusion
of the section before this one (`result_binds_fully`) in the place of
`result_binds`: `arith_tagged_binds_fully`, `comp_tagged_binds_fully`,
`phys_equal_binds_fully` and, over the three,
`binary_primitive_binds_fully`, the dispatcher. THE EARLIER THEOREMS
STAY.

EACH IS A LANDED STATEMENT WITH ANOTHER CONCLUSION. The new statement,
and the landed one that it is made from:
- `arith_tagged_binds_fully_statement`, from
  `simplify_arith_tagged_binds_statement` of
  `SimplifyIntArithTaggedBindsSpec.v`;
- `comp_tagged_binds_fully_statement`, from
  `simplify_comp_tagged_binds_statement` of
  `SimplifyIntCompTaggedBindsSpec.v`;
- `phys_equal_binds_fully_statement`, from
  `simplify_phys_equal_binds_statement` of
  `SimplifyPhysEqualBindsSpec.v`;
- `binary_primitive_binds_fully_statement`, from
  `binary_primitive_binds_statement` of
  `SimplifyBinaryPrimitiveBindsSpec.v`.
THE READINGS, THE GROUPS OF CLAIMS AND THE PREMISES ARE THOSE OF THE
LANDED STATEMENT, WORD FOR WORD, with three things more: the reading of
the sets of names (`U`); ONE CLAIM, the group `result_names` of
`SimplifyBindsFullySpec.v`; and ONE PREMISE, `kept_by_add_variable`, on
the relation `kept` that the statement is of. The sections "The
arithmetic of tagged immediates is right", "Physical equality is right",
"The comparison of tagged immediates is right" and "The binary
primitives, for the `Let`" say the premises of the landed statements,
what was observed of them on test calls, and what they do not cover and
do not say.

WHAT IS CONCLUDED is `result_binds_fully` in the place of
`result_binds`, at the reading of a term of `SimplifyResultBindsSpec.v`
(`result_term_reads`), and that the result does not ask for reification,
as before. So, more than the landed statement, of a result that is not
Invalid: the free names of the term kept; the accumulator of the result
keeps the accumulator given, under `kept`; and it reads as ONE
environment that keeps the environment before (`typing_env_kept`), under
which what may occur in terms under the environment before may occur in
terms (`terms_kept`), and that follows the `Let` with a list of outer
places kept, for every list that the environment before knows. THE FREE
NAMES ARE SAID OF THE TERMS THAT THESE FUNCTIONS KEEP (the claim
`result_names` is of those, and of no primitive with an allocation
mode). AND LESS of the term: the two weaker forms of
`SimplifyNamedBindsAsSpec.v`. THE LANDED STATEMENTS DO NOT FOLLOW FROM
THESE, and these do not follow from them.

WHICH STATEMENT TO TAKE. For what a result gives a `Let`, take the
statement of this section: it says of the accumulator of the result all
that the landed one says, and more. Take the landed statement where the
stronger form of the term is needed: that the defining expression never
runs, or runs as the term kept (`never_runs`, `runs_as`,
`FlambdaModelPrimitiveRunsSpec.v`).

REACH OF `comp_tagged_binds_fully`: SAYS NOTHING OF THE COMPILER AS
STATED: it assumes `make_constant_of_number` and `make_zero` of
`makers`; `make_naked_constant` of `result_makers`, which cannot all
hold of the compiler, with no condition on the reading (the section
"Claims that do not hold of the compiler").

REACH OF `phys_equal_binds_fully`: SAYS NOTHING OF THE COMPILER AS
STATED: it assumes `make_constant_of_number` and `make_zero` of
`makers`; `make_bool_constant` of `physical_equality`, which cannot all
hold of the compiler, with no condition on the reading (the section
"Claims that do not hold of the compiler").

REACH OF `binary_primitive_binds_fully`: SAYS NOTHING OF THE COMPILER AS
STATED: it assumes `make_constant_of_number` and `make_zero` of
`makers`; `make_naked_constant` of `result_makers`; `make_bool_constant`
of `physical_equality`; `num_minus_one` of `numbers`, which cannot all
hold of the compiler, with no condition on the reading (the section
"Claims that do not hold of the compiler").

REACH OF `arith_tagged_binds_fully`: SAYS NOTHING OF THE COMPILER AS
STATED: it assumes `num_minus_one` of `numbers`;
`make_constant_of_number` and `make_zero` of `makers`, which cannot all
hold of the compiler, with no condition on the reading (the section
"Claims that do not hold of the compiler").

ON RUNS: reach not shown. By counts outside this tree (version 10 of the
table of reach, rows simplify_arith_tagged_binds,
simplify_comp_tagged_binds, simplify_phys_equal_binds and
binary_primitive_binds), on runs of Simplify on the tree's test units
the cited checker reports no failure among its selected checks of the
premises of the landed statements on 1861 of the 1931 checked calls of
the arithmetic (of 1995), 541 of the 564 of the comparison (of 765; 541
and 564 as version 21 of the table of reach gives them, with the bound
33000 on the checker's work in a unit), 153 of the 170 of physical
equality (of 170) and 2536 of the 2650 of the dispatcher (of 2930; 2536
and 2650 as version 21 of the table of reach gives them, with the bound
33000 on the checker's work in a unit). Of the comparison, version 21
reports 541 of 564 checked calls with no failure among its selected
checks. In each of two reported default-flag runs of version 25, with
the same work bound, 537 calls have no failure among its selected
checks. The tester's comparison attributes the difference to four calls
failing the added row-admissibility check L1, with no failure among the
older checks. L1 requires recovery of a comparison to answer no
primitive; it is a limit of the checker row, not a formal premise of the
theorem of the comparison. At those four calls the checker's copy of
recovery returns a primitive. These counts do not assert every premise
of the theorem. It does not check `kept_by_add_variable`, `good_valid`
nor `good_kept_by_binding`, nor, in the rows of the three primitives,
what is asked of the term given. THREE PREMISES IT DECIDES IN PART ONLY.
`binding_keeps`: in part, and for the type that the function gave only.
In the row of the dispatcher, that the primitive given is `prim` on two
simples that read as the arguments: it checks that the primitive given
is a binary primitive and that its two simples read as the arguments,
not that its operator is `prim`. And `recovers_nothing`, which is of
every run on which `recover_comparison_primitive` returns: it runs a
copy of that function once, on the arguments of the call. It counts no
claim of the groups that the statements take, and no call of the
dispatcher on a primitive of another case.

HOW IT IS SHOWN. Each proof is the landed proof of the same function,
line for line, changed where it concludes more: the binding is said by
the lemma `add_variable_binds_fully` of `SimplifyBindsFullyProofs.v`
(the theorem `add_variable_keeps_terms`, with the premise on `kept`); a
result is made by `created_fully`, with the claim of the free names; an
Invalid result is said by `invalid_fully`. The lemmas of the three
primitives are in three files of their own
(`SimplifyIntArithTaggedBindsFullyLemmas.v`,
`SimplifyIntCompTaggedBindsFullyLemmas.v`,
`SimplifyPhysEqualBindsFullyLemmas.v`): the lemmas of the sections of
the landed Proofs files are said again there with the stronger
conclusion, and the lemmas of those files that are outside a section are
used from them.

THE COUNT. This unit adds four theorems to what the target prints. The
target printed 546 before them and prints 550 with them.

## `simplify_primitive` and `simplify_named` at a binary primitive, with more

TWO THEOREMS (`SimplifyNamedBinaryBindsFullySpec.v`):
`prim_binary_binds_fully`, about `simplify_primitive` of Simplify, and
`named_binary_binds_fully`, about `simplify_named`. Each is about a
function that has a theorem already, with the conclusion in the form
with more. THE EARLIER THEOREMS STAY.

EACH IS A LANDED STATEMENT WITH ANOTHER CONCLUSION. The new statement,
and the landed one that it is made from:
- `prim_binary_binds_fully_statement`, from
  `simplify_prim_binary_binds_statement` of
  `SimplifyPrimitiveBinaryBindsSpec.v`;
- `named_binary_binds_fully_statement`, from
  `simplify_named_binary_binds_statement` of
  `SimplifyNamedBinaryBindsSpec.v`.
THE READINGS, THE GROUPS OF CLAIMS AND THE PREMISES ARE THOSE OF THE
LANDED STATEMENT, WORD FOR WORD, with these more: the reading of the
sets of names (`U`); ONE CLAIM, the group `result_names` of
`SimplifyBindsFullySpec.v`; and FOUR PREMISES on the relation `kept`
that the statement is of. The sections "`simplify_primitive`, at a
binary primitive" and "`simplify_named`, at a binary primitive" say the
premises of the landed statements, what was observed of them on test
calls, and what they do not cover and do not say.

THE FOUR PREMISES ON `kept`. It is transitive. It is kept by the three
calls that the two functions and those that they call make on the
accumulator, between the accumulator given and the one of the result:
`DA.add_variable` (`kept_by_add_variable`); `DA.map_denv` with a
function that keeps the typing environment (`kept_by_map_denv`: the text
maps with `DE.add_cse` and with `DE.map_specialization_cost`, which keep
it); `DA.merge_debuginfo_rewrite` (`kept_by_merge_debuginfo`). NOT
ASKED: that it is reflexive.

WHAT IS CONCLUDED. Of `simplify_primitive`: the table of
`SimplifyBinaryBindsFullySpec.v` (`binary_binds_fully_answer`), of the
model's term on the two arguments, `dacc` being the accumulator given.
Of `simplify_named`: where the primitive reads, `named_binds_fully` of
`SimplifyBindsFullySpec.v` at the reading of a term of
`SimplifyResultBindsSpec.v`. So the answer of `simplify_named` gives a
`Let` what it takes (`named_binds_as`, by the theorem of
`SimplifyBindsFullyProofs.v`) and what it asks more of the binding. OF A
PRIMITIVE THAT DOES NOT READ NOTHING IS SAID, as in the landed
statements.

WHICH STATEMENT TO TAKE. For a `Let`, take `named_binary_binds_fully`:
its conclusion gives what a statement of a `Let` takes of the term that
is kept, and what it asks of the accumulator of the result
(`SimplifyBindsFullySpec.v`). Take the landed
`simplify_named_binary_binds` where the stronger form of the term is
needed (`never_runs`, `runs_as`).

REACH: SAYS NOTHING OF THE COMPILER AS STATED: each of them assumes
`make_constant_of_number` and `make_zero` of `makers`;
`make_naked_constant` of `result_makers`; `make_bool_constant` of
`physical_equality`; `num_minus_one` of `numbers`, which cannot all hold
of the compiler, with no condition on the reading (the section "Claims
that do not hold of the compiler").

ON RUNS: reach not shown. No count of the premises of these two
statements on runs of Simplify is recorded (version 10 of the table of
reach has no row of `simplify_primitive` nor of `simplify_named`); the
two sections named say what was observed on test calls.

HOW IT IS SHOWN. Each proof is the landed proof of the same function,
line for line, changed where it concludes more. Where the text hands on
an accumulator that another call returned (the search for a common
subexpression, which finds none under the premises and may record the
expression; the debugging information that is merged), the form of that
accumulator is the form of the one before it, because `kept` is
transitive (`binding_after_before`, `result_binds_fully_before` of
`SimplifyBindsFullyProofs.v`). That `kept` is reflexive is not asked:
where `try_cse` hands on the accumulator given, the proof takes the case
apart.

THE COUNT. This unit adds two theorems to what the target prints. The
target printed 550 before them and prints 552 with them.

## Reification, where it keeps the term

ONE THEOREM, `try_to_reify_keeps` (`SimplifyReifyKeepsSpec.v`), about
the function `try_to_reify` of the Rocq text of Simplify
(`lifting/Reification.v`). `simplify_named` calls the declared
function of that name on the result of a primitive whose flag
`try_reify` is true (`Simplify_named.v`). The two theorems of the load
and the store of a field of a block conclude that the flag is false
(`does_not_reify`), and the theorem of the section before says that
under its premises the branch that reifies is not reached. THIS ONE IS
ABOUT THE FUNCTION OF THAT BRANCH, AND ABOUT THE TEXT ALONE: no group
of contracts is assumed, there is no reading, and nothing of the model
is in it.

WHAT THE TEXT DOES. It takes the name mode and the variable of the
bound variable given, and the type that the typing environment of the
accumulator has for that variable, and asks the declared `T.reify`
about that type. By the answer: `Cannot_reify`, it returns the term
and the accumulator given; `Lift`, where the name mode is the normal
one and lifting is allowed it calls the two functions of that file
that make a static constant and lift it, and returns what the second
returns, otherwise it returns the two given; `Simple`, where
`Simple.equal` answers true of the simple and the variable it returns
the two given, otherwise it returns a term that it makes of the
simple, and an accumulator that it makes with an equation on the
variable; Invalid, it returns Invalid. THE THEOREM IS OF THE BRANCHES
THAT RETURN THE PAIR GIVEN. Of the others it says nothing: not that
what they return is another pair.

WHAT THE CONCLUSION IS, under the premise and if the text returns: the
pair returned is the pair of the term given, as a result that is Ok,
and of the accumulator given. An equality. It does not say that the
term is right: it says that this step changes neither the term nor
the accumulator, so what a theorem says of the two before the step it
says of the two after it.

THE PREMISE `reify_keeps` IS A NEST ON THE DECLARED CALLS OF THE TEXT,
in the order of the text, each with the arguments that the text gives
it. IT HAS NO PREMISE THAT `T.reify` ANSWERS ONE THING. Of what the
calls before it return, and of what `T.reify` returns at that call,
it asks (`answer_keeps`): of `Cannot_reify`, nothing; of a `Lift`,
that what `Name_mode.is_normal` returns of the name mode and the
permission to lift are not both true; of a `Simple`, that what
`Simple.equal` returns of it and of the simple of the variable is
true; of Invalid, False. Each call is asked wherever it returns, at
every fuel and from every state: IT IS NO RECORD OF ONE RUN, and it
does not say that a call returns. Its form is that of `loop_asks`
(`SimplifyJoinEquationsSpec.v`) and of `pattern_binds`
(`SimplifyNamedBinaryBindsSpec.v`).

THE TWO FUNCTIONS THAT THE TEXT GIVES `T.reify` ARE NOT WRITTEN. EACH
IS SAID BY WHAT IT RETURNS. The first returns, of a variable, only
what the declared `DE.is_defined_at_toplevel` returns of it in the
environment of the accumulator (`tests_defined_at_toplevel`). The
second returns, of a variable, only what the declared `Option.is_some`
returns of what the declared `DE.find_symbol_projection` returns of it
in that environment (`tests_symbol_projection`). `T.reify` is asked
WITH EVERY TWO FUNCTIONS OF WHICH THAT IS TRUE; the proof shows that
it is true of the two of the text, which it takes from the goal and
does not write. SO THE PREMISE ASKS MORE THAN OF THE TWO OF THE TEXT.
THE TWO PREDICATES ARE OF ONE DIRECTION, AND OF WHAT IS RETURNED ONLY:
a function that has one returns nothing that the declared calls do
not return; it may return at fewer places, or nowhere, and nothing is
said of the state after it. So a function that has a predicate need
not run as the function of the text runs, nor answer wherever it
answers. Nothing here says what the declared `T.reify` answers with
one such function and with another.

IT IS OF THE TEXT, NOT OF THE DECLARED FUNCTION. That the declared
`try_to_reify` runs as this text is a claim of text, WHICH IS NOT MADE
HERE. A statement of `simplify_named` that applies this theorem has to
assume it.

NOT COVERED: the three cases that the premise shuts out. In each the
text goes through one of its other branches, and of what such a branch
returns the theorem says nothing. A constant that is lifted: the text
there calls the two functions of its file that make a static constant
and lift it, and what they do to the accumulator is not said here; the
model's file of reification says that nothing there says that lifting
is right. A term that becomes another `Simple`, and Invalid: what the
model has of reification is of a valuation of the environment that
reification is given, which here is the environment after the
binding; a statement that covers them has to be of the runs from a
start, and is not in this pair of files.

REACH: reach not shown. Counted on runs of the compiler's Simplify,
outside the tree, by a compiler that logs what `T.reify` answers at
each call of `try_to_reify`: at 2482 of 6295 calls at the default
flags, and at 2651 of 6597 at `-O3`, the answer in that run was one of
those that the premise lets through. FOR THOSE THE THEOREM GIVES A
RESULT UNDER ITS PREMISE ONLY. THE PREMISE IS OF EVERY FUEL AND EVERY
STATE, AND OF EVERY TWO FUNCTIONS THAT HAVE ITS TWO PREDICATES, WHICH
A RUN DOES NOT DECIDE: IT WAS CHECKED AT NO CALL. The units are the
1021 of the tree's tests that are files `.fl` (Simplify returned on
975; of the 46 others: a fatal error on 29, the parser refuses 11,
another exception on 6); no input was built by hand. At the default
flags, 6295 calls:
`Cannot_reify` at 2238 and a `Simple` of which `Simple.equal` answered
true with the simple of the variable at 244, the answers that the
premise lets through (2482); a `Lift` where
a constant was then lifted at 925 and another `Simple` at 2888, which
it shuts out (3813); a `Lift` where nothing was lifted and Invalid at
none. At `-O3`, 6597 calls: 2339 and 312 (2651), 926 and 3020 (3946),
none and none. THE COUNT IS OF WHAT `T.reify` ANSWERED AT
EACH CALL, IN THE STATE OF THAT RUN, with the two functions of the
text. It is not the premise, and the other calls of the premise were
not looked at. No program in OCaml source and nothing of the standard
library is among the units.

WHAT IT DOES NOT SAY: that `try_to_reify` returns; what `T.reify`
answers, or that an answer is right; what `simplify_named` does with
the pair.

THE COUNT. The two files add one theorem to what the target prints.
The target printed 505 before it and prints 506 with it.

## Reification, for the `Let`

SIX THEOREMS OF THE MODEL (`FlambdaModelReifyRunsSpec.v`), for the
theorem about `try_to_reify` that this section has. The file imports
the model only, and two files of this folder that move to the model
with it (`FlambdaModelTagsSpec.v`, `FlambdaModelExitsSpec.v`). Nothing
is assumed. EACH THEOREM IS UNDER ALL THE PREMISES OF ITS STATEMENT:
what is said of one below names the premises that carry it, not all
of them.

THE ENVIRONMENT IS THE ONE AFTER THE BINDING. After the primitive of a
`Let` is simplified, Simplify may ask what the type of the variable
says of its value, in the environment in which the variable is
already bound. The model's statement of reification
(`FlambdaReifySpec.reify_sound_statement`) is of a valuation that
satisfies that environment strictly. The six theorems carry it to the
runs of the `Let` from a start under the environment where the `Let`
is.

`found_type_holds`: in a valuation that satisfies an environment
strictly, the value of a variable has the type that the environment
finds for it. `found_type_well_formed`: that type is an input that
reification may be asked about, where the types of the environment
are well formed.

TWO DEFINITIONS, of a type under an environment: `only_value_of`, in
every valuation that satisfies the environment strictly every value
of the type is the value of a `Simple`; `no_value_of`, no value has
the type. They are what the model's statement of reification says of
an answer `Simple` and of an answer Invalid, whoever says them.

`reified_simple_does_as`: where the type found has only the value of a
`Simple` that is not the variable and may occur in terms, the `Simple`
does as the defining expression does (`named_as`: from a start where
the defining expression has run in range to a value of the kind, the
`Simple` runs to the same value, heap and record). THE DEFINING
EXPRESSION IS TO BE NO PRIMITIVE OF THE HEAP: that is asked so that
the heap after is the heap before (`named_as` is of the heap after,
and a `Simple` leaves the heap as it came). The test is conservative:
it is not said that the theorem is false of every primitive of the
heap. The model has four: a block that is made mutable or unique, an
array that is made mutable, and the two stores.
`reified_invalid_no_value`: where the type found has no value: from a
start under the environment of the `Let` (`starts good`), no run of
the defining expression that is in range (`named_run_in_range`: of the
variables, the static environment, the heap before, the value and the
heap after) gives a value of the kind. It does not require
`named_changes_heap d = false`.

`equation_keeps_start` and `let_starts_after_alias`: the environment
after the equation that makes the variable an alias of the `Simple`
follows the `Let`. What is asked of the equation is in the form of
the claims about the compiler's `add_equation`
(`SimplifyTypingEnvContractsSpec.v`, `equation_ok` and
`equation_terms`): it loses no valuation in which the variable has a
value of the type added, and the same simples may occur in terms. The
type added is the alias type of the `Simple`, at the kind of the type
found. And what is asked of the property of the valuation: it says
that the static environment is valid and that no name under a
`Get_tag` relation holds an immediate, and it is kept by such an
equation (`good_kept_by_equation`, a definition of the file).

WHAT THEY DO NOT SAY. That reification answers so. Anything of an
answer `Lift`. `reified_simple_does_as` SHUTS OUT A DEFINING EXPRESSION
THAT IS A PRIMITIVE OF THE HEAP; `reified_invalid_no_value` and
`let_starts_after_alias` keep such a defining expression, under their
own premises. WHERE SATISFACTION IS ASKED IT IS STRICT: no theorem
here weakens it to the relation that exempts the names that hold
poison.

ONE THEOREM ABOUT SIMPLIFY, `try_to_reify_binds`
(`SimplifyReifyBindsSpec.v`), about the function `try_to_reify` of the
Rocq text of Simplify (`lifting/Reification.v`), FOR EVERY ANSWER OF
`T.reify` BUT A CONSTANT THAT IS LIFTED. The theorem of the section
before is about the same text, under no claim, for the answers after
which the text returns the pair given. This one is under claims about
the compiler, and says what the pair that the text returns gives the
`Let` whose primitive was simplified. Its proof steps through the
text once, for all the answers, and does not use the theorem of the
section before.

AS IT IS STATED, IT SAYS NOTHING OF THE COMPILER under a reading
satisfying the coverage and conditions of the reification entry in the
section "Claims that do not hold of the compiler": the two fields of
`reification` named there cannot hold together.

WHAT THE CONCLUSION IS, under the premises and if the text returns
(`reified_binds`). `tenv1` is the environment that the accumulator
given reads as: THE ENVIRONMENT AFTER THE BINDING. WHAT THE THEOREM
SAYS OF A `Let`, IT SAYS OF EVERY `Let` OF THE VARIABLE THAT `tenv1`
FOLLOWS: of every two properties of a valuation, every environment
`tenv` where the `Let` is, every kind and every defining expression
`d` as the model has it, with `let_starts` of them to `tenv1`. That
is what the theorem of the binding, `add_variable_starts`, concludes
of the accumulator that it returns. Invalid: of every such `Let`:
from a start under `tenv` (`starts good`), no run of `d` that is in
range (`named_run_in_range`: of the variables, the static
environment, the heap before, the value and the heap after) gives a
value of the kind, which is the premise of the model's rule for a
`Let` that goes wrong. A
term: EITHER the pair is the pair given; OR the term is a simple that
reads as a simple of the model, and THERE IS ONE ENVIRONMENT `tenv2`
such that the accumulator returned reads as it, the record of the
uses of continuations is that of the accumulator given (`cue_of`),
`tenv2` keeps `tenv1` (`typing_env_kept`: it fits, and what fitted
`tenv1`, was of a kind in it or was known to it is so in `tenv2`),
and, of every such `Let`: IF `d` IS NO PRIMITIVE OF THE HEAP, the
simple does as `d` does (`named_as`); and, if the property after the
`Let` says that the static environment is valid and that no name
under a `Get_tag` relation holds an immediate (`good_valid`) and is
kept by an equation that loses no valuation
(`good_kept_by_equation`), `tenv2` follows the `Let` (`let_starts`).
THE ENVIRONMENT IS SAID BEFORE THE PROPERTIES: it is one for every
two of them, so a caller may take the conclusion at as many pairs of
properties as it needs, with the one environment. IT DOES NOT SAY
WHICH OF THE TWO HOLDS OF A TERM, nor that the second is another pair
than the pair given. Where the pair is the pair given it says nothing
of the term: what a theorem says of the term and the accumulator
before this step, it says of them after it.

THE CONDITION ON `d`. A rule of the model that takes `named_as` takes
it as it is, with no condition. THE THEOREM GIVES IT ONLY OF A `d`
THAT IS NO PRIMITIVE OF THE HEAP, and of another `d` it does not give
the `Let` that premise: `named_as` is of the heap after, a simple
leaves the heap as it came, and a primitive of the heap may change it.
The condition is conservative: it is not said that the simple fails
to do as every such `d` does.
The model has four primitives of the heap: a block that is made
mutable or unique, an array that is made mutable, and the two stores.
OF A `Let` OF ONE OF THEM WHOSE TERM BECOMES ANOTHER SIMPLE, THE
THEOREM GIVES THE ENVIRONMENT ONLY. In the runs counted (below) no
such call was seen; nothing here says that there is none. An
immutable block and a boxed number are values of the model: where the
compiler drops such an allocation for a simple (10 of the calls
counted), THE MODEL DOES NOT SEE THAT AN ALLOCATION IS DROPPED, and
the theorem says of that `Let` what it says of the others.

THE PREMISE ON THE CALLS, `reify_binds_asks`: the nest of the section
before on the declared calls of the text, in the order of the text,
with another thing asked of the answer of `T.reify` (`answer_binds`).
Of `Cannot_reify` and of Invalid, nothing. Of a `Lift`, that what
`Name_mode.is_normal` returns of the name mode and the permission to
lift are not both true: A CONSTANT THAT IS LIFTED IS SHUT OUT. Of a
`Simple`, where `Simple.equal` answers false of it and of the simple
of the variable: that the equation which makes the variable an alias
of the simple keeps the environment (`alias_equation_keeps`: it is
`equation_keeps` of `SimplifyTypingEnvContractsSpec.v`, of what
`TE.add_equation` returns on the typing environment of the
accumulator, for whatever `T.kind`, `T.alias_type_of` and `Name.var`
return before it). The two functions that the text gives `T.reify`
are not written: each is said by what it returns, with the two
predicates of the section before, and `T.reify` is asked with every
two functions that have them. Each call is asked wherever it returns,
at every fuel and from every state: IT IS NO RECORD OF ONE RUN, and
it does not say that a call returns.

THE OTHER PREMISES. The accumulator given reads as `tenv1`, and the
bound variable reads as the variable of the `Let`, at the normal name
mode. TWO ARE ABOUT THE MODEL, AND THIS THEOREM TAKES THEM AS
PREMISES: the variable may occur in terms under `tenv1`, and `tenv1`
fits (`typing_env_fits`). THE CONDITIONS INSIDE THE CONCLUSION are
about the model too (that `tenv1` follows the `Let`; that `d` is no
primitive of the heap; that the property is valid and kept by an
equation): the theorem takes them as conditions. IT SHOWS NONE OF THE
SIX. The witness (below) shows them together of one closed instance,
AND THOSE SIX ONLY: not the readings, not what is asked of the calls,
not what is asked of the equation. That the six hold of an
environment that Simplify builds is for the theorem that applies this
one to show. The kind that the text
is given is not asked to read as the kind of a `Let`: the type found
is the one that `tenv1` finds for the variable at the kind read,
whatever that kind is.

THE GROUP `reification R X name_of var_of kind_of`
(`SimplifyReifyContractsSpec.v`), twelve claims, each ASSUMED. NONE
SAYS THAT A CALL RETURNS. The other three groups are shared: `texts`,
`definitions` and `environments`. SEVEN CLAIMS ARE NEW. `find_reads`:
the type that `TE.find` returns for a name that the environment read
knows reads as the type that the model's `Typing_env.find` answers
for it, at the kind read. FOUR ARE ABOUT `T.reify`, on an environment
and a type that read (the type well formed), with any two functions,
asked as the text asks it: `reify_simple_reads`, an answer `Simple`
reads; `reify_simple_in_terms`, what it reads as may occur in terms
under the environment and is there of the kind of the type;
`reify_simple_only_value`, every value of the type, in a valuation
that satisfies the environment strictly, is the value of what it
reads as; `reify_invalid`, where the answer is Invalid the type has
no value in such a valuation. THE LAST TWO ARE WHAT THE MODEL PROVES
OF ITS OWN TEXT OF REIFICATION (`reify_sound_statement`), so each is
true of the compiler where the compiler's function answers as the
model's text does. `alias_type_reads`: `T.alias_type_of` at a kind,
of a simple that reads, returns a type that reads as the model's
alias type of the simple at the kind read; it is the landed
`alias_of_tagged` AT EVERY KIND, tested at each of the 15 kinds on
inputs built by hand (at one machine width, with no coercion that is
not the identity: its line of evidence), and not read at another kind
than that of the tagged immediates.
`text_de_add_equation_on_variable`: the declared
`DE.add_equation_on_variable` runs as its text, in the form of the
group `texts`; it refers to the function of the text by its name;
the compiler's function and the OCaml extracted from the text agree
on 180 inputs built by hand (on 53 both return; on 127 both raise an
exception, which the test catches and finds the same; the state after
a call is not compared). FIVE REPEAT a field of the group of
another unit, word for word or, for `simple_of_variable`, with the
reading of a variable changed, so that this unit imports no large
group of another, and each says which:
`simple_of_variable` (`simple_var` of
`SimplifyExprInlineContractsSpec.v`), `simples_equal` (`simple_equal`
of that file), `simple_created` (`make_simple` of the group
`makers`), `term_of_created` (`named_of_term` of the group
`block_access`) and `text_da_with_denv` (the field of that name of
`SimplifySwitchContractsSpec.v`).

WHAT WAS COMPARED FOR THE CLAIMS ABOUT `T.reify` AND `TE.find`,
outside this tree, at calls of `try_to_reify` in Simplify on the 1021
.fl test units. The following updated run counts are reported on 28
November 2026 for the reification measures of checker version 21:
notes M1 to M5 and their call totals, not premise-check rows of the
table of reach. The same values are reported by the corresponding
recorded version 20 run in each configuration. With a work limit of
33000 per unit, at default flags 6295 calls were seen and 5821 were
measured; at `-O3`, 6597 were seen and 6123 measured. In each
configuration the unmeasured calls were in seven units whose checker
work reached that bound. The measures are not capped at 60 calls per
row. The typing environment and the type were read into the model by
the tests' replay and converter. `T.reify` against the model's
extracted `Reify.reify`, with the compiler's two functions carried
over: where the compiler answers `Simple` the model answers the same
simple at 2605 calls (the environment does not convert at 53); where
it answers `Cannot_reify` the model does at 2145 (93 do not convert);
where it answers `Lift` the model does at 868 (57 do not convert;
what is lifted was not compared). No difference was reported in the
comparisons performed. No Invalid answer was reported among these
measured calls, so these observations provide no Invalid-case
witness. The earlier test on inputs built by hand was not run again
as part of this count update. In that earlier test, with `T.reify`
called by the test, it answers Invalid on 19 of 23 types made to have
no value, as the model's text does; of 7 of the 19 the test tried the
values that it has, in 280 valuations, and none has the type: a
finite sample, not the claim. The simple answered is known at the
normal name mode by the environment read at 2605 calls and not known
at none, and is of the kind of the type at 2605 and of another at
none (a constant at 1148, a symbol at 406, a variable at 1051). The
model's `find` of the bound variable, at the kind, gives the type
that `T.reify` was given at 5618 calls and another at none (203 do
not convert). `Simple.equal` of the simple answered and of the
variable is the equality of the two after conversion at 2653 calls,
and differs at none. At `-O3`, no difference was reported in the
comparisons performed. LIMITS: those test units only; one state at
each call. Where a required conversion fails, that comparison
supplies no result. The model's two functions were the compiler's
answers carried over, not a model of them. The lifted contents were
not compared. A comparison is no proof.

STRICT SATISFACTION, AND POISON. A start has a valuation that
satisfies the environment strictly, and the two claims that carry the
result (`reify_simple_only_value`, `reify_invalid`) are of such
valuations only. STRICT IS WITH NO NAME EXEMPTED. The model has a
weaker satisfaction, which exempts the names that hold poison. OF A
VALUATION THAT SATISFIES THE ENVIRONMENT IN THAT WEAKER WAY ONLY THE
THEOREM SAYS NOTHING: reification trusts what the environment says of
a name (the head of the model's `types/provers/FlambdaReifySpec.v`,
discrepancy T6-1).

IT IS OF THE TEXT, NOT OF THE DECLARED FUNCTION. That the declared
`try_to_reify` runs as this text is a claim of text, WHICH IS NOT MADE
HERE. A statement of `simplify_named` that applies this theorem has to
assume it.

THE WITNESS (`SimplifyReifyWitnessSpec.v`, three theorems about the
model alone). ONE CLOSED INSTANCE: the `Let` of the sum of the tagged
immediates 3 and 4 in the environment that knows nothing; after the
binding, the variable has the type of the one tagged immediate 7
that is no alias (the head that the model's meet makes for one tagged
immediate). `reify_conditions_hold`: the six things that the theorem
asks of the model, in its premises and inside its conclusion, hold of
it together. `reify_answer_in_the_instance`: the
environment after finds that type for the variable, and THE MODEL'S
OWN TEXT OF REIFICATION ANSWERS THE `Simple` THAT IS THE CONSTANT 7,
which may occur in terms, is of the kind of the type, is the only
value of the type and is not the variable: so what the claims about
`T.reify` say of an answer that is another simple holds, in the
model, of this instance. `sum_runs_from_a_start`: a start exists, and
the sum runs in range to 7. WHAT IT DOES NOT SHOW: that those six
hold of an environment that Simplify builds; that the premises on the
calls hold; that the compiler's `T.reify` answers as the model's text
does; what the equation that the text adds answers; an instance where
the answer is Invalid, where the simple is a variable or a symbol, or
where the type found is an alias.

NOT COVERED. A constant that is lifted (the answer `Lift`, at the
normal name mode, with lifting allowed): the text there calls the two
functions of its file that make a static constant and lift it, and
what they do to the accumulator is not said here; the model's file of
reification says that nothing there says that lifting is right. That
the text returns. That the simple
does as the defining expression does, where that is a primitive of
the heap. Which environment the accumulator returned reads as: it
keeps the one given and follows the `Let`; that it knows that the
variable is the simple is not said. That the free names of the term
made are those of the simple.

REACH OF `try_to_reify_binds`: SAYS NOTHING OF THE COMPILER UNDER ANY
READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it assumes
`reify_simple_reads` with `reify_simple_only_value` of `reification`
(coverage and conditions: the two types of the witness, with no
variables, symbols or aliases, for naked 0 and tagged 0, covered
faithfully, and one model environment for both that is well formed and
strictly satisfiable); `equation_terms` of `environments` (coverage and
conditions: the input environment, which fits, with its one variable in
its own cache, the name and the type of the equation, and a faithful
reading of the modes of the environment answered), which fail separately
or cannot hold together, as specified in their respective entries (the
section "Claims that do not hold of the compiler"). A reading outside an
entry's coverage and conditions is not classified by that entry; another
entry may still apply. It also assumes `simples_equal` of `reification`
for every pair of simples; that field fails under the separate
two-poison coverage and native-history conditions of the entry "THE
EQUALITY OF SIMPLES THAT READ AS POISON". This is an additional reason
for its existing coverage category, not another counted statement.

ON RUNS: reach not shown. Counted on runs of the compiler's Simplify,
outside the tree, by a compiler that logs what `T.reify` answers at
each call of `try_to_reify`: at 5370 of 6295 calls at the default
flags, and at 5671 of 6597 at `-O3`, the answer in that run was one of
those that the premise on the calls lets through. THE PREMISES WERE
CHECKED AT NO CALL: the one on the calls is of every fuel and every
state, and of every two functions that have its two predicates; the
conditions on the model's side are of an environment and of every start
under it. A run decides neither. At the default flags, 6295 calls:
`Cannot_reify` at 2238, a `Simple` of which `Simple.equal` answered true
with the simple of the variable at 244 and another `Simple` at 2888, the
answers that the premise lets through (5370); a `Lift` where a constant
was then lifted at 925, which it shuts out; a `Lift` where nothing was
lifted and Invalid at none. At `-O3`, 6597 calls: 2339, 312 and 3020
(5671); 926; none and none. Where the answer was another `Simple` (the
2888), the primitive as it was before it was simplified had, by the
compiler's own account of its effects, no effect and no coeffect at
2878 and an allocation at 10 (an immutable block of values at 8, a
boxed number at 2): none is a primitive of the heap of the model.
THAT CLASSES THE PRIMITIVES OF THE COMPILER THAT THE RUN RECORDED; it
does not check the condition on the heap of a reading in the model,
nor the premises together. THE
COUNT IS OF WHAT `T.reify` ANSWERED AT EACH CALL, IN THE STATE OF THAT
RUN, with the two functions of the text. It is not the premise. No
program in OCaml source and nothing of the standard library is among
the units.

THE COUNT. The two files add six theorems to what the target prints.
The target printed 506 before them and prints 512 with them.

THE COUNT. This unit adds four theorems to what the target prints. The
target printed 512 before them and prints 516 with them.

## `simplify_named`, at a primitive of any arity, with more

ONE THEOREM ABOUT `simplify_named`
(`SimplifyNamedPrimitiveBindsFullySpec.v`), where the defining
expression is a primitive OF ANY ARITY and the pattern binds one
variable at the normal name mode. The theorem of the section
"`simplify_named`, at a binary primitive" is of a binary primitive
that reads, and takes the claim that `simplify_primitive` runs as its
text, with the theorem about that text. THIS ONE TAKES
`simplify_primitive` AS A DECLARED CALL: nothing says that it runs as
its text, and what its result is, is a premise. So it is about no
primitive: a theorem about one primitive has to give the premise for
it. IT COVERS the flag `try_reify` of the result false, and the flag
true where reification keeps the term and the accumulator given.
Where reification answers another simple or Invalid, the premise
shuts the case out.

WHAT THE CONCLUSION IS, under the premises and if `simplify_named`
returns: `named_binds_fully` (`SimplifyBindsFullySpec.v`), at the
reading `rd` given, which is a reading of the term of a result, with
the accumulator that `simplify_named` was given. The answer is not
rewritten. It is Invalid, and from a start under the environment of
the `Let` no run of the defining expression that is in range gives a
value of the kind (`named_no_value`). Or it is a result of which two
declared getters are read: if `bindings_to_place` returns, it returns
ONE binding, which keeps the pattern given, with the defining
expression given as its original and with a term that reads by `rd`
as some term of the model that does as the defining expression does
(`named_as`), and whose free names read as the free variables of
that term; if `dacc` returns, it returns an accumulator that keeps
the one given under `kept` and reads as ONE environment that keeps
the environment given (`typing_env_kept`), under which what may occur
in terms under the environment given may (`terms_kept`), and that
follows the `Let` with a list of outer places kept, for every list
that the environment given knows (`let_starts_all`). Each getter is
asked at every fuel and in every state: the two are not one trace,
neither is said to return, and it is not said that `simplify_named`
calls them. ALL OF THAT IS WHAT THE
PREMISE SAYS OF THE RESULT OF `simplify_primitive`: the theorem
carries it to the answer, and adds that `kept` holds from the
accumulator that `simplify_named` was given.

THE PREMISES. `kept` is transitive, and is kept by `DA.map_denv` with
a function that keeps the typing environment (`kept_by_map_denv`).
The accumulator reads as the environment, and the pattern binds the
one variable at the normal name mode (`pattern_binds`).
`primitive_calls`: a nest on the declared calls of the text up to
`simplify_primitive`, in the order of the text. Of the accumulator
that `DA.map_denv` returns where the cost of specialization is noted,
IF IT READS AS THE ENVIRONMENT (the proof shows that it does, from
two claims of text); of what `DE.add_inlined_debuginfo` returns; and
of what the DECLARED `simplify_primitive` returns of the two:
`result_binds_fully` at `rd`, with that accumulator, AND that the
result does not ask for reification (`does_not_reify`) or reifies by
keeping. Each call is asked at every fuel and in every state: IT IS
NO RECORD OF ONE RUN.

`SimplifyReifiesSpec.v` HAS FIVE DEFINITIONS AND NOTHING ELSE, in a
file of its own so that this theorem and the theorems about the
primitives whose result has the flag true take the same ones. Two
closures of `kept` (`kept_by_with_denv`, `kept_by_every_map_denv`:
it holds from an accumulator to what `DA.with_denv` returns of it,
whatever the environment, and to what `DA.map_denv` returns of it,
whatever the function), which this theorem does not ask.
`reify_calls`: the nest on the declared calls that the text makes
before `try_to_reify` (`P.only_generative_effects` of the primitive;
where that answers true, `Name_mode.is_normal` of the name mode of
the variable, which is then the permission to lift; and
`P.result_kind'` of the primitive). `reifies_by_keeping`, THE FIRST
WAY: the result has a term, and those calls answer so that the
theorem of the section "Reification, where it keeps the term"
applies; nothing is asked of the model, and the defining expression
may be a primitive of the heap. `reifies_by_equation`, THE SECOND
WAY, which this theorem does not take: what the theorem of the
section "Reification, for the `Let`" takes, at one environment that
the accumulator of the result reads as. NO LANDED THEOREM ABOUT A
PRIMITIVE CONCLUDES EITHER WAY: the landed theorems that say
something of the flag of a result conclude that it is false.

THE CLAIMS. `texts`; `library` (a fatal error that is raised again is
raised); `named_results` of the section of the binary primitive,
whole; and three small groups, five claims, each ASSUMED.
`cost_texts`, two claims of text REPEATED word for word from the
groups `primitive_texts` and `named_texts` (`DA.map_denv` and
`DE.map_specialization_cost` run as their texts), so that this theorem
takes no group that says that `simplify_primitive` runs as its text.
`reification_text`, one claim, NEW: the declared `try_to_reify` runs
as its text (`lifting/Reification.v`, the whole function with the two
that it calls where it lifts a constant). Compared outside the tree at
real calls: in runs of the compiler's Simplify on the 1021 units of
the tree's tests that are files `.fl`, at the first 12 calls of each
unit, the compiler's function and the OCaml extracted from the text
return the same bytes (what each returns; the state after the call is
not compared): at the default flags at 4506 of the 4506 calls
compared (of 6295 calls), at `-O3` at 4624 of 4624 (of 6597). A
control that replaces a field of what the text returns shows at 2155
of 2155 calls. LIMITS: an older tree of the extracted text (the text
of the function is the same bytes); both sides were given no
debugging information and a bound variable made again; the case of
Invalid is not shown to be compared at any call (the runs that count
the answers of `T.reify` have none). `or_invalid_map`
(`SimplifyOrInvalidMapContractsSpec.v`), two claims, NEW, about the
declared `Or_invalid.map`, which has no text: of `Ok` of contents and
a function, FOR EVERY PROPERTY that everything that the function
returns of the contents has, what it returns is `Ok` of something
that has the property; of Invalid it returns Invalid. Tested outside
the tree ON INPUTS BUILT BY HAND: of `Ok`, on 79 inputs it returns on
67, each time `Ok` of the very value that a call of the function on
the contents returned (on the 12 others the function raises, and so
does it); of Invalid, Invalid on 29 of 29. THE TEST ASKS MORE THAN
THE FIRST CLAIM SAYS: that what is under `Ok` is a value that a call
of the function, which it records, returned. Of its controls, the
one that answers Invalid of `Ok` fails on 79 of 79 and is against
the claim on each; the one that answers `Ok` of the contents without
a call fails on 79 of 79 BY WHAT THE TEST ASKS, which does not make
79 inputs against the claim (where a function returns its argument,
`Ok` of the contents has every property that the claim asks); the
one that answers `Ok` of Invalid fails on 29 of 29 of the second
claim. OF THE TWO, WHAT THIS THEOREM
SAYS NEEDS THE FIRST ONLY: by the first way reification never returns
Invalid; the group is taken whole. NONE OF THE FIVE SAYS THAT A CALL
RETURNS.

NOT COVERED. A result with the flag true of which reification answers
another simple or Invalid, or lifts a constant. A result that is
rewritten (the premise rejects it). A pattern at another name mode
than the normal one (the text then does not call
`simplify_primitive`), or that is not one variable. A defining
expression that is no primitive. NOT SAID: that `simplify_named`
returns; which operations it counts as removed; what the caller does
with the answer; of which primitive the premise holds.

REACH: reach not shown. No run was looked at for this theorem. Its
premise on the calls is of every fuel and every state, and of the
result of `simplify_primitive`, which a theorem about a primitive has
to give. The counts at the calls of `try_to_reify` are in the two
sections of reification.

THE COUNT. The four files add one theorem to what the target prints.
The target printed 558 before it and prints 559 with it.

## The load and the store of a field of a block, for the `Let`

TWO THEOREMS about two functions of Simplify that had none, each with
the form of conclusion of the section "What a result gives the `Let`":
`simplify_mutable_load_binds`, of `simplify_mutable_block_load`
(`Simplify_unary_primitive.v`), and `simplify_block_set_binds`, of
`simplify_block_set` (`Simplify_binary_primitive.v`). They are the
first theorems of this folder about a primitive that reads or changes
the heap. The dispatcher of the unary primitives calls the first
function for a load marked `Mutable` only.

WHAT THE TEXT OF SIMPLIFY DOES (the proofs follow it; it is not what
is concluded). Of a load marked `Mutable`: where the argument is a
constant the result is Invalid; otherwise the result has the term
given, and the variable gets the unknown type of the kind of the
result. Of a store: the result has the term given, and the variable
gets the type of the tagged immediate 0, which is how the compiler
writes unit.

WHAT THE CONCLUSION IS, under the premises and if the function
returns. The result is Invalid and the model's primitive has no value;
or the result has a term that reads as SOME term of the model, the
primitive runs as that term, and the accumulator of the result reads
as SOME environment that follows the `Let` (`let_starts`). And
`does_not_reify`. IT IS `result_binds_as` AND NOT `result_binds`.
`result_binds` reads the term of an Ok result (a result with a term)
by `result_term_reads`, which has four ways to read a primitive and
none for a load or for a store: of a result that keeps such a term it
is false. `result_binds_as` (`SimplifyBlockAccessContractsSpec.v`) is
`result_binds` with the reading of that term as an argument, and
nothing else changed; `result_binds_as_itself` says that
`result_binds` is `result_binds_as` at `result_term_reads`. The two
theorems conclude it at `block_result_term_reads`, the reading of a
load OR of a store: of the term of an Ok result they say no more than
that it reads so as SOME term of the model that the primitive given
runs as. No landed file is changed. THE CONCLUSION DOES NOT SAY WHICH
TERM AN OK RESULT HAS, nor when the result of the load is Invalid:
what the text does (the term given is kept, and it runs as itself) is
a step of the proofs and is not concluded.

THE HEAP. `never_runs`, `runs_as` and `let_starts` are of every heap,
and `runs_as` is of the heap after too: where the primitive given
runs, the term of the result runs to the same value, the same heap
after and the same record. A load changes no heap. A store changes it.
THE TWO THEOREMS HAVE NO FORMULA OF THE HEAP AFTER A STORE: they say
that the store given and the term of the result leave the same heap
after, not which heap, and not that it is the heap as it came. They
say nothing of the value that a load reads but its kind (the witness
shows one load and one store, and no more). A store has a value only
on a location whose cell is a block made `Mutable`; where the
primitive has no value, the obligations on the run and on the start
are empty, as in the section before.

THE READINGS (`block_readings`, three fields): a tag as an integer, a
number of the target as an integer, and the mark of a store as the
model's, if it reads. The three types are declared names without a
text. NO CLAIM NAMES THEM: if they are not what the compiler's values
are, a theorem is about another term of the model than the one meant,
and no claim becomes false. From them, by the constructors that Rocq
has, the reading of an access kind (OF VALUES ONLY: the model has no
block of floats and no mixed block), of a load and of a store.

THE GROUP `block_access R`, seven claims, each ASSUMED. NONE SAYS THAT
A CALL RETURNS. FIVE are of what a call returns IF IT RETURNS:
`constant_is_constant` (`Simple.is_const` answers yes only of a simple
that reads as a constant); `result_kind_of_load` (`P.result_kind'` of
a load with an access kind of values is the kind of the values);
`type_unknown` (`T.unknown` of a kind reads as the model's unknown
type of the kind); `type_this_tagged_zero` (`T.this_tagged_immediate`
of the number 0 reads as the model's type of the tagged immediate 0);
`named_of_term` (`Simplified_named.create` of a simple or of a
primitive returns a record whose term is that one; tested on 11
terms at three machine widths, by a later test outside the tree, on
inputs built by hand). TWO ARE CLAIMS OF TEXT, `text_create_unknown` and
`text_create_unit`, in the form of the group `texts`, AND ARE OF THE
WHOLE RUN, not only of what is returned: with every fuel and from
every state, the declared `SPR.create_unknown` and `SPR.create_unit`,
followed by the reading of what they return, END AS THEIR TEXT ENDS
(`runs_as_text`), where it returns and where it does not. The text is
the functions of those names of `Simplify_primitive_result.v`; the
reading is of a declared result as the record of that file
(`result_text`, field for field). EACH REFERS TO THE FUNCTION OF THE
TEXT BY ITS NAME: no line of the text or of the compiler is written in
the Spec. The proofs step through the text, and through the text of
`create` that it calls; the claims of the interface about the declared
`SPR.create` (`make_result`, `flag_of_create`) are not used. WHY THE
TEXTS: the claim of the interface about `SPR.create_unknown`
(`make_unknown`) reads the type of the variable back from the
accumulator, and the theorems for a `Let` take the theorem of the
binding (`add_variable_starts`), which is about `DA.add_variable`.
WHAT WAS COMPARED IN THE TESTS OF THE TWO TEXTS is the compiler's
function with the calls of its original made in turn, the last being
the compiler's own `create`; and, by a later test outside the tree,
with THE OCAML EXTRACTED FROM THE ROCQ TEXT, on inputs built by hand
(3300 and 176; the two agree on each: what is returned, compared as
data, or the string of the exception caught on both sides; the state
after is not compared; where one does not return, an exception is
caught on both sides). TWO THINGS THAT THE TESTS FOUND, said in the
evidence of
the fields: the control of `text_create_unit` does not differ in an
accumulator that has a variable of the bottom type, so there the test
cannot tell the text from a wrong one; and `type_this_tagged_zero` was
run with a process for each machine width, since in one process the
calls at two widths do not both return.

THE PREMISES. The inputs read as the model's
(`block_load_inputs_read`, `block_set_inputs_read`): the accumulator,
and the term given as the model's load or store. THE MARK OF THE LOAD
IS NOT ASKED TO BE `Mutable`: the function does not look at it. No
premise is on the types of the arguments. And `binds_premises`, at the
kind of the values, for the one type that each function may give the
variable. THAT THE ENVIRONMENT FITS (`typing_env_fits`) IS SHOWN BY NO
THEOREM HERE.

WHAT IS RIGHT IN THE MODEL comes from two pairs of files about the
model alone (the section "The model's statements about a primitive,
said of its run"): a load of a constant has no value; every value of a
load has the unknown type of the kind of the values, which fits every
environment; every value of a store has the type of the tagged
immediate 0.

THE WITNESS (`SimplifyBlockAccessWitnessSpec.v`, two theorems about
the model alone). A closed instance, with one variable defined in the
environment and bound to a location of a heap of one mutable block, in
which what is concluded of an Ok result has premises that hold
TOGETHER: a start, a state that satisfies the environment strictly, a
run in range of the load (to the field) and of the store (to unit,
with the heap after), a value of the kind. On the side of the calls,
three runs of the compiler's two functions, outside the tree, through
the two dispatchers, ON STATES THAT THE TEST BUILT BY HAND and not
ones that Simplify came to on a term: a load of a constant is Invalid;
a load of a variable and a store keep the term, with the flag false
and the type that the theorems name. A RUN SHOWS ONE STATE, not a
premise that is of every state (`binding_keeps`), and the premises of
the theorems were not checked in those runs.

REACH OF `simplify_mutable_load_binds` and `simplify_block_set_binds`:
SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED
COVERAGE AND CONDITIONS: each of them assumes `equation_terms` of
`environments` (coverage and conditions: the input environment, which
fits, with its one variable in its own cache, the name and the type of
the equation, and a faithful reading of the modes of the environment
answered), which fails as specified in its entry (the section "Claims
that do not hold of the compiler"). A reading outside an entry's
coverage and conditions is not classified by that entry; another entry
may still apply.

ON RUNS, of both theorems: reach not shown. No run of Simplify on a term
is recorded in which the premises of either hold together. The closed
model-side instances show that the premises of the Ok-result's semantic
obligation can hold together; they do not instantiate the compiler's
call claims or establish reach.

WHAT IT DOES NOT SAY: that either function returns; what
`simplify_named` and the `Let` do with the result (the theorem of the
`Let` is to take `result_binds_as` at a reading that is given); that a
binding of a load that is not used may be deleted (the model's rule
for that asks that the defining expression changes no heap, and one
that allocates is deleted under another relation); the other case of
the dispatcher of a load (the function that it calls for a load that
is not marked `Mutable`), an array, a block of floats, a mixed block.

THE COUNT. The seven files add five theorems to what the target
prints: two of `SimplifyMutableBlockLoadProofs.v`, one of
`SimplifyBlockSetProofs.v` and two of
`SimplifyBlockAccessWitnessProofs.v`. The target printed 371 before
them and prints 376 with them.

## The unary primitives, for the `Let`

FORTY THEOREMS, each about a function of `Simplify_unary_primitive`
that has a theorem already, and each with the conclusion of the section
"What a result gives the `Let`" in the place of `result_right`. THE
FIRST THEOREMS STAY: in the cases that they cover, and by the
constructor of the result, they say which type the variable gets;
these say what the `Let` needs. Each new proof goes the way of the first one,
step for step. Twenty-one are of results of one form only (the
eighteen `..._binds` of the functions that record a kind, and the three
of `Tag_immediate`, `Box_number` and `Is_int` without `variant_only`);
eighteen (`..._cases`) are of every answer of the prover and keep the
NOT COVERED parts of the first statements; and one, of `Get_tag`.

WHAT CHANGES IN THE PREMISES. NO PREMISE says that the environment is
not bottom, and none reads the type of the variable of the result. In
their place the theorem of the binding (`add_variable_starts`) is used,
and its premises that no claim gives are ONE premise of each statement,
`binds_premises` (the section "What a result gives the `Let`"), with
`binding_keeps` ASKED FOR THE TYPES THAT THE FUNCTION MAY GIVE THE
VARIABLE AND FOR NO OTHER: the unknown type of the kind of the result
(`only`); the tagged immediates whose number has the type of the
argument; the boxed numbers whose contents have it, at any allocation
mode (`boxed_types`); for `Is_int`, the unknown type of the naked
immediates and the types of 0 and of 1 (`is_int_types`). The
statement of `Get_tag` has no premise on the binding: where its result
is not relational it is Invalid. Of the three functions that read the
type of the argument, the type is asked by `argument_typed`, which
asks less than `argument_type`; for `Tag_immediate` and `Box_number`
that type is of the kind of the number (the type that the variable
gets fits the environment only then).

WHAT IS PROVED OF THE TYPE THAT THE VARIABLE GETS, for the theorem of
the binding: it fits the environment (the unknown type of a kind: by
computation; the tagged immediates: the model's `tag_immediate_fits`;
the boxed numbers: from the model's `box_number_well_formed` and their
aliases; the type of one number: `this_const_fits`); its variables may
occur in terms (`argument_type_in_scope`); it has no name under a
`Get_tag` relation; and every value of the primitive has it (the
model's `prim_kind_sound`, `tag_immediate_typed`, `box_number_typed`
and `is_int_proved_typed`, taken from the argument to its canonical
element by `prim_canonical_runs`).

ONE NEW GROUP, `unary_binders`, two fields, ASSUMED and tested outside
the tree: `type_unknown` (what `T.unknown` of a kind returns reads as
the model's unknown type of the kind) and `create_unknown_adds` (on the
two declared calls that it makes, `T.unknown` then `DA.add_variable`,
for every property of what `DA.add_variable` returns, the accumulator
of the result of `SPR.create_unknown` has it, and the term is kept).
The second writes out no call as a program: its premise is on each
call, nested.

WHAT THEY REST ON. The premises of each statement, which are not
proved. The theorem of the binding. Of the model: the facts on runs
(`FlambdaModelPrimitiveRunsSpec.v`,
`FlambdaModelUnaryPrimitiveRunsSpec.v`), that an argument's type fits
(`FlambdaModelArgumentFitsSpec.v`) and that the type of one number
fits (`FlambdaModelResultTypesFitSpec.v`).
The lemmas of the first proofs (`SimplifyUnaryPrimitivesProofs.v`,
`SimplifyUnaryKindsProofs.v`). WHAT THE TARGET PRINTS UNDER `Axioms:`,
each a name that Simplify's Rocq text declares and does not define:
396 names over the forty, of decl/, of the monad, one exception of
`Simplify_simple.v` and two constants of `Simplify_unary_primitive.v`.
No name of the model and no name of this folder is in a list.

WHAT THEY DO NOT SAY: that a function returns; which type the variable
of the result has (the first theorems say that); what the caller does
with the result, nor the dispatcher `simplify_unary_primitive`. Nothing
of the NOT COVERED parts of the first statements.

THE COUNT. This unit adds forty theorems to what the target prints.
The target printed 301 before them and prints 341 with them.

## The answer of the test of the kinds

ONE THEOREM, `arg_kind_mismatch_answer`, about `arg_kind_mismatch` of
`Simplify_primitive.v`, which `simplify_primitive` calls on the type of
each argument with the kind that the primitive takes. The function keeps
its answer in a reference and walks the list with `List.iter`. IT IS
THE FIRST THEOREM OVER A REFERENCE AND OVER `List.iter`: the kit has no
law for either, and `contracts/` now has three contracts for them
(`contracts/README.md`, the section "References", and `contracts/List.v`).

WHAT IT SAYS. If the function answers true, then for some element of the
list a run of the test of its kind returned that the kinds differ; if
false, then for every element a run of the test returned that they are
equal. A run that returns is `returned`: some fuel, some state. It does
not say that the function returns: where the checks of kinds are on and
a kind differs, the compiler stops with a fatal error.

WHAT IT RESTS ON. `mk_ref_holds` and `set_holds`: a read after `ref x`
or after `r := x` returns `x` and keeps the state, at every fuel; nothing of other references, nothing of
freshness. `iter_is_its_text`: `List.iter` runs as the text of `iter` of
this tree's `stdlib/list.ml`. The group `writes_no_reference`, three
claims ASSUMED and tested outside the tree: `T.kind`, `K.equal` and
`Flambda_features.kind_checks ()` keep what every reference holds
(`keeps_references` of `contracts/Port_monad.v`: a property of what is
held after the call, not of its writes; the name of the group says no
more). The fatal error needs nothing: it never
returns (`Kit_laws.v`).

BOTH ANSWERS HAPPEN: a test outside the tree ran the OCaml extracted
from the text: with the checks off, true in 3819 calls and false in 273;
with them on, false in 91 and a fatal error in 1273.

THE PROOF walks the list with the rule `wp_iter` of `contracts/List.v`
and an invariant over the part that is done; it unfolds
`arg_kind_mismatch` by its name and writes out no function of the text.
The definitions `returned` and `kind_tested` are shared with the
statement of `simplify_primitive` at a binary primitive, which assumed
this theorem as a statement owed as a proof and now takes it.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 341 before it and prints 342 with it.

## The model's rules for exits

214 THEOREMS OF THE MODEL, AND NONE ABOUT SIMPLIFY: 179 in
`FlambdaModelExitsSpec.v` (to be reviewed: its definitions and its
statements; the proofs in `FlambdaModelExitsProofs.v`), 33 in
`FlambdaModelCallsSpec.v` (to be reviewed: its definitions and its
statements; the proofs in `FlambdaModelCallsProofs.v`) and two in
`FlambdaModelParamsDroppedSpec.v` (to be reviewed; the proofs in
`FlambdaModelParamsDroppedProofs.v`). `FlambdaModelTagsSpec.v` holds
definitions only. The seven files, and the three files of closed
instances (`FlambdaModelExitsInstances.v`,
`FlambdaModelCallsInstances.v` and
`FlambdaModelParamsDroppedInstances.v`), name the model only and are
here until the model's folder takes them. They are the rules that the
theorems about Simplify's way down and way up conclude with: a theorem
of Simplify says that a result reads as a term of which one of these
judgements holds, and these rules make a refinement of the judgements.

WHAT THE JUDGEMENTS ARE. A term is run ALONE: from no continuation, so
that an application of a continuation that the term does not bind is
an exit of the run, with its values, heap and static environment.
- `starts good tenv statics vars valuation`: a run starts under the
  typing environment `tenv`. The machine binds the variables that may
  occur in terms; ONE valuation satisfies `tenv` strictly, gives those
  variables the values of the machine, and has the property `good`,
  which the rules carry (what an outer place knew, `within`; the tags,
  `with_tags`; the range of the valuation, `with_range`).
- `exits_shown good tenv e k metadata uses`, THE WAY DOWN: every exit
  of `e` by the continuation `k` FROM A START THAT THE JUDGEMENT
  ADMITS (a start under `tenv` with a valuation that is `good`, whose
  static code is closed and that is in range), with values of the
  kinds AND OF THE SUBKINDS that the handler gives its parameters
  (`metadata`), is one of the uses recorded for `k`: for
  SOME variables in range, a run starts from them under the
  environment of that use, and the arguments of the use have under
  them the values of the exit. Nothing says that they are the
  variables of the machine where the term left: the world of an exit
  has no variables. What ties the valuation of a use to the place
  where the continuation is bound is `good`, at `within`.
- `exits_admit good good' tenv e k params metadata target`: at every
  such exit (from the same starts, with values of the same kinds and
  subkinds) a handler with these parameters starts under `target`.
  A join turns the first into the second.
- `rebuilt_under good tenv after e e'`, THE WAY UP: `e'` is a right
  rebuilding of `e` where the continuations that `e` does not bind
  have become what `after` says. `after` gives, for an exit of `e`,
  the ways in which `e'` may end there. `e'` ends only as `after` says
  of an exit of `e`, unless `e` goes wrong; and where `e` exits and
  `after` gives that exit an answer and does not let `e'` fail there,
  `e'` ends. THE JUDGEMENT HOLDS OF ANY `after`, and says only that
  `e'` ends as `after` permits. The intended reading, WHICH NO
  DEFINITION ENFORCES: a caller takes for `after` what the term around
  does after an exit, so that `after` lets `e'` fail at an exit only
  where the term around goes wrong after it. An arbitrary `after` may
  permit a failure at an exit that is otherwise valid. IT IS NOT
  REFINEMENT BY ITSELF: it is one at the answers that leave as the
  term does (`rebuilt_same_refines`).
THE JUDGEMENTS OF THE RUN OF A TERM (`exits_shown`, `exits_admit`,
`rebuilt_under`, `expr_refines_from`, `goes_wrong_from`) are about the
runs from a start whose static code is closed and THAT IS IN RANGE
(below). The others are not: `starts`, `simple_as`, `arm_starts`,
`arm_not_taken` and `application_starts` are about one state and no run,
and ask neither, BUT THAT `application_starts` SUPPOSES THE VALUES OF
THE ARGUMENTS IN RANGE (one hypothesis, and nothing else of range);
`let_starts`, `named_as` and `good_follows` are about a defining
expression that has run, and ask that it has run in range
(`named_run_in_range`), and no closed code.

THE RANGE OF A VALUATION. The range of `start_in_range` is of the
machine. A valuation also gives values to the variables that exist only
in types, of which the machine says nothing. The model's join of
environments asks THREE things of the run at a use
(`FlambdaJoinInTermsSpec.run_with_values`): `statics_valid` (the static
environment is valid), `known_have_values` (every variable that the use
knows has a value in the valuation) and `blocks_have_tags` (the blocks
that those variables hold have tags in range). `known_in_range` IS NOT
THAT CONDITION. It says that the static environment is in range (the
numbers of every code that it binds, and what every symbol is bound to:
the model's `statics_in_range`) and that every variable that the
environment knows has in the valuation a value in range. WITH A SEPARATE
`statics_valid` it gives the join's two requirements on values and on
tags; and it asks more of numbers (every number of the values in range,
not the tags of blocks only). It comes through `good`: `with_range good`
is `good` and `known_in_range`. THE RULES KEEP IT, EACH UNDER ITS
PREMISES: a variable defined, parameters bound and the variable of a
`Let` come in with values in range (`range_defined`, `range_params`,
`range_follows`); a name given a type and two `Simple`s made equal
change no value (`range_typed`, `range_aliased`); an environment that is
not named, the answer of an equation or of a meet, keeps it where it
knows no variable that the environment given did not (`range_extended`).
`known_in_range` and `with_range` are about one valuation and no run.
WHAT IS OWED, AND NOT GIVEN HERE: where the answer of an equation or of
a meet DEFINES a variable, the claim about it has to say that the value
chosen for the variable is in range.

WHAT THE TOP CONCLUDES. `refines_from_unit`, and its forms with a
property chosen: the target unit refines the source unit
(`FlambdaImportsSpec.unit_refines`: the model's refinement of two units,
each run on its own from the same imports). THE PREMISES: the judgement
`expr_refines_from` of the two units under the environment that knows
nothing (under any environment, for `refines_from_start_unit`); a start
of the unit under that environment that has the property (proved for the
properties of `refines_from_always_unit`, `refines_from_tags_unit`,
`refines_from_range_tags_unit`, `refines_from_valid_tags_unit` and
`refines_from_valid_unit`, all five under the environment that knows
nothing; `refines_from_range_unit` adds the range of the valuation to
any property that the start has; FOR `refines_from_start_unit` THE START
IS A PREMISE); and `numbers_in_range source = true`, the numbers of the
source unit are in range. THAT LAST PREMISE IS THE MODEL'S WHOLE CHECK
OF NUMBERS, a part of the well-formedness of a unit
(`FlambdaWellFormedSpec.well_formed_unit`): the tags of the blocks (the
decision D23 of the model) and the constants in the range of their kind
(its decision D13, which is ruled). Of the tags, in the words of the
head of the file: "The model's machine makes a block with any integer as
its tag and does not test it; the types speak of tags from 0 to 255
only. THE DECISION D23 OF THE MODEL is that such tags are ruled out by
the well-formedness of the unit and not by the machine; the model's
index has it as "Decided": a choice made for the proof, which the human
may overrule." What the imports bind the symbols to is proved in range,
and a step of the machine keeps a state in range (the model's
`step_in_range`), so no other premise on numbers is seen.

TWO LIMITS OF THE TOP.
- It concludes `unit_refines`, which is WEAKER than the model's
  `expr_refines` (refinement from every state), the conclusion of the
  model's theorem of its own pass: it is a statement about a unit, and
  not about a term in any context. The model's file of it
  (`FlambdaImportsSpec.v`) says in its head that it is a prototype.
  The model's `refines` is the strict relation: at an exit the two
  heaps are to be equal. By the model's decision D40 a refinement
  observes neither unreachable garbage nor which location a cell is
  at; the relation that observes neither
  (`FlambdaUpToLocationsSpec.refines_up_to_locations`) stands beside
  `refines`, which implies it. Every rule here that concludes a
  refinement concludes the strict one. By D57 the static environments
  are not compared.
- No rule here defines a symbol: there is no rule for `Let_static`. In
  all the forms of the top but one the unit starts under the environment
  that knows nothing, which defines no symbol; so under the environments
  that the rules name from that start, a symbol is no `Simple` that may
  occur in terms: there the rules cover the terms that name no symbol
  where a rule asks for such a `Simple`. `refines_from_start_unit` is at
  any environment under which the start of the unit is a start; such an
  environment may know the symbols that the unit imports, and THAT START
  IS A PREMISE of it (a closed instance has it, of a unit that imports
  one symbol).

WHAT IS NOT SAID.
- Nothing of Simplify: no theorem here says that a result of Simplify
  has one of the judgements.
- No rule OF THE JUDGEMENTS OF EXITS for a `Let` of static bindings or
  of a set of closures; and for a call, the rules of a call that is kept
  only (the paragraphs "A CALL THAT IS KEPT" and "THE CONTINUATIONS OF A
  CALL ON THE WAY UP, ITS KIND, AND TYPES OF WHAT A HANDLER STATES" say
  for what no rule of them is given: a use whose types say more than the
  handler states of its parameters, but under a premise about the runs
  of the call that no rule gives; a new continuation whose handler
  states more than kinds, but in one case; a call whose exception
  continuation gains extra arguments; a direct call that names other
  code than the code of its callee; a kind changed in another way; a
  call that is inlined is not a call that is kept). A RECURSIVE
  `Let_cont` HAS RULES ONLY FOR A GROUP OF WHICH EACH HANDLER HAS ONE
  ENVIRONMENT OR NONE, AND THAT KEEPS, WITH ITS PARAMETERS AND ITS
  METADATA, EACH HANDLER THAT HAS ONE (the paragraph on it says what is
  not covered). (The relation `params_dropped`, in
  `FlambdaModelParamsDroppedSpec.v`, has a rule for a recursive
  `Let_cont`, for a call and for a `Let` of static bindings: it is a
  relation between two whole terms, and its two theorems say nothing of
  the judgements of exits.) The world of an exit has the static
  environment: where a rebuilding is judged at the answers that leave as
  the term does, and an exit of the rebuilt term answers an exit of the
  term (the two from one start that the judgement counts), the two
  static environments are the same, so a rebuilt term that has bound
  other statics than the term where it so leaves is not at those
  answers. Nothing is said of static environments where the term goes
  wrong.
- A HANDLER PUT WHERE ITS ONE APPLICATION IS has rules but for a handler
  of an exception and a continuation that a call returns to; that the
  term of those rules is the one that Simplify makes is not proved (the
  paragraph on them says what each asks). THE SHORTCUT IS COVERED ONLY
  WHERE THE `Let_cont` IS GONE: not a `Let_cont` that stays because a
  call returns to its continuation, not a handler of an exception, not a
  handler found to be the same as that of another continuation.
- Nothing gives the range of a value that a meet or a join chooses
  for a variable that it defines: THE RULE FOR AN ENVIRONMENT THAT IS
  NOT NAMED (`range_extended`) keeps `with_range` only where the
  environment answered knows no new variable. (The rules of a
  variable defined, of parameters bound and of a `Let` let in new
  variables, whose values are in range.)
- A `Let` is removed only if its defining expression changes no heap
  (for one that allocates the model has a statement under another
  relation, its refinement up to locations:
  `unused_let_up_to_locations_statement` of
  `FlambdaUpToLocationsMachineSpec.v`, decision D40. Its premises: the
  variable is not free in the body, and the defining expression has
  at most generative effects. It is from the states whose heap binds
  every location that the state holds).
- A match on a block that has an identity (a constructor with a
  mutable field) is not covered: such a block is a location of the
  heap, and neither the `Get_tag` relation nor the type of a variant
  holds of a location (no head of a value that is not null does; the
  unknown type of values does). It is the one premise about the run of
  `let_starts_get_tag`.
- The machine does not execute trap actions; nothing is said of them.
- The relation `params_dropped` has no rule for a call that returns to
  a continuation that has lost a parameter, for arguments added to an
  application, or for parameters put in another order.

THE SHORTCUT. Where the rebuilt handler of a non-recursive `Let_cont`
is one `Apply_cont`, Simplify makes each application of its
continuation the application of the handler, with the arguments put
for the parameters, and the `Let_cont` goes.
`let_cont_forwarded_rebuilt`, UNDER ALL ITS PREMISES: the code of the
body is closed; the parameters are distinct; the answers say the same
with the parameters bound (`answers_stable params after`); every exit
of the body by `k` admits an environment (`exits_admit`); the body is
rebuilt under `answers_forwarded k params target after` (an exit by
`k` ends as the application `target` does with the parameters bound
to the values of the exit: it leaves by the continuation of `target`,
or goes wrong where an argument has no value); and the handler is
rebuilt to `Apply_cont target` under that environment. Then the
rebuilt body is a rebuilding of the `Let_cont`.
`apply_cont_forwarded_rebuilt` is the rule of the
application; its one premise is that the arguments put have the
values of its own. `target` is the application of the REBUILT
handler: what the source handler is does not matter.

THE HANDLER PUT WHERE ITS ONE APPLICATION IS. Where the continuation
of a non-recursive `Let_cont` is applied once and nothing else uses
it, Simplify simplifies the handler under the environment of that
application, rebuilds it, and puts the rebuilt handler where the
application was, under `Let`s of parameters to their arguments; the
`Let_cont` is gone. The term is made by Simplify's
`inline_linearly_used_continuation`
(`simplify/simplify_apply_cont_expr.ml`, lines 20 to 70: no trap
action; a `Let` of each parameter to its argument in the order of the
parameters, none where the argument is the variable of that
parameter) and `make_new_let_bindings` of `simplify/expr_builder.ml`
(the first binding outermost). THOSE FILES WERE NOT READ TO WRITE THE
RULES: the account of them was given to the writer of the rules. The
ten theorems are of the model only, and THAT THE TERM OF A RULE IS THE
ONE THAT THE FUNCTION MAKES IS NOT PROVED HERE.
- `answers_through k params metadata handler after`: at an exit by
  `k` the rebuilt term ends as `after` permits where the HANDLER,
  defined under the variables that the answers are given and started
  by the machine on the values of the exit, leaves; in any way where
  the handler goes wrong or the machine has no step to it. THOSE
  VARIABLES ARE THE ONES OF THE DEFINITION OF THE HANDLER at the rule
  of the `Let_cont`; at an application taken alone they are the
  variables of the application, and `answers_through_stable` ties
  the two, for variables bound between that are not free in the
  handler with its parameters. THAT
  IS UNDER TWO GUARDS, the premises of an implication: the numbers of
  the handler are in range, and the static code at the exit is
  closed. WHERE ONE OF THEM FAILS THE ANSWERS PERMIT ANY ENDING. The
  definition does not prove the guards: the rule of the `Let_cont`
  has them from its start (a start in range; closed static code,
  which stays closed along the run of a body whose code is closed).
- `let_cont_through_rebuilt`: the body rebuilt under those answers is
  a rebuilding of the `Let_cont`. ONE PREMISE: `code_closed body =
  true`. Nothing is asked of the handler there.
- `application_starts good good' params metadata tenv_use args
  target`, the premise of four of the rules: from a start under the
  environment of the application, with the parameters bound over the
  variables of the application to the values of its arguments, a run
  starts under `target`. IT IS ASKED ONLY WHERE THE VALUES OF THE
  ARGUMENTS ARE IN RANGE: the definition has the hypothesis `forallb
  value_in_range vs = true`, which it had not as it is committed with
  the shortcut and the range. SO THE DEFINITION ASKS LESS OF AN
  ENVIRONMENT, and a rule that takes it has a weaker premise. WHY IT
  IS NEEDED: an argument may be a constant, and the start at the
  application says nothing of the value of a constant; where the
  property of the target has `known_in_range`, WHO PROVES
  `application_starts` OF AN ENVIRONMENT OWES a valuation of the
  target that gives every parameter that the target knows a value in
  range. That is an obligation of whoever asks `known_in_range` of
  the target: nothing here establishes it of the valuation that a
  join of environments makes. For a parameter whose argument is a
  constant nothing but this hypothesis says that the value is in
  range. The four rules have
  the hypothesis at the place where they use the definition: the
  values are those of the arguments of an application run from a
  start in range, or those of an exit of a run from such a start
  (`exit_in_range`).
- `apply_cont_through_rebuilt`, the use, UNDER ALL ITS PREMISES: the
  application starts the environment under which the handler is
  rebuilt (`application_starts`); the answers say the same with the
  parameters bound (`answers_stable params after`); the handler is
  rebuilt under that environment; and THE TERM ENDS AS THE REBUILT
  HANDLER DOES from the variables of the application with the
  parameters bound to the values of the arguments. Then the term is a
  rebuilding of the application. That last premise is not proved of
  any term of Simplify here; the two rules below prove it of two
  forms of term.
- `apply_cont_inlined_rebuilt`: A TERM OF THE FORM `let_params` OVER
  THE PARAMETERS THAT A MASK KEEPS (a `Let` of each such parameter to
  its argument, the first outermost), UNDER ALL ITS PREMISES: those
  of the rule above but the last; the arguments have the values of
  those of the application; the mask fits the rebuilt handler (a
  parameter without a `Let` is not free in it); and NO PARAMETER IS
  FREE IN ANY ARGUMENT. With the mask that keeps all, the term is the
  one of `inline_linearly_used_continuation`, as that function is
  written, where no argument is the variable of its own parameter;
  the rule then still asks all its premises, and "no parameter is
  free in any argument" is more than that.
- `apply_cont_inlined_id_rebuilt`: THE TERM OF THAT FUNCTION, AS IT
  IS WRITTEN, where an argument may be the variable of its own
  parameter: a mask says which parameters have a `Let`; a parameter
  that has none IS ITS OWN ARGUMENT OR IS NOT FREE IN THE REBUILT
  HANDLER. UNDER ALL ITS PREMISES: those of the general rule but the
  last; the arguments have the values of those of the application;
  THE PARAMETERS ARE DISTINCT; the mask has an entry for each; and no
  parameter that has a `Let` is free in an argument that has one.
  Nothing here proves that the parameters of a term of Simplify are
  distinct, nor that last premise: who uses the rule owes them.
- `let_cont_through_exits_shown`, the way down, UNDER ALL ITS
  PREMISES: the code of the body is closed; every exit of the body by
  `k` is one recorded use, seen from the place of the `Let_cont`
  (`within`); the application of that use starts the environment of
  the handler; every variable that is free in the handler, but for
  its parameters, may occur in terms under the environment of the
  `Let_cont` and under that of the use; the exits of the body and
  those of the handler by the continuation asked about are shown.
  THEN EVERY EXIT OF THE `Let_cont` IS COVERED by the two lists of
  uses together. It is a cover: the lists may say more than the exits
  that there are; and the premise on the one use does not say that
  the text has one application of `k`, nor that a run reaches one.
- `leaves_by_free`: a term whose code is closed, run from closed
  static code, leaves by no continuation that is not free in it. THE
  TWO PREMISES ON CODE ARE PART OF IT: code that is not closed may
  leave by a continuation that is not free in the term (read from
  the definitions; no such term is built). Its proof applies the
  model's `unused_let_cont`, which is another fact (a `Let_cont` of a
  continuation that is not free in its body is equivalent to the
  body, with no premise on code). `rebuilt_answers_at_exits`:
  answers may be put for others that say the same at the exits of the
  term from the starts of the judgement; it is what lets a rule whose
  conclusion names one form of answers be used under other binders.
NOT COVERED: a handler of an exception; a continuation that a call
returns to.

A RECURSIVE `Let_cont`. The handlers of a recursive `Let_cont` are in
scope in its body and in one another. Run alone, it is its body run
alone and then, where that leaves by a continuation of the group, the
handler of that continuation run alone on the values of the exit,
with its parameters bound over the variables of the `Let_cont`; and so
on from handler to handler, until one leaves by a continuation that is
not of the group. Of two handlers of one name the machine takes the
first, and the rules speak of the handler that `lookup` finds. WHAT OF
SIMPLIFY THE RULES ARE FOR: the recursive case of a `Let_cont`
(`simplify/simplify_let_cont_expr.ml`; the lines 1476 and 1754 of it
were given to the writer of the rules, with the account of them, and
NOT READ BY THE WRITER OF THE RULES). By that account each handler
that an exit reaches is simplified ONCE, under ONE environment, made
before the applications inside the handlers are known; a handler that
no exit reaches is not simplified. THE RULES SAY LESS THAN THE
ACCOUNT: they count no call of Simplify, and they do not say that a
run enters a handler. The seven theorems are of the model only: THAT
AN ENVIRONMENT OF SIMPLIFY IS ONE THAT EVERY ENTRY STARTS IS NOT
PROVED HERE, AND NEITHER IS IT THAT THE TERM OF A RULE IS THE ONE
THAT SIMPLIFY MAKES.
- `target k`: the environment of the handler of `k`, OR NONE; one
  function, fixed in a rule, the same wherever the rule speaks of
  `k`. A handler that has an environment is rebuilt under it, and
  keeps its continuation, its parameters and its metadata. THAT A
  HANDLER HAS AN ENVIRONMENT SAYS NOTHING OF WHETHER A RUN ENTERS IT:
  `target` may give one to a handler that no run enters. `target` MAY
  GIVE NONE ONLY WHERE NO ENTRY THAT THE RULES COUNT REACHES THE
  HANDLER (`entries_admit`): no exit by `k`, of the body or of a
  handler that has an environment, from a start under the environment
  of that term with closed static code and in range, with values of
  the kinds of the handler, of what it states of them, and in the
  number of its parameters. An exit by `k` that is not such an entry
  is not excluded. Of a handler that has no environment no rebuilding
  is asked: it may stay, change or be gone in the rebuilt group. WHAT
  THE WAY UP ASKS OF THE WHOLE REBUILT GROUP IT ASKS STILL: its code
  closed, nothing static bound if the group binds nothing static, no
  continuation bound that the group does not bind, and the answers
  avoiding every continuation that it binds.
- `entries_admit good tenv target handlers body`, THE PREMISE ON THE
  ENVIRONMENTS: at every exit by a continuation `k` of the group, of
  the body (started under `tenv`) and of each handler that has an
  environment (started under it, with its parameters bound over the
  variables of the `Let_cont`), from a start, with values of the
  kinds of the handler of `k`, of what it states of them and in the
  number of its parameters, a run starts under
  `target k` with the parameters of `k` bound over the variables of
  the `Let_cont`, and with a valuation that keeps what the place of
  the `Let_cont` knew (`within good tenv`). Where `target k` is none,
  there is no such exit. It is said with `exits_admit_outside`, which
  is `exits_admit` for a handler defined outside the term, under
  variables over which the term runs with others bound. IT SAYS
  NOTHING OF HOW THE ENVIRONMENTS ARE MADE: who uses the rules owes
  it of the environments that Simplify makes.
- THE MODEL HAS NO NOTION OF AN INVARIANT PARAMETER of a group: each
  handler lists all its parameters, and nothing constrains what a
  handler passes to a continuation of the group. The rules need none.
  Where an environment says of a parameter more than its kind, and
  that holds at the entries from the handlers only because the
  handlers pass the parameter on unchanged, that fact about the term
  is owed by who shows `entries_admit`.
- `let_cont_rec_rebuilt`, the way up, UNDER ALL ITS PREMISES: the
  code of the two terms is closed; the rebuilt handlers bind nothing
  static if the handlers bind nothing static (a group of which a
  handler binds something static goes wrong at once); the rebuilt
  group binds no continuation that the group does not; `answers_avoid
  k after` at each continuation `k` that the REBUILT group binds (a
  handler that has no environment and stays is one of them; one that
  is gone is not); `answers_stable params after` at each handler that
  has an environment; `entries_admit`; the body rebuilt under
  `answers_same_among`
  of the continuations of the group (an exit by one of them is left
  as it is); and `handlers_rebuilt`: each handler that has an
  environment has, in the rebuilt group, a handler of the same
  continuation, the same parameters and the same metadata, which is a
  rebuilding of it under that environment and the same answers. THEN
  the rebuilt group around the rebuilt body is a rebuilding of the
  `Let_cont`.
- `let_cont_rec_exits_shown`, the way down, UNDER ALL ITS PREMISES:
  the code of the `Let_cont` is closed; `entries_admit`; the exits of
  the body by the continuation asked about are among a list of uses;
  and so are those of each handler that has an environment, started
  under it with a valuation that keeps what the place of the
  `Let_cont` knew. THEN EVERY EXIT OF THE `Let_cont` IS COVERED by
  that list. It is a cover: the list may say more than the exits that
  there are, and it does not say that a run reaches a handler.
- `handlers_rebuilt_in_order`: two groups given handler by handler in
  the same order (`Forall2 handler_rebuilt`: the same continuation,
  parameters and metadata at each place, and the second handler a
  rebuilding of the first where the continuation has an environment)
  give `handlers_rebuilt` and the premise that the second group binds
  no continuation that the first does not.
- `exits_admit_outside_here`: with no variable bound,
  `exits_admit_outside` at an environment follows from `exits_admit`
  at the property of each place. `exits_admit_outside_none`: with no
  environment, it follows from a way down that records no use of the
  continuation (`exits_shown … []`). `answers_same_among_avoid` and
  `answers_same_among_stable`: the answers that leave the exits by a
  list of continuations as they are keep the two properties of
  answers.
NOT COVERED: a handler that has an environment and loses parameters
or gains some, or whose metadata changes (one that has none may
change in any way that the premises on the whole group allow); a
group whose continuations are renamed; a handler of an exception; a
handler left without an environment that an entry which the rules
count reaches (so a handler removed that a run from such a start
enters).

AN EXIT AT WHICH EVERY ENDING IS PERMITTED. WHAT OF SIMPLIFY THE RULES
ARE FOR: a continuation that is unreachable on the way up. The account
was given to the writer of the rules by the writer of the theorems
about Simplify's `Switch`, with the compiler's files and lines. By
that account a continuation is recorded as unreachable in the upwards
environment at one place, where the handler of a non-recursive
`Let_cont` has been rebuilt to `Invalid`
(`simplify/simplify_let_cont_expr.ml`, lines 748 to 751 and 762 to
765; `simplify/rebuilt_expr.ml`, lines 86 to 93;
`simplify/env/upwards_env.ml`, lines 136 to 137), and not for every
such handler; the way up of a `Switch` drops an arm that applies such
a continuation (`simplify/simplify_switch_expr.ml`, lines 102 to 108,
132 and 143 to 146); and where one arm is then left, or the arms left
have one `Apply_cont`, the `Switch` becomes that one `Apply_cont`
(`simplify/expr_builder.ml`, lines 464 to 491). So a rebuilt term may
leave by another continuation where the term leaves by the unreachable
one. OF THOSE FIVE PLACES, ONE HAD BEEN READ BY THE WRITER OF THE
RULES, earlier and for the shortcut (`simplify/simplify_let_cont_expr.ml`,
lines 740 to 767, which have the first place); THE FOUR OTHERS, AND
SIMPLIFY'S ROCQ TEXT, WERE NOT READ BY THE WRITER OF THE RULES. THE
ACCOUNT DOES NOT SAY what Simplify makes of the `Let_cont` itself.
THE READING: at an exit by a continuation that is unreachable the
answers permit EVERY ENDING, and not only `Fails`. The nineteen
theorems are of the model only: THAT THE UPWARDS ENVIRONMENT OF
SIMPLIFY IS READ IN THIS WAY IS NOT PROVED HERE, AND NEITHER IS IT THAT
THE TERM OF A RULE IS THE ONE THAT SIMPLIFY MAKES. NO COMMITTED
DEFINITION OR RULE CHANGES; a reading in the theorems about Simplify
that says "only `Fails`" at an unreachable continuation is theirs to
change.
- `answers_any_at k after`: `after`, but every ending at the exits by
  `k`. It keeps `answers_avoid`, `answers_stable` and
  `answers_fail_any`.
- `answers_fail_any after`, A THIRD PROPERTY OF ANSWERS: where `after`
  permits `Fails` at an exit, it permits every ending there. IT IS NOT
  THE READING OF ANSWERS that `rebuilt_under` states, and it does not
  enforce that reading: `answers_forwarded` is of that reading and
  NEED NOT HAVE the property (it says `Fails` and nothing else where
  an argument of the forwarded application has no value), and answers
  that permit
  every ending at every exit have the property. SO IT IS A PREMISE of
  the rules that need it. `answers_same` has it;
  `answers_same_at`, `answers_same_among`, `answers_dropping`,
  `answers_through` and `answers_any_at` keep it.
- `answers_closed after`: `after`, and every ending where `after`
  permits `Fails`. It has the property whatever `after` is
  (`answers_closed_fail_any`), keeps the two others, permits what
  `after` permits (`answers_closed_permits`), says what `after` says
  where `after` has the property (`answers_closed_same`), and is the
  least answers that permit what `after` permits and have the
  property (`answers_closed_least`); it is not the least of all the
  answers that have the property.
- `rebuilt_answers_weaker`: a rebuilding under `after` is one under
  `after'`, UNDER ITS PREMISE: at every exit of the term from a start
  of the judgement, `after'` permits every ending that `after`
  permits, and where `after'` answers and does not permit `Fails`,
  `after` answers. `rebuilt_closed`: so it is one under
  `answers_closed after`.
- `apply_cont_any_rebuilt`, THE LEAF: where the answers permit every
  ending at the exits by the continuation of an `Apply_cont`, ANY term
  is a rebuilding of it. (`apply_cont_rebuilt` does not give it: it
  asks that the rebuilt term leaves with every world that the answers
  permit.)
- `let_cont_invalid_rebuilt`, THE `Let_cont` GONE, UNDER ALL ITS
  PREMISES: the code of the body is closed; `answers_fail_any after`;
  `answers_stable params after`; `exits_admit` of the body at `k` for
  the environment of the handler; the handler rebuilt to `Invalid`
  under that environment (from each of its starts it goes wrong, or
  it leaves at an exit where the answers permit `Fails`); the body
  rebuilt under `answers_any_at k after`. THEN the rebuilt body is a
  rebuilding of the `Let_cont`. NO `answers_avoid k after` IS ASKED:
  the rebuilt body may still leave by `k`. The way down has no rule of
  its own: `let_cont_exits_shown` as it is.
- `let_cont_forwarded_closed`, THE SHORTCUT WITH THE CLOSED ANSWERS,
  UNDER ALL ITS PREMISES: those of `let_cont_forwarded_rebuilt`, with
  the body rebuilt under `answers_closed (answers_forwarded k params
  target after)`, and `answers_fail_any after`. The leaf
  `apply_cont_forwarded_rebuilt` serves as it is, with
  `rebuilt_closed`.
NOT COVERED: a `Let_cont` that stays, with its handler rebuilt to
`Invalid`, around a body rebuilt under `answers_any_at`; and, for a
recursive `Let_cont`, the like of these two rules: a handler of the
group gone, and every ending permitted at the exits by the
continuation of a handler of the group. (A handler of a group that is
rebuilt to `Invalid` and stays may be under the rule of a recursive
`Let_cont`, as any rebuilt handler: nothing is said of it here.)

A CONTINUATION THAT STAYS, WHERE ITS HANDLER ACCEPTS THE VALUES OF AN
EXIT OR NOT. WHY ANOTHER FORM OF ANSWERS: the form above for a
`Let_cont` that stays, `answers_dropping k mask (answers_same_at k
after)`, says of EVERY exit by `k` that the rebuilt term leaves by `k`
with the values that the mask keeps. An `Apply_cont` of `k` rebuilt with
the arguments kept does so whatever its arguments are
(`apply_cont_dropping_rebuilt`). A term that leaves by `k` with values
that it does not choose need not: a call that returns or raises to `k`
leaves with what the model's machine makes of the call (what the code
that runs gives or, where the call is a partial application, its value,
with no code run), and the machine lets code raise any number of values
(`FlambdaSemanticsSpec.apply_cont_value`: a way out tests nothing). Kept
as it is, such a call leaves with all the values, and the form above
asks that it leave with as many as the mask has. Where the handler of
`k` does not accept the values of an exit, the `Let_cont` of `k` goes
wrong there, and a refinement may do anything: so the answers of the
body may permit EVERY ENDING at such an exit. THE RULES FOR A CALL THAT
IS KEPT ARE IN `FlambdaModelCallsSpec.v` (the paragraph "A CALL THAT IS
KEPT" below), and are stated for any answers: the seven theorems are of
the model only, the form is what a rule for a call can be stated with,
and the closed instance of an exit that the handler does not accept is
an application of the continuation to no argument. NO COMMITTED
DEFINITION OR RULE CHANGES.
- `accepts metadata w`: the values of the exit `w` are of the kinds
  that the handler with this metadata gives its parameters, and of
  what it states of them. It is the test of the machine before it
  binds the parameters (`handler_start`).
- `answers_kept_at k metadata mask after`: `after`, but for the exits
  by `k`. There, where the handler accepts the values of the exit,
  the rebuilt term leaves by `k` with the values that the mask keeps,
  and nothing else is permitted; where it does not, every ending is
  permitted (`answers_kept_at_parts` says the three cases). It keeps
  `answers_avoid`, `answers_stable` and `answers_fail_any`.
- `answers_kept_at_permits`: the form above permits no more than
  this one. `rebuilt_kept_at`: so a rebuilding under the form above
  is one under this one, and the rules of an `Apply_cont` serve as
  they are.
- `let_cont_kept_rebuilt`, THE `Let_cont` THAT STAYS, UNDER ALL ITS
  PREMISES, which are those of `let_cont_dropping_rebuilt` with the
  body rebuilt under this form: the code of the body and that of the
  rebuilt body are closed; `answers_avoid k after`; `answers_stable
  params after`; the mask fits the rebuilt handler (`mask_fits`) and
  the metadata of the rebuilt handler are those that the mask keeps
  (`metadata_kept`); `exits_admit` of the body at `k` for the
  environment of the handler; the body rebuilt under `answers_kept_at
  k metadata mask after`, with the metadata of the handler of the
  term; the handler rebuilt under that environment. THEN the
  `Let_cont` of the rebuilt handler, with the parameters that the
  mask keeps, around the rebuilt body is a rebuilding of the
  `Let_cont`. With no mask the rebuilt handler keeps its parameters.
WHAT THE FORM PERMITS, AND WHAT IS NOT COVERED. At an exit by the
continuation whose values the handler REFUSES, the form permits
every ending, and the rule covers a body that is rebuilt so. At an
exit whose values the handler ACCEPTS, the form asks that the
rebuilt body leave by the continuation with the values kept: a
`Let_cont` that stays around a body that is answered, at such exits,
as an exit at which every ending is permitted, or as the shortcut
(the handler rebuilt to `Invalid` or to one application, and the
`Let_cont` kept because a call returns to its continuation), is not
covered by this rule; the rules above for those two answers are of a
`Let_cont` that is gone. Not covered either: a recursive `Let_cont`
under answers of this form.

A NON-RECURSIVE `Let_cont` THAT IS NOT MADE AGAIN. WHAT OF SIMPLIFY
THE RULES ARE FOR: three results of a non-recursive `Let_cont`. THE
ACCOUNT WAS GIVEN TO THE WRITER OF THE RULES by the writer of the
theorems about Simplify's `Let_cont`, with the file and the lines
(`simplify/simplify_let_cont_expr.ml`). By that account: where the
continuation has no use on the way down, the handler is not simplified
and the result is the rebuilt body (the function `simplify_handlers`,
at line 1590: lines 1617 to 1635); on the way up (the function
`rebuild_let_cont`, at line 383), by the count of the free occurrences
of the continuation in the rebuilt body (lines 415 to 422; a comment
there says that uses in trap actions are not counted): at none, the
result is the rebuilt body (lines 426 to 430 and 443 to 444); where
the rebuilt body is one application of the continuation with no
argument and no trap action, the result is the rebuilt handler (lines
446 to 465); otherwise the `Let_cont` is made (lines 466 to 481). THE
WRITER OF THE RULES READ NONE OF THOSE LINES (other lines of that
file, 740 to 767, were read earlier, for the shortcut), AND NOT
SIMPLIFY'S ROCQ TEXT. The four theorems are of the model only: THAT
THE TERM OF A RULE IS THE ONE THAT SIMPLIFY MAKES IS NOT PROVED HERE.
- `exits_admit_none`: a term that has no exit by `k` that the handler
  accepts (`exits_shown` with no use) admits any environment for a
  handler, with any property (`exits_admit`).
- `let_cont_no_use_rebuilt`, NO USE, UNDER ALL ITS PREMISES: the code
  of the body is closed; the body has no exit by `k` that the handler
  accepts (`exits_shown good tenv body k metadata []`); the body is
  rebuilt under `answers_any_at k after`. THEN the rebuilt body is a
  rebuilding of the `Let_cont`. NOTHING IS ASKED OF THE HANDLER, and
  of the answers neither `answers_fail_any` nor `answers_stable`: at
  an exit of the body by `k` the `Let_cont` goes wrong.
- `rebuilt_let_cont_jump`, THE REBUILT BODY IS ONE APPLICATION OF THE
  CONTINUATION, UNDER ALL ITS PREMISES: the handler has no parameter
  (`hm_params_kinds metadata = []`, and the `Let_cont` of the rule
  binds none); a term is rebuilt to that `Let_cont` around the
  application of its continuation with no argument and no trap
  action. THEN the term is rebuilt to the handler.
- `rebuilt_let_cont_unused`, THE CONTINUATION IS NOT FREE IN THE
  REBUILT BODY, UNDER ALL ITS PREMISES: the code of that body is
  closed; the continuation is not free in it; a term is rebuilt to
  the `Let_cont` around it. THEN the term is rebuilt to the body (by
  `leaves_by_free`, the handler never runs).
The last two rules are for a rebuilding that another rule gives (a
`Let_cont` made by `let_cont_rebuilt`, `let_cont_dropping_rebuilt` or
`let_cont_kept_rebuilt`): they say what may be put for that
`Let_cont`.
NOT COVERED: a rebuilt body in which the continuation is named by a
trap action only. `rebuilt_let_cont_unused` asks that the
continuation is not free in the rebuilt body, and a continuation that
a trap action names is free in the model
(`FlambdaNominalSpec.cont_free_in_expr`); by the account, Simplify's
count leaves such uses out. And the like of these rules for a
recursive `Let_cont`.

THE TOP FROM ANOTHER ENVIRONMENT, AND A JUDGEMENT AT A STRONGER
PROPERTY. Seven theorems of the model only.
- `refines_from_start_unit`, UNDER ALL ITS PREMISES: a run of the
  source unit from its imports starts under an environment with a
  valuation that is `good`; `numbers_in_range source = true`; and the
  target is `expr_refines_from good` of the source under that
  environment. THEN the target unit refines the source unit
  (`unit_refines`). It is `refines_from_unit` at any environment: one
  that knows the symbols that the unit imports is such an
  environment IF THE START IS SHOWN, and the start is a premise.
- `imports_statics_valid`: what the imports of a unit bind the
  symbols to is valid (`FlambdaClosuresSpec.statics_valid`): what a
  unit imports holds no value.
- `refines_from_valid_tags_unit` and `refines_from_valid_unit`: from
  the environment that knows nothing, the refinement of two units
  follows from the judgement at the property that the static
  environment is valid with that of the tags (the first), and with
  those of the tags and of the range (the second). THE START OF A
  UNIT HAS THOSE PROPERTIES, so each has the one premise
  `numbers_in_range source = true` beside the judgement.
- `expr_refines_from_stronger` and `rebuilt_under_stronger`: a
  judgement at a property is one at every stronger property, UNDER
  ITS PREMISE: at the environment of the judgement, the stronger
  gives the weaker. It is about fewer starts.
- `exits_shown_stronger`, THE WAY DOWN AT A STRONGER PROPERTY, UNDER
  ALL ITS PREMISES: at the environment of the term the stronger gives
  the weaker; AT EACH USE OF THE LIST, a start with the weaker
  property, whose variables and static environment are in range,
  gives SOME start with the stronger from the same variables (the
  valuation may change); and the exits are shown at the weaker. THEN
  they are shown at the stronger. The plain implication does not
  hold: the uses have to show the stronger property.
NOT COVERED: nothing here gives the second premise of
`exits_shown_stronger` of a property and of an environment that
Simplify makes; for the range of a valuation at the answer of a
meet, the paragraph "THE RANGE OF A VALUATION" says what is owed.

AN `Apply_cont`: THE ANSWERS AT ITS OWN EXITS, AND ITS VALUES MAPPED.
WHAT OF SIMPLIFY THE TWO FORMS `answers_reordered` AND
`answers_first_free` ARE FOR. THE ACCOUNT WAS GIVEN TO THE WRITER OF
THE RULES by the writer of the theorems about Simplify's `Apply_cont`,
with the files and the lines, in a text that asks for the two forms
and states them. By that account: where the parameters of a
continuation are rewritten with some used as invariants AND THERE IS
NO EXTRA PARAMETER, Simplify puts the arguments of those first, then
those of the parameters used, and drops the others (`make_rewrite` of
`simplify/apply_cont_rewrite.ml`, lines 155 to 240, with
`partition_used`, lines 89 to 102); and for a raise whose first
argument, the exception, is a name that no name needs, Simplify puts
a constant for that argument, the zero of the machine's width, and
keeps the others (`patch_unused_exn_bucket` of
`simplify/simplify_common.ml`, lines 386 to 413). THE WRITER OF THE
RULES READ NONE OF THOSE LINES, AND NOT SIMPLIFY'S ROCQ TEXT. The ten
theorems are of the model only: THAT AN ENTRY OF SIMPLIFY'S UPWARDS
ENVIRONMENT, OR ITS ACCUMULATOR, READS AS ONE OF THE FORMS IS NOT
PROVED HERE.
- `apply_cont_answers_at`: an `Apply_cont` is judged by the answers at
  the exits by its continuation only. UNDER ITS PREMISE that two
  answers say the same at those exits, a rebuilding of it under the
  one is a rebuilding under the other.
- `answers_mapped k g after`: what `after` says, of an exit by `k`, of
  that exit with its values mapped by `g`; and what it says of the
  other exits. (`answers_dropping` is this with the values that a
  mask keeps.) It keeps the three properties of answers.
- `apply_cont_mapped_rebuilt`, THE LEAF, UNDER ALL ITS PREMISES: from
  every start of the judgement, where the arguments of the
  application have values, the new arguments have those values mapped
  by `g`; the numbers of the application with the new arguments are
  in range where those of the application are; the application with
  the new arguments is rebuilt to a term under `after`. THEN that
  term is a rebuilding of the application under `answers_mapped`, at
  its continuation.
- `answers_reordered k inv used after`: `answers_mapped` at the map
  that puts the values that the mask `inv` keeps before those that
  the mask `used` keeps. `apply_cont_reordered_rebuilt`: the
  application with its arguments so put, rebuilt under `after`, gives
  a rebuilding of the application under `answers_reordered`. One
  premise.
- `answers_first_free k after`: what `after` says, of an exit by `k`,
  of that exit with SOME first value; and what it says of the other
  exits. It keeps the three properties of answers.
- `apply_cont_first_rebuilt`, THE FIRST ARGUMENT REPLACED BY A
  CONSTANT, UNDER ALL ITS PREMISES: the arguments after the first
  have the values of those of the application (`simple_as`); and
  `after` permits, at an exit by `k` whose first value is the
  constant, that the rebuilt term leaves with that exit. THEN the
  application of `k` to the constant and those arguments is a
  rebuilding of the application under `answers_first_free k after`.
  Where the first argument has no value the application goes wrong.
  The two applications may have different trap actions: the machine
  does not execute them.
NOT COVERED: a rewrite with extra parameters, whose arguments come
between and after the others; and the handler whose parameters are
put in the new order.

WHAT A LIST OF OUTER PLACES KNEW. WHY: the rules that give the handler
of a `Let_cont` its start (`let_cont_through_exits_shown`,
`let_cont_rec_exits_shown`; and, by the word of their writer, the
rules of the join of environments, which are in other files) ask the
exits of the body at `within good tenv vars` for EVERY `vars`: the
exits seen from the start of the body. A way
down that says the exits of each term at one property does not give
that. One that says them at the property with ANY LIST of outer
places kept does: with no place that is the exits at the property;
with the place of the term put in front of a list, it is what those
rules ask, where they are used at the property with the list kept.
THE THIRTEEN THEOREMS ARE OF THE MODEL ONLY, AND NONE IS A NEW RULE OF
A TERM: the rules of a term hold of every property, and are used at
this one. That a way down of Simplify has this form is not proved
here.
- `within_all good outers`: `within` once for each pair (an
  environment, variables) of the list. The first pair of the list is
  the place put last (`within_all_nil`, `within_all_cons`). What it
  says does not depend on the order: the valuation is `good` and, for
  each pair, satisfies the environment of the pair strictly and
  agrees with the variables of the pair on what may occur in terms
  under that environment (`within_all_parts`).
- `outers_known tenv outers`, THE LISTS THAT THE PROPERTY IS KEPT
  FOR: each environment of the list is well formed, and `tenv` knows
  every variable that it knows, at any name mode
  (`outers_known_parts`). The list of no place is one
  (`outers_known_nil`). `outers_known_cons`, UNDER ALL ITS PREMISES:
  an environment is well formed, `tenv` knows every variable that it
  knows, and a list is known to `tenv`; then the list with that
  environment and any variables put in front is known to `tenv`.
  `outers_known_here`: so with `tenv` itself put in front, if it is
  well formed. `outers_known_more`: a list known to `tenv` is known
  to an environment that knows every variable that `tenv` knows.
- THE PROPERTY IS KEPT where `within` is, once for each place, each
  UNDER ALL ITS PREMISES. `within_all_follows`: the list is known to
  the environment, the environment does not know the variable of the
  `Let`, and a property follows the `Let` to another
  (`good_follows`); then the first with the list kept follows it to
  the second with the list kept. `within_all_defined`: the list is
  known to the environment, which does not know a variable; a
  valuation has the first property with the list kept; with the
  variable bound it has the second property; then with the variable
  bound it has the second property with the list kept.
  `within_all_extended`: the list is known to the environment; a
  valuation has become one that keeps what the environment knew
  (`FlambdaMeetSpec.extended_from`); the first had the first property
  with the list kept; the second has the second property; then the
  second has the second property with the list kept. That is the
  case of the answer of an equation or of a meet.
- `exits_shown_all good tenv e k metadata uses`: `exits_shown` at
  `within_all good outers`, for every list `outers` known to `tenv`.
  `exits_shown_all_here`: it gives `exits_shown` at `good`.
  `exits_shown_all_within`, UNDER ITS PREMISES (`tenv` is well formed;
  a list is known to it): it gives, for every `vars`, `exits_shown` at
  `within (within_all good outers) tenv vars`.
NOT COVERED, AND NOT ASKED: that what satisfies the environment of a
part of a term satisfies the environment of the term around. No rule
here gives it, and the property with a list kept is carried along
the valuation so that none needs it.

A CALL THAT IS KEPT (`FlambdaModelCallsSpec.v`; the proofs in
`FlambdaModelCallsProofs.v`). WHAT OF SIMPLIFY THE RULES ARE FOR: a
call of a function that Simplify does not inline, on the path where
it knows nothing of the callee
(`simplify_function_call_where_callee's_type_unavailable` of
`simplify/simplify_apply_expr.ml`, with `simplify_apply_shared` before
it and `rebuild_apply` on the way up). THE ACCOUNT OF THAT PATH WAS
GIVEN TO THE WRITER OF THE RULES, who read it: by the writer of the
theorems about Simplify's `Apply`, in a note, and by the owner of the
model's statements, in a message. THE WRITER OF THE RULES READ NO
FILE OF THE COMPILER AND NOTHING OF SIMPLIFY'S ROCQ TEXT FOR THEM. By
that account Simplify records, on the way down, one use of the
return continuation and one use of the exception continuation, each
at the environment of the call, with the unknown types of an arity
for the values (the return arity of the call; for the exception, one
value and then the extra arguments); and on the way up it makes the
call again with its callee and its arguments replaced by what they
were simplified to. The fifteen theorems are of the model only:
THAT A USE OF SIMPLIFY READS AS THE USE OF A RULE, AND THAT THE CALL
OF A RULE IS THE ONE THAT SIMPLIFY MAKES, IS NOT PROVED HERE.
- WHAT THE MACHINE DOES AT A CALL. `quiet_keeps_statics`: a term that
  binds nothing static leaves the static environment that it started
  with, at every exit; no premise on code. `apply_leaves_by`: where
  the static code is closed, a call run alone leaves by one of its
  two continuations. `apply_returns_kinds`: where the static code is
  closed and the two continuations of the call differ, what the call
  gives its return continuation is of the kinds of its return arity,
  unarized, at every exit of its whole run. Where the two
  continuations are the same the statement says nothing: an
  exception then leaves by the same continuation, with values that
  nothing tests.
- THE WAY DOWN. The values of an exit of a call are what the machine
  makes of the call (what the code that runs returns or raises; for
  a partial application, its value, with no code run), not arguments
  that the term names (the extra arguments of the exception
  continuation are named in the term, and the machine gives their
  values after what the code raises; no rule here uses that). So the use of a rule is at an
  environment that FOLLOWS the environment of the call
  (`results_start`): from a start under the environment of the call
  whose variables are in range, and for any values in range that
  the handler accepts, a run starts under it, with the same static
  environment and variables in range, in which some `Simple`s hold
  those values. `apply_exits_shown`: with such an environment and
  such `Simple`s, the exits of the call by any continuation whose
  values the handler accepts are shown by that one use. It needs of the machine
  only that a call leaves the static environment as it was and that
  an exit of a run from a start in range is in range; it supposes
  nothing of the kinds of what the call returns, because the way
  down is about the exits whose values the handler accepts. `starts`
  reads no heap, so nothing is asked of what the code did to the
  heap. `apply_exits_shown_other`: a continuation that is neither of
  the two has no use. `results_start_declared`: THE ENVIRONMENT THAT
  KNOWS ONLY THE KINDS, with variables that it did not know defined
  at the kinds that the handler gives its parameters, follows the
  call, where the property of valuations follows that definition
  (`good_declares`). `declared_knows`: that environment knows every
  name that the environment of the call knows. The four rules for
  `good_declares` are for the properties of
  `FlambdaModelExitsSpec.v`: every valuation, a list of outer places
  kept, the tags, the range.
- THE WAY UP. `call_as`: the second call has the first step of the
  first, from every start where the first has a step.
  `call_as_simples`: the callee and the arguments replaced by
  `Simple`s that have their values from every start.
  `apply_rebuilt_as`: such a second call is a rebuilding of the
  first, where the answers permit, at every exit of the first call
  from a start that the judgement counts, that the rebuilt term
  leaves as the term does. Those exits are by the two continuations
  of the call (`apply_leaves_by`), and those by its return
  continuation have values of the kinds of its return arity where
  the two differ (`apply_returns_kinds`): so a caller shows the
  premise at those exits only.
FOR WHAT NO RULE OF THIS PARAGRAPH IS GIVEN, AND WHERE THE NEXT
PARAGRAPH GOES ON. `results_start` and `call_as` are conditions on runs
of the model's machine, not on the text of an environment or of a call:
they exclude nothing by the form of what they are given, and what
follows is that no rule here GIVES them, not that they fail. The way
down: the rule of this paragraph that gives `results_start` is for the
environment that knows only the kinds; the next paragraph has a second,
for types of what the HANDLER states of its parameters. NO RULE HERE
GIVES IT FOR A USE WHOSE TYPES SAY MORE THAN THE HANDLER STATES. By the
account that is a call of code whose result types Simplify knows, and a
call at an arity that states more than the handler does: the model's
machine does not test, where code returns, what an arity states beyond
kinds (decision D81); the next paragraph has a rule that shows the exits
of a call at such a use, under a premise about the runs of the call. The
way up: `call_as` is an equality of steps of the machine, not of the two
calls as they are written, and asks nothing where the first call has no
step; the rules of this paragraph that give it are for a call and
itself, for two in a row, and for the callee and the arguments replaced,
which leaves the two continuations and the kind as they are. The next
paragraph has the rules for two other continuations, for a new
continuation and for the kind made direct. NO RULE HERE IS FOR: a call
whose exception continuation has gained extra arguments; a call whose
kind is changed in another way than to a direct call of the code of the
closure that its callee is (by the account Simplify changes the kind on
this path in three cases, and by the message of the owner of the model's
statements two of those changes are no refinement in the model without a
premise). A call that is inlined is not a call that is kept. HOW MANY
CALLS OF A PROGRAM THE RULES OF THE WAY UP REACH HAS NOT BEEN COUNTED BY
THE WRITER OF THE RULES.

THE CONTINUATIONS OF A CALL ON THE WAY UP, ITS KIND, AND TYPES OF WHAT
A HANDLER STATES (`FlambdaModelCallsSpec.v`; the proofs in
`FlambdaModelCallsProofs.v`). WHAT OF SIMPLIFY THE RULES ARE FOR: what
`rebuild_apply` of `simplify/simplify_apply_expr.ml` does to the two
continuations of a call that it keeps
(`rewrite_fixed_arity_apply` of `simplify/expr_builder.ml`, with what
it calls); the types of a use of the return continuation of a direct
call that is kept; and the kind of a call made direct. A SECOND
ACCOUNT WAS GIVEN TO THE WRITER OF THE RULES, who read it: by the
writer of the theorems about Simplify's `Apply`, in a page and in
messages. THE WRITER OF THE RULES READ NO LINE OF THE COMPILER THAT
THE PAGE NAMES, AND NOTHING OF SIMPLIFY'S ROCQ TEXT, FOR THEM. By the
page: where the return continuation of the call has no rewrite, or
one that does nothing, the call returns to that continuation or to
its alias (another continuation, to which the same values are
passed as they are); where the rewrite does something, the call is
put under a new continuation, with one new parameter for each
component of the return arity, unarized, at its kind AND AT WHAT THE
ARITY STATES BEYOND IT, whose handler applies the return
continuation to the arguments that the rewrite makes of those
parameters (some dropped, some added, the added ones bound by a
`Let` in the handler or taken from the environment); and the
exception continuation is replaced by its alias where the call can
return, and may gain extra arguments. By the messages: on the path
of a direct call that is kept and not inlined, where Simplify does
not know the result types of the code, the types of the use are the
unknown types of the result arity of the code, with what it states
beyond kinds; and the kind of a call is made direct at a code id
that a meet of code ids answers. By a count of the tester (its table
of reach, version 15, a count outside this tree, on runs of Simplify
on the tree's test units; the writer of the rules did not make it,
and read these numbers in its lines D10 and meets_give of the direct
call kept): at 933 of the 954 direct calls that are kept and not
inlined at the default flags, and at 840 of the 859 at `-O3`, by the
table's test of the subkinds, what Simplify has recorded for a
parameter of the handler of the exception continuation does not
imply what the use states of the value, and the compiler's meet of
the type of the use with the unknown type of what is recorded does
not read as that unknown type (told to the writer of the rules in a
message: the handler's parameter may be null, the type of the use is
of a value that is not null). For the return continuation, of the
954 calls: that meet does not read as that unknown type at 59, reads
as it at 865 and is not decided at 30; of the 859 calls at `-O3`: at
49, at 778 and at 32. The eighteen theorems are of
the model only: THAT A USE OF SIMPLIFY READS AS THE USE OF A RULE, AND
THAT THE TERM OF A RULE IS THE ONE THAT SIMPLIFY MAKES, IS NOT PROVED
HERE.
- TWO OTHER CONTINUATIONS. `apply_renamed_rebuilt`: a call that does
  as the call with two other continuations does is a rebuilding of
  the call, where the two continuations of the call differ and the
  answers permit, at every exit of the call from a start that the
  judgement counts, that the rebuilt term leaves by the other
  continuation with the same values (`world_renamed`). The call with
  two other continuations, run alone, ends as the call does, with
  the continuation of the exit renamed.
- A NEW CONTINUATION. `apply_under_new_rebuilt`: a rebuilding of the
  call under a new continuation, whose handler gives its parameters
  to the return continuation of the call (`call_under_new`), is a
  rebuilding of the call, where what the call returns is accepted by
  that handler, or the answers permit every ending there
  (`returns_accepted`). The term `call_under_new` has the handler
  that gives the parameters as they are. THAT A TERM WHOSE HANDLER
  GIVES OTHER ARGUMENTS IS A REBUILDING OF `call_under_new` IS SAID
  BY NO RULE HERE: the user of the rules has to show it, by the
  rules of an `Apply_cont` and of a `Let_cont` of
  `FlambdaModelExitsSpec.v`, each under its premises
  (`apply_exits_admit` below gives one premise of the rule of a
  `Let_cont`, for the exits of the call).
- THE ENVIRONMENT OF PARAMETERS. `params_start`: an environment
  follows the binding of the parameters of a handler to any values
  in range that the handler accepts. The environment that knows only the
  kinds follows it (`params_start_declared`), and still does after a
  parameter is given a type that every value of its kind has which
  is of what the handler states at its position
  (`params_start_equation`; the property of valuations follows the
  equation, `good_typed`, with a rule for each of the four
  properties of `FlambdaModelExitsSpec.v`). Such an environment is
  that of a use of a call (`results_start_bound`, for
  `apply_exits_shown`), and the exits of a call admit it
  (`apply_exits_admit`, for the handler of a new continuation).
  `fresh_params_exist`: there are variables that an environment
  does not know, as many as wanted.
- A USE WHOSE TYPES SAY MORE THAN THE HANDLER STATES.
  `exits_shown_accepted`: uses that show the exits of a term by a
  continuation for a handler with one metadata show them for a
  handler with another, where every exit of the term by that
  continuation, from a start that the judgement counts, that the
  second accepts is accepted by the first. For a call the use is
  taken at the metadata that states what its types say, where the
  rules above give `results_start`; the premise then says that what
  the call gives the continuation is of what that metadata states.
- THE KIND MADE DIRECT. `call_as_direct`: a call whose callee is,
  from every start, a closure of the code `c` does as the direct
  call of `c` does.
NOT COVERED, each of these by no rule here.
- A NEW CONTINUATION WHOSE HANDLER STATES MORE THAN KINDS, BUT IN ONE
  CASE. The model's machine does not test what a return arity states
  beyond kinds, so nothing gives that what a call returns is of
  what such a handler states. `returns_accepted` is given for a
  handler that states kinds only (`returns_accepted_kinds`), and
  under the answers of a continuation that stays whose handler
  accepts no value that the new handler does not
  (`returns_accepted_kept_at`). By the page, the handler that
  Simplify makes states what the return arity states.
- A USE WHOSE TYPES SAY MORE THAN THE HANDLER STATES OF ITS
  PARAMETERS, BUT UNDER A PREMISE ABOUT THE RUNS. No rule gives
  `results_start` for it at the metadata of the handler.
  `exits_shown_accepted` shows the exits of the call at it where
  every exit that the handler accepts is of what the use states; NO
  RULE HERE GIVES THAT PREMISE: the model's machine tests neither
  what a return arity states beyond kinds nor what is raised. The
  rule decides nothing about what code returns or raises. (By the
  first account such a use is that of a call of code whose result
  types Simplify knows; by the tester's count, the use of the
  exception continuation of 933 of the 954 direct calls that are
  kept and not inlined at the default flags, and of 840 of the 859
  at `-O3`, states what the handler does not.)
- A CALL OF A CLOSURE WHOSE CODE SIMPLIFY REBUILDS UNDER A NEW CODE
  ID. `call_as_direct` asks that the callee is, from every start
  under the environment, a closure of the code that the direct call
  names. On the model's machine a direct call of a closure of other
  code than the code named has no step. So `call_as` fails of a call
  and the direct call of a newer version of the code of its callee
  where there is a start under the environment at which the call has
  a step and its callee is a closure of the older code; of the
  starts at which the call has no step it asks nothing. The model
  states that replacement of another machine
  (`semantics/FlambdaCodeAgeCallsSpec.v`), which no rule here is
  about.
- A call whose exception continuation has gained extra arguments.
- A kind changed in another way; a call that is inlined.
HOW MANY CALLS OF A PROGRAM THE RULES OF THIS PARAGRAPH REACH HAS NOT
BEEN COUNTED BY THE WRITER OF THE RULES.

CLOSED INSTANCES (`FlambdaModelExitsInstances.v`). One term written out,
a loop: the body enters the handler of a continuation with 0; that
handler, at 0, enters itself with 1, and at 1 leaves by a continuation
that the term does not bind; a second handler is applied nowhere. The
first handler has an environment (its parameter defined at its kind) and
the second has none. The file proves, of that term: that a run of it
from the empty start enters the first handler, enters it again, and
leaves (`loop_enters`, `loop_enters_again`, `loop_leaves`), and that the
start is one that the judgements count (`loop_start_counted`); ALL THE
PREMISES of `let_cont_rec_rebuilt` together, twice, with the second
handler gone (`loop_rebuilt_dead_gone`) and with it changed and kept
(`loop_rebuilt_dead_changed`, by `handlers_rebuilt_in_order` with its
premise); all the premises of `let_cont_rec_exits_shown`
(`loop_exits_shown`); `entries_admit` whole (`loop_entries`, in which
`exits_admit_outside_none` has its premise, from the body and from the
handler); `exits_admit_outside_here` with its premise
(`loop_body_entered_here`); and the two properties of
`answers_same_among` from those of the answers of the top
(`loop_answers_avoid`, `loop_answers_stable`). WHAT AN INSTANCE SHOWS:
that the premises of a rule can hold together, of one term, at the
answers of the top and at the property that every valuation has. It does
not show that they hold of a term that Simplify makes, and the rebuilt
handler of the loop is the handler itself. FOR THE RULES OF AN EXIT AT
WHICH EVERY ENDING IS PERMITTED the file has two more terms, each a
non-recursive `Let_cont` of the continuation of the loop around the body
of the loop. `gone`: the handler is a `Switch` with no arm, which goes
wrong from every start; ALL THE PREMISES of `let_cont_invalid_rebuilt`
are proved together (`gone_rebuilt`), the rebuilt term being one
application of another continuation (`loop_body_any`, by
`apply_cont_any_rebuilt` with its premise); a run of `gone` from the
empty start goes wrong, and the rebuilt term leaves (`gone_goes_wrong`,
`gone_rebuilt_leaves`). `short`: the handler is one application; all the
premises of `let_cont_forwarded_closed` (`short_rebuilt`, with
`rebuilt_closed` on the leaf of the shortcut); the two terms leave with
the same world (`short_leaves`, `short_rebuilt_leaves`).
`rebuilt_answers_weaker` with its premise: `loop_body_weaker`;
`rebuilt_closed`: `loop_body_closed`. The statements that the forms keep
the properties, from the answers of the top: `loop_fail_any_same_at`,
`loop_fail_any_same_among`, `loop_fail_any_dropping`,
`loop_fail_any_through`, `loop_any_at`, `loop_closed`.
`answers_closed_least` and `answers_closed_permits`, at answers that
have not the property: `forwarded_closed_least`,
`forwarded_closed_permits`. AND ONE THING THAT NO THEOREM SAYS:
`answers_forwarded` NEED NOT HAVE `answers_fail_any`. The answers of one
instance have it not (`forwarded_not_fail_any`: an application forwarded
to one whose argument has no value); it is a fact of that instance, and
other answers of the form have the property. FOR A CONTINUATION THAT
STAYS the file has two worlds of an exit by the continuation of the
loop, one that its handler accepts and one with no value, which it does
not (`entered_accepted`, `empty_handed_refused`), with what the form
says at each (`kept_at_entered`, `kept_at_empty_handed`: every ending at
the second) and that the form keeps the three properties
(`kept_at_keeps`). ALL THE PREMISES of `let_cont_kept_rebuilt` are
proved together twice. `stays_rebuilt`: of `short`, whose body enters
the handler with a value that it accepts (`loop_body_kept`, by
`rebuilt_kept_at` from the committed leaf, `loop_body_dropping`).
`refused_rebuilt`: of `refused`, whose body applies the continuation to
no argument, rebuilt to a `Let_cont` around an application of another
continuation (`refused_body_kept`, `refused_admits`). AND ONE THING THAT
NO THEOREM SAYS: UNDER THE COMMITTED FORM THAT APPLICATION IS NOT A
REBUILDING OF THAT BODY (`refused_body_not_dropping`, at
`answers_dropping` with no mask); it is a fact of that instance. A run
of `refused` from the empty start goes wrong, and the rebuilt term
leaves (`refused_goes_wrong`, `unused_leaves`). FOR A `Let_cont` THAT IS
NOT MADE AGAIN: `unused`, a `Let_cont` whose body applies another
continuation. All the premises of `let_cont_no_use_rebuilt`
(`unused_no_use_rebuilt`, with `out_shows_none` and `out_any`);
`exits_admit_none` with its premise (`out_admits`);
`rebuilt_let_cont_unused` with its premises, from a rebuilding of
`unused` to itself (`unused_dropped`, `unused_rebuilt_itself`). `jump`:
a `Let_cont` whose handler has no parameter around one application of
its continuation; `rebuilt_let_cont_jump` with its premises, from a
rebuilding of `jump` to itself (`jump_handler_alone`,
`jump_rebuilt_itself`, `jump_admits`); a run of `jump` from the empty
start leaves by the continuation that its handler applies
(`jump_leaves`). FOR THE TOP: a unit that imports one symbol and gives
it to its way out, and an environment that knows that symbol. The start
of the unit is a start under it (`unit_start`), the unit is judged a
refinement of itself from it (`unit_term_refines`), and ALL THE PREMISES
of `refines_from_start_unit` are had (`unit_refines_itself`); what the
unit imports is valid (`unit_imports_valid`); `refines_from_valid_unit`
and `refines_from_valid_tags_unit` with their premises
(`unit_valid_refines`, `unit_valid_tags_refines`); a run of the unit
leaves with the symbol (`unit_leaves`). A judgement at a stronger
property, each with its premise: `unit_term_refines_in_range`,
`loop_body_kept_in_range`, and, for the way down with its two premises,
`loop_body_shown_in_range`. FOR AN `Apply_cont`: `apply_cont_answers_at`
with its premise (`loop_body_answers_at`); an application of two
constants and the same with the two in the other order: all the premises
of `apply_cont_mapped_rebuilt` (`two_mapped`, at the map that reverses a
list) and of `apply_cont_reordered_rebuilt` (`two_reordered`); the first
constant replaced by another, with the premises of
`apply_cont_first_rebuilt` (`two_first_rebuilt`); that the two forms
keep the three properties (`mapped_keeps`, `first_free_keeps`); and a
run of each of the three applications (`two_leaves`,
`two_swapped_leaves`, `two_first_leaves`). FOR A LIST OF OUTER PLACES: a
list of one place, the empty start, and a list of two, with the
environment of the handler of the loop put in front. Each statement
about the lists with its premises (`one_place_known`,
`one_place_known_more`, `two_places_known`, `two_places_first`); what
the property is (`two_places_unfolded`, `two_places_start`,
`one_place_start`); the three statements that keep it, each with all its
premises (`loop_x_defined`, `one_place_extended`, `one_place_follows`).
And THE WAY DOWN OF A `Let_cont` WITH EVERY LIST KEPT, of `short`: the
exits of its body and of its handler (`loop_body_shown_all`,
`loop_body_shown_all_out`, `pass_shown_all`), that its body admits the
environment of the handler at the property with any known list kept
(`loop_body_admits_all`), and all the premises of the committed
`let_cont_exits_shown` at that property (`short_shown_all`); what that
gives of the run of `short` (`short_exit_covered`);
`exits_shown_all_here` (`loop_body_shown_here`) and
`exits_shown_all_within` with its premises (`loop_body_shown_within`).
It shows that the committed rule of a `Let_cont` can be used with every
list kept, of one term; it says nothing of a way down of Simplify.

CLOSED INSTANCES OF THE RULES FOR A CALL
(`FlambdaModelCallsInstances.v`). A static environment that binds one
code, which gives its one parameter to its return continuation; a call
of unknown arity of a variable that holds a closure of that code, to one
argument, a variable that holds a tagged immediate; and the environment
that defines the two variables. The file proves: that the start is one
that the judgements count (`call_start_counted`) and that a run of the
call leaves by its return continuation with the argument
(`the_call_leaves`); `quiet_keeps_statics` with its premise, of the call
under a `Let_static` that binds deleted code only
(`under_deleted_keeps_statics`, `under_deleted_leaves`);
`apply_leaves_by` and `apply_returns_kinds` with their premises, of that
run (`the_call_leaves_by`, `the_call_returns_kinds`). THE WAY DOWN: all
the premises of `results_start_declared`, with `good_declares_always`
(`result_follows`); `apply_exits_shown` with its premise
(`the_call_shown`), and what it gives of the run: a use whose variable
holds the value that the call returned (`the_call_exit_covered`);
`apply_exits_shown_other` with its premises (`the_call_shown_other`).
The same at a property with a list of one outer place, the tags and the
range: `declared_knows` with its premise, in `outers_known_more`
(`call_places_known_more`); `good_declares_tags`, `good_declares_range`
and `good_declares_within_all`, each with all its premises
(`result_declares_tags`, `result_declares_range`,
`result_declares_all`); a start of the call that has the property
(`call_start_all`); the use and the run (`result_follows_all`,
`the_call_shown_all`, `the_call_exit_covered_all`). THE WAY UP, under a
property of valuations that says that the argument holds the constant: a
start that has it (`call_start_pinned`); the constant has the value of
the argument (`arg_as_const`); `call_as_simples`, `call_as_same` and
`call_as_trans`, each with all its premises (`the_call_as_const`,
`the_call_as_itself`, `the_call_as_const_in_two`); all the premises of
`apply_rebuilt_as`, at the answers of the top (`the_call_rebuilt`); the
rebuilt call ends, and leaves as the call does (`the_call_rebuilt_ends`,
`the_call_const_leaves`). THE SECOND STAGE, OF THE SAME CALL. Two other
continuations: `with_continuations_same` and `world_renamed_parts`, of
the call and of its exit (`the_call_with_its_own`, `returned_renamed`);
all the premises of `apply_renamed_rebuilt`, under answers that permit
the same values by the two other continuations
(`the_call_renamed_rebuilt`); the rebuilt call ends
(`the_call_renamed_ends`). A new continuation: `returns_accepted_kinds`
and `returns_accepted_kept_at`, each with all its premises
(`the_call_returns_accepted`, `the_call_returns_accepted_kept`); all the
premises of `apply_under_new_rebuilt`, at the answers of the top, for a
handler that states the kind only and the term `call_under_new` itself
(`rebuilt_itself`, `the_call_under_new_rebuilt`); that term ends, and
leaves as the call does (`the_call_under_new_ends`,
`the_call_under_new_leaves`). The environment of parameters, for a
handler that states of its parameter that it is not null: all the
premises of `params_start_declared` (`result_params_start`) and of
`declared_in_scope` (`call_y_in_scope`); the type that the variable is
given is the model's type of the kind `Value` with a subkind that says
nothing, which every value of the kind has (`result_type_of_all`); all
the premises of `params_start_equation`, with `good_typed_always`
(`typed_params_start`); `results_start_bound` with its premises, and
`apply_exits_shown` of the first stage with it (`typed_follows`,
`the_call_shown_typed`), and what it gives of the run
(`the_call_exit_covered_typed`); `apply_exits_admit` with its premise,
and what it gives of the run (`the_call_admits_typed`,
`the_call_exit_admitted`). The same at a property with a list of one
outer place, the tags and the range: `good_typed_tags`,
`good_typed_range` and `good_typed_within_all`, each with all its
premises (`result_type_tags`, `result_typed_tags`, `result_typed_range`,
`result_typed_all`), and `params_start_equation` at that property
(`typed_params_start_all`). `fresh_params_exist`, of the environment of
the call (`call_env_fresh_params`). A call made direct, under a property
of valuations that says that the callee holds the closure: a start that
has it (`call_start_callee_pinned`); all the premises of
`call_as_direct` (`the_call_as_direct`); with `apply_rebuilt_as`, the
direct call is a rebuilding of the call at the answers of the top, and
it leaves as the call does (`the_call_direct_rebuilt`,
`the_call_direct_leaves`). A use at a handler that states less, OF AN
APPLICATION OF A CONTINUATION TO A CONSTANT THAT IS NOT NULL, NOT OF A
CALL: every exit of it is accepted by a handler that states that its
parameter is not null (`gives_const_accepted`); all the premises of
`exits_shown_accepted`, for a handler that states the kind only
(`gives_const_shown`), and what it gives of the run
(`gives_const_exit_covered`). At that term `apply_cont_exits_shown`
gives the conclusion too, for any handler: the instance shows that the
premises of the rule hold together, not that the rule is needed there.
THE TYPE OF THESE INSTANCES SAYS NO MORE THAN THE KIND; no instance here
has a type that says what a handler states beyond it. WHAT AN INSTANCE
SHOWS: that the premises of a rule can hold together, of one call. It
does not show that they hold of a call that Simplify makes.

THE PARAMETERS THAT A HANDLER LOSES. `params_dropped_refines` and
`params_dropped_refines_under` are about a relation between two whole
terms: removing a parameter changes the binder and every application in
its scope together. The relation is the one that the model's own proof
of its pass uses, written again in a Spec file, rule for rule, to be
reviewed; the proof maps each rule to the rule of the model, by the
forms of a term. IT IS WRITTEN AGAINST THE MODEL AS IT IS SINCE ITS
STAGE 140: that stage added one rule to the model's `drops`, for a `Let`
of a set of closures (`Let_set_of_closures`, a constructor that the
stage added), kept as it is over two bodies that are related, and
`params_dropped` has that rule (`Dropped_let_set`), with its case in the
Proofs file. Nothing is removed from a set of closures, and a `Let` of
one is not removed. The 179 rules for exits do not use the relation:
they use the masks of that file (`dropped`, `mask_fits`,
`metadata_kept`) in the rules of a `Let_cont` whose handler loses
parameters, and `dropped` and `mask_fits` in two rules of a handler put
where its one application is.

A CLOSED INSTANCE OF THE RELATION (`FlambdaModelParamsDroppedInstances.v`).
Two terms written out: a non-recursive `Let_cont` whose handler has
two parameters and uses the first, around a `Let` of a set of one
closure and an application of the continuation to 0 and 1; and the
same with the second parameter and the second argument gone. The file
proves that the relation relates them with no mask in scope
(`pair_dropped`, in which the rule `Dropped_let_set` is used), so THE
PREMISE OF THE TWO THEOREMS IS HAD, and applies the two theorems
(`pair_refines`, `pair_refines_under`); and that a run of each term
from the empty start leaves by the same continuation with the same
value (`pair_source_leaves`, `pair_target_leaves`). It shows that the
premise can hold of a term with a `Let` of a set of closures; it says
nothing of a term that Simplify makes.

WHAT THE TARGET PRINTS UNDER `Axioms:` for each of the 214: "Closed
under the global context".

THE COUNT. This unit adds 214 theorems to what the target prints: 84
when it came (the target then printed 193), 20 with the shortcut and the
range of a valuation, which came after the units of the three sections
that follow (the target printed 199 before them and prints 219 with
them), 10 with the rules of a handler put where its one application is
(the target printed 259 before them and prints 269 with them), 7 with
the rules of a recursive `Let_cont` (the target printed 376 before them
and prints 383 with them), 19 with the rules of an exit at which every
ending is permitted (the target printed 383 before them and prints 402
with them), 41 with the rules of a continuation that stays, of a
`Let_cont` that is not made again, of the top from another environment
and at a stronger property, of an `Apply_cont` whose values are mapped
and of a list of outer places kept (the target printed 436 before them
and prints 477 with them), 15 with the rules of a call that is kept (the
target printed 477 before them and prints 492 with them), and 18 with
the second stage of the rules for a call (the target printed 519 before
them and prints 537 with them).

## The range of the valuation of the target of a join

ONE THEOREM OF THE MODEL, AND NONE ABOUT SIMPLIFY:
`target_valued_in_range` in `FlambdaModelJoinTargetRangeSpec.v` (to be
reviewed: its two definitions and its statement; the proof in
`FlambdaModelJoinTargetRangeProofs.v`). The two files name the model
only and are here until the model's folder takes them (their place is
beside `types/join/FlambdaJoinInTermsSpec.v`).

WHAT IT IS FOR. The model's contract of a join of environments
(`join_admits_use` of `types/join/FlambdaJoinSpec.v`) gives, for a use
and a valuation of that use, a valuation of the target. It says of
that valuation that it satisfies the target, that it gives the
variables that the use and the source know what the valuation of the
use gives them, and that the definitions of the analysis hold in it.
IT DOES NOT SAY that this valuation gives a value to every variable
that the target knows, nor that the values are in range
(`wellformed/FlambdaRangeSpec.v`). The rules for exits ask both of
the valuation of a start where the property carried is the range
(the second part of `known_in_range`, `FlambdaModelExitsSpec.v`).
This theorem gives both, under premises.

WHAT IT SAYS. No join is named: the statement is about the inputs of
a join, a target and an analysis that the reader gives, ONE use at an
index, a valuation, and a second valuation. THE SEVEN PREMISES (after
the one that says that the use is the use at that index):
- the use knows every variable that the source knows;
- every variable that the target knows is known to the source or has
  a definition in the analysis (`definitions_in_joined_envs`);
- the analysis speaks of the uses as the contract says
  (`analysis_describes_uses` of `FlambdaJoinSpec.v`);
- every definition of a variable that the source does not know has a
  `Simple` at this use (`kept_defined_at` of
  `FlambdaJoinInTermsSpec.v`);
- a constant that a definition has at this use is in range
  (`constants_of_definitions_in_range`, of this file);
- the valuation of the use gives a value in range to every variable
  that the use knows (`valued_in_range`, of this file);
- the second valuation gives the variables that the source knows what
  the first gives them, and the definitions hold in it
  (`agrees_on_known`, `definitions_hold` of `FlambdaJoinSpec.v`).
THEN the second valuation gives a value in range to every variable
that the target knows.

WHERE THE PREMISES COME FROM, AND WHICH ARE OWED.
- The third is a part of the model's `join_guarantees`. The fourth is
  what the model's test `kept_defined_at_uses_b` gives at a use that
  is not bottom. The last is in the conclusion of `join_admits_use`.
  The sixth is the property at the use.
- THE FIRST IS OWED by who uses the theorem (that a use knows what
  the source knows).
- THE SECOND IS OWED, AND IT IS NOT TRUE OF EVERY JOIN. It fails
  where the target knows a variable that the source does not know
  and that has no definition in the analysis. IT FAILS OF THE
  MODEL'S OWN JOIN ON INSTANCES, computed and not proved, in no file
  of this folder: the join brings into the target, under its own
  name, a variable that the uses know and that the source does not
  know, and the analysis has no definition for it. On some of the
  instances every use knows the variable; on others one use of two
  does. REACH (the tester's count of 27 November 2026 on the 1021
  .fl test units of the tree; the compiler's Simplify with the n-way
  join, which is not the default; counted in the compiler, not in
  the model): the join of the uses of a continuation defines in its
  result a variable of the environments joined at 502 of 2516 joins
  at the default level, and at 724 of 3133 at -O3. Whether a meet of
  the last phase of a join can define such a variable too is not
  known here. This pair builds and proves no join at which it fails.
  TWO CLOSED INSTANCES, of the section "The model's join for runs,
  and the exits of a body at a join", below.
  `joined_in_range_witnessed` has the premise with nothing to show:
  its target knows no variable. At `use_witness_not_in_range` IT
  FAILS: the target is CHOSEN, and the contract of a join is proved
  of it; NO JOIN IS COMPUTED THERE.
- THE FIFTH IS OWED by who uses the theorem: that a constant of a
  definition of the analysis is in range. `joined_in_range_witnessed`
  has it with nothing to show: its analysis has no definition.

WHAT IT DOES NOT GIVE.
- Nothing of the static environment: `known_in_range` also asks
  `statics_in_range` of it (`wellformed/FlambdaRangeSpec.v`): that
  the numbers of every code that is bound are in range
  (`code_numbers_in_range`), and that what every symbol is bound to
  is in range. The join does not change the static environment.
- Nothing of the names under a relation of the tag (`tags_of_blocks`
  of `FlambdaModelTagsSpec.v`).
- Nothing of a variable that the valuation gives a value to and that
  the target does not know.
- Nothing of Simplify: that a call of Simplify's join has these
  premises is not proved here.

WHAT RESTS ON WHAT. The proof applies two lemmas of Proofs files of
the model that no statement of a Spec file names: `is_bound_lookup`
(`terms/FlambdaMapProofs.v`) and `simple_of_kind_var_known`
(`types/join/FlambdaJoinEnvProofs.v`). If the model changes one of
those names, this target fails.

THE COUNT. This unit adds 1 theorem to what the target prints. The
target printed 402 before it and prints 403 with it.

## The range of the valuation of the target of a join, at one use

ONE THEOREM OF THE MODEL, AND NONE ABOUT SIMPLIFY:
`target_valued_in_range_at_use` in
`FlambdaModelJoinTargetRangeUseSpec.v` (to be reviewed: its
statement; it has no definition of its own; the proof in
`FlambdaModelJoinTargetRangeUseProofs.v`). The two files name the
model only and are here until the model's folder takes them, with
the pair of the section before this one.

WHAT IT IS FOR. The second premise of `target_valued_in_range` (the
section before this one) fails of a join that BRINGS A VARIABLE IN:
a variable that the target knows, that the source does not know and
that the analysis has no definition for. The join has put in the
target, under its own name, a variable that uses know. This theorem
has the conclusion of `target_valued_in_range` at a use that knows
every such variable.

WHAT IT SAYS. The statement of `target_valued_in_range`, for ONE use,
with two premises changed and the others the same:
- the second has one case more: every variable that the target knows
  is known to the source, OR TO THIS USE, or has a definition in the
  analysis (`definitions_in_joined_envs`);
- the last asks that the second valuation gives the variables that
  THE USE knows what the first gives them (`agrees_on_known` at the
  use), where `target_valued_in_range` asks it of the variables that
  the source knows. Under the first premise (the use knows every
  variable that the source knows) this asks more. The conclusion of
  `join_admits_use` has both.
THEN the second valuation gives a value in range to every variable
that the target knows. The two definitions that the statement names
(`valued_in_range`, `constants_of_definitions_in_range`) are those of
`FlambdaModelJoinTargetRangeSpec.v`. NEITHER OF THE TWO THEOREMS IS
SHOWN FROM THE OTHER HERE: this one asks less in its second premise
and more in its last.

WHERE THE PREMISES COME FROM, AND WHICH ARE OWED.
- THE SECOND IS OWED. It says of this use that it knows every
  variable that the target knows, that the source does not know and
  that the analysis has no definition for. IT FAILS AT A USE THAT
  DOES NOT KNOW ONE OF THEM. On instances of the model's own join
  (computed and not proved, in no file of this folder) one use of
  two knows such a variable: there the premise fails at the other
  use. ITS REACH IS NOT COUNTED: the count of the section before
  this one is of the joins at which the compiler's n-way join
  defines in its result a variable of the environments joined, and
  not of the uses that know that variable.
- The others are as in the section before this one. The third is a
  part of the model's `join_guarantees`. The fourth is what the
  model's test `kept_defined_at_uses_b` gives at a use that is not
  bottom. The two clauses of the last are in the conclusion of
  `join_admits_use`. The sixth is the property at the use. THE FIRST
  IS OWED by who uses the theorem. THE FIFTH IS OWED by who uses the
  theorem: that a constant of a definition of the analysis is in
  range. The closed instance `in_range_use_witnessed` has it with
  nothing to show: its analysis has no definition.

WHAT IT DOES NOT GIVE. Nothing at a use that does not know a
variable that the join brings in. And what the theorem of the
section before this one does not give: nothing of the static
environment; nothing of the names under a relation of the tag;
nothing of a variable that the target does not know; nothing of
Simplify (that a call of Simplify's join has these premises is not
proved here).

WHAT RESTS ON WHAT. The Spec file imports
`FlambdaModelJoinTargetRangeSpec.v` for the two definitions. The
proof applies the two lemmas of Proofs files of the model that the
proof of `target_valued_in_range` applies, and that no statement of
a Spec file names: `is_bound_lookup` (`terms/FlambdaMapProofs.v`) and
`simple_of_kind_var_known` (`types/join/FlambdaJoinEnvProofs.v`). If
the model changes one of those names, this target fails.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 559 before it and prints 560 with it.

## A witness: the property of the tags does not pass a join of the model

A WITNESS, NOT A RESULT ABOUT SIMPLIFY. TWO THEOREMS ABOUT ONE JOIN
THAT THE MODEL'S FUNCTIONS COMPUTE: `tags_instance_target` and
`tags_do_not_pass_join` in `FlambdaModelTagsJoinInstanceSpec.v` (to be
reviewed: how the inputs are made, the two valuations and the two
statements; the proofs, by computation, in
`FlambdaModelTagsJoinInstanceProofs.v`). The two files name the model
and `FlambdaModelTagsSpec.v`.

WHAT IT IS FOR. The rules of the tags of the section before this one
carry `tags_of_blocks` (no name under a `Get_tag` relation, at any
depth of a type of the environment, holds an immediate) along the
steps of an environment. A theorem about the handler of a
continuation needs the property of the valuation of the target of a
join. This pair shows that it cannot be had in general: here is a
join at which it fails.

THE JOIN. The source knows three variables, of which `p` is the
parameter. There are three uses: `p` is one of the immediates 0 and
1 at the first, a block of tag 0 at the second, a block of tag 1 at
the third (a value of a type with constant constructors and
constructors with an argument). The join is `model_join` of the
model's `types/join/FlambdaJoinMeet.v`, the model's counterpart of
the compiler's n-way join of environments, with `compiler_choices`.
A CALL OF IT IS NOT A RUN OF SIMPLIFY.
- `tags_instance_target`: there are three uses; the target is not
  bottom; the type of `p` in the target is a variant that may be an
  immediate, with a variable for the result of `Is_int` and a
  variable, 6, for the result of `Get_tag`; and "6 is the tag of
  `p`" is in the extension for blocks of that type. So `p` is among
  the names under a `Get_tag` relation of its own type.
- `tags_do_not_pass_join`, for every static environment, of the
  valuation of the first use that the Spec file writes, in which `p`
  holds the immediate 0 (A VALUATION: no term is stepped and no run
  is observed or proved): the
  valuation of the use satisfies the use and the source strictly,
  has `tags_of_blocks` at the use, and gives a value in range to
  every variable that the use knows; a valuation of the target
  satisfies the target strictly, agrees with the valuation of the
  use on what the use and the source know, has the definitions of
  the two maps of the analysis hold, and gives a value in range to
  every variable that the target knows; and NO VALUATION that agrees
  with the valuation of the use on what the use knows has
  `tags_of_blocks` at the target.

WHAT IT DOES NOT SHOW.
- Nothing of the compiler: the join is the model's. The join that
  Simplify runs by default is the compiler's binary join, of which
  the model has no transcription (decision D61).
- Nothing of a join other than this one.
- Not that a claim about a meet is false of this valuation: only
  that its premise `tags_of_blocks` is.
- Not that a machine reaches the first use with this valuation: the
  two valuations are written in the Spec file.

THE COUNT. This unit adds 2 theorems to what the target prints. The
target printed 297 before them and prints 299 with them.

## The property of the tags as the meaning of types reads a type

TEN THEOREMS OF THE MODEL ONLY, in `FlambdaModelTagsReadSpec.v` (to
be reviewed: the definitions and the statements; the proofs in
`FlambdaModelTagsReadProofs.v`), AND TWO DEFINITIONS THAT ARE STATED,
NOT PROVED. The two files name the model and
`FlambdaModelTagsSpec.v`.

WHAT IT IS FOR. The rules of the tags carry `tags_of_blocks` (no
name under a `Get_tag` relation, at any depth of a type of the
environment, holds an immediate). The witness of the section before
shows that a join of the model does not keep it: the join puts "a
variable is the tag of `x`" in the extension for blocks of the type
of `x` where `x` may be an immediate. A property that is to be
carried through a join must not ask that relation where `x` is an
immediate.

THE PROPERTY, `tags_read`. It goes down a type WITH THE VALUE that
the type is asked of, by the recursion of the meaning of types
(`type_satisfied`): of a variant and an immediate, the type of the
immediates and the extension for immediates; of a variant and a
block, the case of the tag of the block, its fields with the values
of the fields, the extension of the case and the extension for
blocks; of a boxed number, its contents; of a closure, the case of
its slot; of an extension, each equation with the value of its
name. ONE THING IS ASKED, at a type of naked immediates given by a
head: each `Get_tag` relation of the head is on a name that holds no
immediate, if it holds a value. An environment has the property if
each of its names that has a value has it of its type. The meaning
of types reads a `Get_tag` relation at exactly these places, and
accepts there a name that holds an immediate, with any number; so,
of a valuation that satisfies an environment, the property says that
the environment is satisfied also when `Get_tag` is read as "the
value is a block and the number is its tag". (That sentence is a
reading; no theorem states it.)

WHAT IS PROVED.
- `type_tags_give_tags_read`, `tags_give_tags_read`: the old
  property gives this one, of a type (and every value) and of an
  environment. That serves only where the old property is known, as
  at the top of a unit.
- `type_tags_read_agreeing`: the property of a type depends on the
  valuation only through the variables that the type mentions.
  `tags_read_agreeing`: of an environment that is well formed, only
  through the variables that the environment knows.
- `tags_read_blocks`: with strict satisfaction, a name whose type is
  "the tag of `m`", IF THAT NAME HAS A VALUE, holds a naked immediate
  that is the tag of the block that `m` holds: what the Switch on a
  tag takes (`tags_blocks`, with this property).
- `tags_read_create`, `tags_read_defined`, `tags_read_params`,
  `tags_read_typed`, `tags_read_aliased`: the environment that knows
  nothing has it, and a variable defined, the parameters of a
  handler, a name given a type and two `Simple`s made equal keep it,
  under the premises of the same steps for `tags_of_blocks`; the one
  of a name given a type asks that the new type has the property of
  the value of the name.

STATED, NOT PROVED. Two definitions of the Spec file, whose names
end in `_not_proved` and not in `_statement`; no theorem has them.
- `tags_read_kept_by_meet_not_proved`: the model's meet keeps the
  property.
- `tags_read_kept_by_join_not_proved`: the model's join keeps it. It
  is of `model_join` only.
What is known of them is in their rows of the table. In short: one
closed instance of each is proved, and a test that is proved to
decide the property found no failure on joins and meets that the
model computes; neither is a proof. They are not proved because
each is about what the model's meet or join does on values, and the
model has not shown that its own meet is right on values (the
model's statement that its join is, `model_join_admits_use_statement`
of `types/join/FlambdaJoinMeetSpec.v`, takes that of the meet as a
premise). WHAT A UNIT CARRIES IN THEIR PLACE: `tags_read` of the
static environment, of the valuation and of the environment after
the join or the meet, as a premise of its own.

WHAT THAT PREMISE LEAVES OUT, as far as is known. The model's file
of the meaning of types says (`types/grammar/FlambdaTypeMeaningSpec.v`,
its head at `Get_tag`) that the compiler's unboxing records the
relation of a parameter that may be an immediate, and passes the tag
0 on the paths where it is one. On such a path the variable of the
tag has the type "the tag of `x`" and `x` holds an immediate:
`tags_read` is false there by its definition, as `tags_of_blocks`
is. So a unit that carries `tags_read` as a premise says nothing of
those paths. What else the premise leaves out is not known.

WHAT IT DOES NOT SHOW. Nothing of the compiler, and nothing of
Simplify: the theorems are of the model. Not that a join or a meet
keeps the property. Not that an environment that Simplify makes has
it.

THE COUNT. This unit adds 10 theorems to what the target prints. The
target printed 403 before them and prints 413 with them.

## A test that decides the property of the tags

TWO THEOREMS OF THE MODEL ONLY: `type_tags_read_b_iff` and
`tags_read_b_iff`, in `FlambdaModelTagsReadTestSpec.v` (to be
reviewed: the functions of the test and the two statements; the
proofs in `FlambdaModelTagsReadTestProofs.v`). The two files name
the model and `FlambdaModelTagsReadSpec.v`.

WHAT IT IS FOR. `tags_read` is a proposition. To ask it of an
environment and a valuation that are given whole (in a proof by
computation, or in a test), a function that answers a boolean is
needed, and the knowledge that its answer is the property.

THE TEST. Each function is written beside the one of
`FlambdaModelTagsReadSpec.v` that has its name without `_b`, and
beside the model's test of the meaning of types
(`type_satisfied_b`, `types/grammar/FlambdaTypeMeaningBoolSpec.v`),
which it follows case by case. Where the meaning's test answers
`false` because the value is not in the type (a variant asked of a
value that is no immediate and no block, a boxed number asked of a
value that is no box), this test answers `true`: nothing is read
there.

WHAT IS PROVED.
- `type_tags_read_b_iff`: for every static environment, valuation,
  value and type, the test answers `true` exactly when the type has
  the property of the value.
- `tags_read_b_iff`: the same of an environment.

WHAT IT DOES NOT SHOW. Nothing of the compiler and nothing of
Simplify. An answer `false` is about one valuation, in the model's
terms: not that a term has that valuation where Simplify has that
environment. An answer `true` on some valuations is a test, not a
proof of a statement about all.

THE COUNT. This unit adds 2 theorems to what the target prints. The
target printed 413 before them and prints 415 with them.

## Witnesses: the property of the tags on two joins and a meet of the model

WITNESSES, NOT RESULTS ABOUT SIMPLIFY. THREE THEOREMS, BY
COMPUTATION: `tags_read_join_witness`, `tags_read_at_lost_instance`
and `tags_read_meet_witness`, in
`FlambdaModelTagsReadInstancesSpec.v` (to be reviewed: how the
second and the third instance are made, the valuations and the
three statements; the proofs in
`FlambdaModelTagsReadInstancesProofs.v`). The two files name the
model, `FlambdaModelTagsSpec.v`, the witness pair of the join and
the pairs of the property and of its test.

WHAT IT IS FOR. Two definitions of `FlambdaModelTagsReadSpec.v` are
STATED, NOT PROVED: the model's join keeps `tags_read`
(`tags_read_kept_by_join_not_proved`), and the model's meet keeps it
(`tags_read_kept_by_meet_not_proved`). A statement with many
premises may be true because its premises never hold together.
These witnesses show, for each of the two, one join or meet and
valuations at which every premise holds and the conclusion with
them; and, at one more join, a valuation that the premise at the
source excludes (the theorem of that join does not say what the
target has for that valuation).

THE FUNCTIONS are the model's: `model_join` and `model_add_equation`
of `types/join/FlambdaJoinMeet.v`, with the compiler's choices. A
CALL OF ONE OF THEM IS NOT A RUN OF SIMPLIFY. Each valuation is
written in the Spec file: no term is stepped.

- `tags_read_join_witness`: the join of the witness pair of the
  join (three uses of a parameter `p`: an immediate; a block of tag
  0; a block of tag 1), at its first use, of the valuation in which
  `p` holds an immediate. The premises of
  `tags_read_kept_by_join_not_proved` hold, each as it is written
  there and in that order; `tags_of_blocks` fails at the target;
  `tags_read` holds at the target. That join LEARNS a `Get_tag`
  relation: the target has "a variable is the tag of `p`" in the
  extension for blocks of the type of `p`, and no use has it.
- `tags_read_at_lost_instance`: a second join. Its source has "`t`
  is the tag of `y`", and its first use has replaced the type of
  `t`. A valuation in which `y` holds an immediate has not
  `tags_read` at the source: the premise at the source leaves it
  out. A valuation in which `y` holds a block, of which `t` is the
  tag, satisfies the use, the source and the target, and has
  `tags_read` at the three.
- `tags_read_meet_witness`: a meet on a name `q` that copies the
  type of `p`, with its extension, into the extension of a case of
  the type of `q`. The premises of
  `tags_read_kept_by_meet_not_proved` hold, in its order, and its
  conclusion. (A property that asks the relations of an extension
  only at the top of the type of a name fails after this meet;
  `tags_read` goes down a type with the value, and holds.)

WHAT IS KNOWN BESIDE THESE, of the two definitions that are not
proved: A TEST OUTSIDE THIS TREE, NOT A PROOF. The test function of
the section before this one was evaluated on joins and meets that
the model's functions compute.
- WHAT IT ENUMERATES. For a join: each use that is not bottom, each
  choice of values for the variables of the use from a short list,
  and each choice for the variables of the target. For a meet: each
  choice of values for the variables. Two of the lists have a value
  twice, so THE CASES COUNTED ARE NOT ALL DIFFERENT VALUATIONS.
- WHAT IT CHECKS OF A CASE before it counts it. For a join: the
  valuation of the use passes the boolean test of satisfaction at
  the use and at the source, and the test of the property at both;
  the valuation of the target agrees with it, passes the test of
  satisfaction at the target, and the definitions of the analysis
  hold. For a meet: the valuation passes the test of satisfaction
  after the meet, the test of the property before it, and the test
  of the property of the type added, at the value of the name.
  THESE ARE SOME OF THE PREMISES OF THE TWO DEFINITIONS, NOT ALL:
  that the environment fits (`typing_env_fits`) is not tested, and
  satisfaction is tested name by name, which is not the whole of
  strict satisfaction. A case counted is not a full witness. THE
  FULL WITNESSES ARE TWO OF THE THEOREMS ABOVE,
  `tags_read_join_witness` and `tags_read_meet_witness`: each has
  every premise of its definition and its conclusion. The theorem
  `tags_read_at_lost_instance` is not one: it says that the premise
  at the source excludes one valuation, and gives facts of another.
- THE COUNTS. 20 joins, 12519 cases: the property is false at the
  target in none. 28 meets, 18098 cases: false after none. Of the 28
  meets, 12 (4430 cases) answer nothing if the model's meet is given
  a join that answers nothing in the place of the model's join. That
  is how "the meet needs the join" was seen; no call was recorded.
- BY THE SAME TEST, AND NOT BY THE THEOREM
  `tags_read_at_lost_instance`: the join of the second instance
  without the premise at the source, 952 cases, false at the target
  in 340. The old property `tags_of_blocks`, by the same count on 16
  of the joins: 9659 cases, false in 1734, all at the join of the
  first instance.

WHAT IT DOES NOT SHOW.
- The two definitions: three instances and a test do not show a
  statement about every join and every meet.
- Nothing of the compiler: the joins and the meet are the model's.
  The join that Simplify runs by default is the compiler's binary
  join, of which the model has no transcription (decision D61 of
  the model's `DECISIONS.md`).
- Not that a machine reaches a use with one of these valuations.

THE COUNT. This unit adds 3 theorems to what the target prints. The
target printed 415 before them and prints 418 with them.

## Apply_cont: the way down and the way up

TWO THEOREMS about `Simplify_apply_cont_expr.v` of Simplify. It rests
on the model's rules for exits of the section before; it brings the
shared contracts of the typing environment
(`SimplifyTypingEnvContractsSpec.v`).

THE WAY DOWN, `simplify_apply_cont_down` (`SimplifyApplyContSpec.v`).
Under the readings of `SimplifyExprReadingsSpec.v`, the groups of
contracts and ALL the premises that the statement shows, let the accumulator
read as `tenv`, the `Apply_cont` as the model's `ac_m` whose arguments
may occur in terms, the recorded uses as `old`, and the arity recorded
for the continuation as the metadata of its handler. A `down_to_up`
that gives `Q` on return for every accumulator whose uses of each
continuation `k` read as `new ++ old k`, where `new` shows the exits of
`ac_m` by `k` (`exits_shown`), and for data that describe `ac_m`
(`apply_cont_data`), makes `simplify_apply_cont` give `Q` on return.
The number of new uses is not stated. The exits shown are those of runs
that start under `tenv` with `good`, with closed static code, in range,
and with values of the kinds and subkinds of the handler's parameters.

THE PREMISES that the statement shows, each NOT COVERED by a contract:
the environment fits (`typing_env_fits`); for each argument, at the
kind of its parameter, WHEN THE MODEL'S LOOKUP ANSWERS a canonical
element, that element may occur in terms and is of that kind, and so is
the type answered (`args_of_kinds`; this shuts out ill-kinded code); the
typing environment of the accumulator answers the 64-bit width
(`use_width_is_64`; false of a 32-bit build); `good` gives a valid
static environment and that no name under a `Get_tag` relation holds an
immediate, and the meets keep it (`good_meet_valued`,
`good_kept_by_meets`); and THAT THE ENVIRONMENT ANSWERED BY EACH MEET OF
THE FOLD WITH THE UNKNOWN TYPE OF A SUBKIND STILL FITS, a premise about
the run (`fold_meets_keep`, made of `meet_keeps` for every meet): no
field claims what such a meet keeps. A check outside this tree shows
the premises on `good` met by `with_tags` of a valid static
environment; no instance of a whole run is given.

THE WAY UP, `rebuild_apply_cont_up` (`SimplifyApplyContUpSpec.v`). Under
the readings of `SimplifyExprUpReadingsSpec.v`, the groups of contracts
and ALL the premises that the statement shows (no trap action, no
specialised use, no shortcut, no rewrite, no handler inlined in place;
the continuation stays or is unreachable), where Simplify's data
describe `ac_m`, the accumulator reads as the answers `after` and its
free names as `names`: an `after_rebuild` that gives `Q` on return for
every rebuilt term that reads as a term `e'` with
`rebuilt_under good tenv after (Apply_cont ac_m) e'`, and for an
accumulator with the same upwards environment and the free names of
`e'` added, makes `rebuild_apply_cont` give `Q` on return.
`rebuilt_under` is relative to `after` and to starts with `good`, with
closed static code and in range (`start_in_range`); it is not
refinement by itself: with `answers_same` and closed code of both terms
it gives a refinement restricted to starts in range, and the rules that
carry it to a unit ask in addition that the numbers of the source are
in range. Where the continuation is unreachable, the branch of
Simplify's text builds `Invalid`, and `after` permits only `Fails`;
that does not prove that it is unreachable.

NOT COVERED: a continuation with a parameter of a subkind that the
model has not (the intended reading `subkind_of` reads none there, so
its arity does not read; the reading is a parameter and nothing forces
it); on the way up, an `Apply_cont` with a trap action, a use
specialised to another continuation, a continuation with a shortcut, a
rewrite of its arguments, or a handler inlined in place.

NOT SAID: that either function returns, or that its callback is
called; anything of a run that fails or does not end. The limits of
every theorem over the contracts are in the head of
`SimplifyContractsSpec.v`.

THE NEW GROUPS OF CONTRACTS, each field ASSUMED, with its evidence:
`texts` (10 fields), `cmaps` (4), `apply_conts` (3), `simplified` (1)
and `library` (2) in `SimplifyExprContractsSpec.v`; `up_texts` (9) and
`up_terms` (11) in `SimplifyExprUpContractsSpec.v`; the shared
`environments` (14) in `SimplifyTypingEnvContractsSpec.v`, of which the
way down uses six (`meet_answer_reads`, `meet_ok`, `meet_terms`,
`meet_alias_left`, `subkind_type_reads`, `subkind_type_ok`). A field
that says a declared function runs as its Rocq text refers to that text
and writes out none. WHAT WAS TESTED: no field of the two files of
contracts fails a run of the tests of the contracts; for a field that
says a function runs as its text, the compiler's function and the OCaml
extracted from its text agree on the inputs tried (one OCaml state, the
extraction trusted). Five fields (`cont_of_injective`, `cmap_find_opt`,
`ac_get_continuation`, `ac_get_args`, `ac_import_continuation`) hold
under the readings that the test uses (the compiler's own getters) and
by reading the source; under an arbitrary reading nothing is shown, and
every one of them stays ASSUMED. WHAT THE TARGET PRINTS UNDER
`Axioms:`: 163 names for the way down and 171 for the way up, each a
name that Simplify's Rocq text declares and does not define; no name of
the model and no name of this folder.

THE COUNT. This unit adds two theorems to what the target prints. The
target then prints 195 theorems.

EVERY OUTER PLACE KEPT. The model's rules that give the handler of a
non-recursive `Let_cont` its start ask, of the exits of the body,
`exits_shown` at `within good tenv vars` for every `vars`: the valuation
of a use is `good`, still satisfies the environment of the `Let_cont`
strictly, and gives its variables in scope the values of the variables
where the body started. The landed way down tells the continuation
`exits_shown` at `good` only, which does not give it.
`simplify_apply_cont_within` (`SimplifyApplyContWithinSpec.v`) tells it
the exits at `within_all good outers` for every list of outer places
whose environments are well formed and whose variables the environment
knows (the model's `exits_shown_all`; with no place it is the landed
form, and with the place of a `Let_cont` put in front it is what its
rules ask), and that the environment of each new use keeps the
environment of the call (the form's `uses_know`). It tells it too that
`kept dacc dacc'` holds, for any relation `kept` between accumulators
that is transitive and that the two calls of the function on the
accumulator keep (`DA.record_continuation_use`, `DA.map_flow_acc`):
after the body of a `Let_cont` Simplify reads the accumulator that the
body hands on, and `kept` says what the units between keep of it. The
premises are those of `simplify_apply_cont_down` and those on `kept`:
the meets with the subkinds are run at `good` as before, and the
valuation they give extends that of the start, so it keeps what each
outer place knew (the model's `within_all_extended`). It says more than
the landed theorem, which is not changed.

REACH OF `simplify_apply_cont_within`: SAYS NOTHING OF THE COMPILER
UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it
assumes `type_simple_in_term` of `simples` (coverage and conditions: the
simple that reads as the tagged 0 and the empty environment, with the
outer kind of a type preserved); `equation_terms` of `environments`
(coverage and conditions: the input environment, which fits, with its
one variable in its own cache, the name and the type of the equation,
and a faithful reading of the modes of the environment answered), which
fail separately or cannot hold together, as specified in their
respective entries (the section "Claims that do not hold of the
compiler"). A reading outside an entry's coverage and conditions is not
classified by that entry; another entry may still apply.

ON RUNS: reach not shown.

THE COUNT. This adds one theorem to what the target prints, about a
run of Simplify, with REACH "reach not shown". The target printed 517
before it and prints 518 with it.

## Apply_cont: arguments dropped and shortcuts

TWO THEOREMS about `rebuild_apply_cont` of Simplify, for the two cases
that the way up of the section before leaves out, and THREE about the
premises on `good` of its way down. They rest on the model's rules for
exits (`answers_dropping`, `apply_cont_dropping_rebuilt`,
`answers_forwarded`, `apply_cont_forwarded_rebuilt`).

ARGUMENTS DROPPED, `rebuild_apply_cont_dropping`
(`SimplifyApplyContDropSpec.v`). The continuation has a rewrite that
reads as a mask (`SimplifyExprRewriteReadingsSpec.v`, `rewrite_reads`:
no extra parameter, for every use no entry of extra arguments or the
empty list, each parameter kept or dropped), and stays or is
unreachable. Under the readings, the groups of contracts and ALL the
premises that the statement shows, an `after_rebuild` that gives `Q` on
return for every rebuilt term that is a rebuilding of the `Apply_cont`
under `answers_dropping k (Some mask) after`, where the accumulator
reads as `after` at the exits by `k` with the values kept
(`uacc_answers_dropping`), makes `rebuild_apply_cont` give `Q` on
return. Simplify rebuilds the application with the arguments kept.

A SHORTCUT FOLLOWED, `rebuild_apply_cont_forwarded`
(`SimplifyApplyContForwardSpec.v`). The upwards environment records
for the continuation a shortcut that reads as parameters `params` and
one application `target` (`shortcut_to`): a reading of the recorded
data, not a proof that the handler was rebuilt to `target`. Under the
readings, the groups of contracts and ALL the premises that the
statement shows (no trap action, no specialised use, no rewrite,
distinct parameters, the continuation of `target` stays:
`target_stays`), an `after_rebuild` that gives `Q` on return for every
rebuilt term that is a rebuilding of the `Apply_cont` under
`answers_forwarded k params target after`, for any `after`, makes
`rebuild_apply_cont` give `Q` on return. The answers send an exit by
`k` to the exit of `target` with the parameters bound to its values,
or to `Fails` where an argument of `target` has no value. The statement
does not say what the rebuilt term is: that it is the application of
`target` with the canonical arguments put for the parameters (the
model's `forwarded_keeping`) is what Simplify's text builds, not a
consequence of `rebuilt_under` alone.

WHERE THE SHORTCUT THEOREM APPLIES. Its premise "no rewrite" is not met
by the continuation of a non-recursive `Let_cont` whose handler reaches
rebuilding: there a rewrite is recorded for the continuation, also where
every parameter is used, before the shortcut
(`Simplify_let_cont_expr.v`, `rebuild_single_non_recursive_handler`,
lines 1045 to 1048 and 1104 to 1105), and in the text a shortcut is
recorded only there. So on that path the premises of
`rebuild_apply_cont_forwarded` are not met together; the witness of the
tests is on upwards environments that the test built. This is a reading
of the named functions, not a proof about every run of Simplify. The
case of a shortcut with a rewrite is not covered here.

`rebuilt_under` IS RELATIVE TO THE ANSWERS and to starts with `good`,
with closed static code and in range; it is not refinement by itself.
Where the continuation is unreachable, the branch of Simplify's text
builds `Invalid`, and the answers permit only `Fails`; that does not
prove that it is unreachable.

NOT COVERED: an `Apply_cont` with a trap action; a use specialised to
another continuation; a handler inlined in place; a rewrite that adds
parameters, uses one as an invariant or records for a use a non-empty or
invalid entry of extra arguments; a shortcut and a rewrite both; a
target whose continuation is inlined in place or unreachable.

NOT SAID: that `rebuild_apply_cont` returns, or that its callback is
called; anything of a run that fails or does not end.

THE PREMISES ON `good` of the way down are met by `with_tags` of a
valid static environment (`valid_with_tags_meet_valued`,
`valid_with_tags_kept_by_meets`); of `with_tags good_always` only the
second (`always_tags_kept_by_meets`). The facts are not shown to hold
jointly of one native instance: no instance of a whole run is given.

THE NEW GROUP OF CONTRACTS, each field ASSUMED, with its evidence:
`rewrites` (eleven fields) in `SimplifyExprRewriteContractsSpec.v`: the
declared `EB.rewrite_apply_cont` and `Apply_cont_rewrite.make_rewrite`
run as their Rocq texts; two of `find` in the map of extra arguments;
three functions of lists on empty lists; three functions of
`Flambda.Import.Apply_cont`; and what applying a shortcut answers
(`cs_apply`, false if the reading admits a simple with a coercion that
is not the identity: the intended reading refuses such a simple, an
arbitrary reading need not). TESTED: ten of the eleven fields were run
by a test outside this tree, on a 64-bit target, and none fails; each
field says what was run. The compiler's `EB.rewrite_apply_cont` and
`make_rewrite` agree with the OCaml extracted from their texts on 80640
and 1260 inputs (controls differ in 2752 of 4024 and 336 of 432);
`cs_apply` holds in 288 cases. `ac_import_args` was not run: it holds by
the reading that the test uses. The test did not use the model's reading
of a simple; the flow result in its upwards accumulators is a
placeholder, and it made 4 upwards environments only. Of `cs_apply` a
second test made a suite of 9 cases, eight with a coercion that is not
the identity and one control without: the compiler puts the argument
given with the target's coercion applied; the reading of the tests
refuses such a simple, so the field claims nothing in the 8 with a
coercion (the control holds); under a reading that read such a simple as
itself the conclusion would fail in 6 of the 9. The field is safe only
as long as the reading refuses such a simple. Under an arbitrary reading
nothing is shown, and every field stays assumed. New readings in
`SimplifyExprRewriteReadingsSpec.v`.

THE COUNT. This unit adds five theorems to what the target prints. The
target printed 219 before them and prints 224 with them.

## Apply_cont: a handler inlined at its one use

ONE THEOREM about `rebuild_apply_cont` of Simplify, for the case that
the units of the way up before leave out: the upwards environment holds
the continuation as `Linearly_used_and_inlinable` ("one use" is that
classification, stored by Simplify; no count of uses is proved), and
Simplify puts the rebuilt handler in the place of the application
(`inline_linearly_used_continuation`, with `EB.make_new_let_bindings`).
It rests on the model's rule `apply_cont_inlined_id_rebuilt` and the
answers `answers_through`.

THE HANDLER INLINED, `rebuild_apply_cont_inlined`
(`SimplifyApplyContInlineSpec.v`). The environment's entry reads as
parameters `params`, with the kinds of the metadata, a rebuilt handler
`handler'` and its free names (`SimplifyExprInlineReadingsSpec.v`,
`inlined_to`). Under the readings, the groups of contracts, the claim
`create_simple_is_simple` and ALL the premises that the statement
shows, among them that `handler'` is a rebuilding of the model's
handler from the start that the application gives
(`application_starts`, `answers_stable`), an `after_rebuild` that gives
`Q` on return for every rebuilt term that is a rebuilding of the
`Apply_cont` under `answers_through k params metadata handler after`
makes `rebuild_apply_cont` give `Q` on return. The term is stated: it
is `let_params` over the parameters that `own_mask` keeps, with their
arguments, around `handler'`; `own_mask` drops a parameter exactly
where its argument is the variable of that same parameter, as
Simplify's text does. The cold case is covered (`re_mark_as_cold`).

TWO PREMISES THAT SIMPLIFY'S TEXT DOES NOT CHECK are shown in the
statement: the parameters are distinct, and no parameter that has its
`Let` is free in an argument that has one. Both rest on the names of a
term being bound once, which nothing here proves.

TWO PLACES WHERE THE TEXT STOPS: parameters and arguments of two
lengths (a fatal error), which the theorem covers vacuously, as it says
nothing where the text does not return; and a trap action after the
clearing of a demoted one (an assertion), which cannot arise under the
statement, which asks no trap action.

`rebuilt_under` IS RELATIVE TO THE ANSWERS and to starts with `good`,
with closed static code and in range; it is not refinement by itself.
`answers_through` answers an exit by `k` as the handler leaves from it,
under two guards (the numbers of the handler in range, the static code
closed).

WHERE IT APPLIES. Its premise "no rewrite" is not met by the
continuation of a non-recursive `Let_cont` whose handler reaches
rebuilding: there a rewrite is recorded for the continuation, also where
every parameter is used, before the entry (`Simplify_let_cont_expr.v`,
`rebuild_single_non_recursive_handler`, lines 1045 to 1048, then 1065),
and in the text the entry `Linearly_used_and_inlinable` is recorded only
there. So on that path the premises of `rebuild_apply_cont_inlined` are
not met together: PATH LIMITATION: reaches no term that Simplify makes.
This is a reading of the named functions, not a proof about every run of
Simplify. The case of an inlinable handler with a rewrite is
`rebuild_ac_dropped_inlined`.

REACH OF `rebuild_apply_cont_inlined`: SAYS NOTHING OF THE COMPILER
UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it
assumes `simple_equal` of `inline_terms` for every pair of simples. At
64 bits, two poisons of kind Value made with different strings in one
ordinary returning public-call history have distinct identifiers. If the
fixed reading covers both at the comparison state as
`Const (Poison Value)`, the field fails. The history starts at a valid
initialized constant table with fewer than 2^30 entries (an empty table
suffices). A reading outside this coverage is not classified by this
entry. The conditional theorem remains proved; this is not a
demonstrated failing compilation. See the entry "THE EQUALITY OF SIMPLES
THAT READ AS POISON" (the section "Claims that do not hold of the
compiler").

COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim
that it assumes has a witness in which the compiler returns, at a store
that is well typed and whose table entry for a handle of an auxiliary
simple holds a bare constant. The fixed reading reads that handle as a
variable, and gives the readings of structure, of names and of
substitution that the witness needs. No history of the compiler's public
calls is shown to make that particular store; a reading that refuses
flagged simples excludes it. This does not say that no history of public
calls can give a witness against the claim. The formal statement has no
explicit guard requiring an admitted public-call history. This earlier
witness is not the one by which the statement is now counted.

NOT COVERED: a continuation with a rewrite (that of a `Let_cont` whose
handler is rebuilt: `rebuild_ac_dropped_inlined`); a use specialised to
another continuation; a shortcut or a rewrite of the arguments; an
accumulator that does not rebuild terms.

NOT SAID: that `rebuild_apply_cont` returns, or that its callback is
called; anything of a run that fails or does not end.

THE NEW GROUPS OF CONTRACTS, each field ASSUMED, with its evidence, in
`SimplifyExprInlineContractsSpec.v`: `inline_texts` (7 fields: the
declared `EB.make_new_let_bindings` and six functions of `UA` run as
their Rocq texts) and `inline_terms` (21 fields: the parameters and
bound variables, `Simple.var` and `Simple.equal`, `Bound_pattern`,
`Name_mode`, `Simplified_named`, `Name_occurrences.remove_var`, the
physical equality of name occurrences, the fold of the code of a simple,
`RE.create_let` and `RE.mark_as_cold`, and four functions of lists).
TESTED: 26 of the 28 fields were run by tests outside this tree and none
fails (`EB.make_new_let_bindings` agrees with its extracted text on 360
inputs, its control differs in 210 of 210; `RE.create_let` holds on
288); `bps_to_list` and `bound_var_var` are true by the reading of the
test. THREE THINGS FOUND, said at their fields: `RE.create_let` holds
where the reading takes the binder of a `Let` as stored, and is false of
a reading that opens it with a fresh name (288 of 288), so the reading
of a rebuilt `Let` must take the stored binder; `ListLabels.map2` is
said by what its answer is, and at two lengths it does not return (90 of
90); `RE.mark_as_cold` keeps the term (31), and a reading that read the
temperature would fail in 16. `Simple.equal` is false under a reading
that forgets a coercion (a control fails 4 of 196).
`text_ua_are_rebuilding_terms` is word for word the field of that name
of the group `switches_up`, stated again because that group's other
claims are not premises here. `Named.create_simple` is the claim
`create_simple_is_simple` taken by name. Under an arbitrary reading
nothing is shown, and every field stays assumed. New readings in
`SimplifyExprInlineReadingsSpec.v`.

A WITNESS that the premises said of the model can hold together:
`inline_instance` (`SimplifyApplyContInstancesSpec.v` and its Proofs
file), one parameter with a constant argument, which the mask keeps,
distinct, not free in the argument, with the start of the handler under
the empty typing environment, the answers `answers_same` and a handler
that is one application. For the premises said of the compiler's data no
closed instance is provided. Tests call the compiler's functions on
states that they build and decide sampled facts of them: that is neither
a run of Simplify on a term nor a discharge of the contracts or of the
premises together.

THE COUNT. This unit adds two theorems to what the target prints. The
target printed 351 before them and prints 353 with them.

## Apply_cont: a trap action

THE MODEL'S MACHINE DOES NOT EXECUTE TRAP ACTIONS AND HAS NO STACK OF
EXCEPTION HANDLERS, SO THE THEOREM OF THIS SECTION SHOWS NOTHING OF
WHETHER THE TRAP ACTION THAT SIMPLIFY KEEPS OR CLEARS IS THE RIGHT ONE
FOR THAT STACK. The unreachable branch reads an unreachable continuation
as the first unit of the way up does, and changes with it when the
model's reading changes.

ONE THEOREM about `rebuild_apply_cont` of Simplify, beside the first one
of the way up (`rebuild_apply_cont_up`), for an application that may
have a trap action. Simplify keeps it, or clears it where its handler is
not in the upwards environment or was demoted
(`clear_demoted_trap_action`). Under the readings, the groups of
contracts and ALL the premises that the statement shows (the application
is not a raise in the compiler's sense, `Apply_cont.is_raise`: a `Pop`
of the handler that it applies, with a raise kind or not; no specialised
use, no shortcut, no rewrite, no handler
inlined in place; the continuation stays or is unreachable), an
`after_rebuild` that gives `Q` on return for every rebuilt term that is
a rebuilding of the `Apply_cont` under `after` makes `rebuild_apply_cont`
give `Q` on return. It covers an application without a trap action too;
`rebuild_apply_cont_up` states that case with fewer contracts.

NOT COVERED: a raise in that sense (both the raise whose exception value
is used and the one whose value Simplify replaces by a constant,
`patch_unused_exn_bucket`); a use specialised to another continuation; a
shortcut, a rewrite, a handler inlined in place.

NOT SAID: that `rebuild_apply_cont` returns, or that its callback is
called; anything of a run that fails or does not end.

THE NEW GROUP OF CONTRACTS, each field ASSUMED, with its evidence:
`traps` (4 fields) in `SimplifyExprTrapContractsSpec.v`: the declared
`clear_demoted_trap_action_and_patch_unused_exn_bucket` runs as its Rocq
text; the getter of the trap action (word for word the field of that
name of the group `switches_up`, stated again because that group's other
claims are not premises here); `clear_trap_action`; `is_raise`. TESTED:
the 4 fields were run by a test outside this tree and none fails as
stated (the text of `clear_demoted_trap_action_and_patch_unused_exn_bucket`
agrees with the extracted text on 24048 inputs; the three others hold on
672). ONE THING FOUND: the first form of `ac_is_raise` (`true` only of a
`Pop` with a raise kind) was false in 28 of 672, as `is_raise` answers
`true` of a `Pop` of the handler applied without one; the field and the
premise of the theorem are stated in the compiler's sense.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 355 before it and prints 356 with it.

## Apply_cont: a rewrite, then a shortcut or an inlined handler

TWO THEOREMS about `rebuild_apply_cont` of Simplify for the continuation
of a non-recursive `Let_cont` whose handler reaches rebuilding. There a
rewrite is recorded for the continuation, also where every parameter is
used, and then the shortcut or the inlinable handler
(`Simplify_let_cont_expr.v`, `rebuild_single_non_recursive_handler`,
lines 1045 to 1048, then 1065 or 1105), with the parameters that the
rewrite keeps. Simplify keeps the arguments that the mask keeps
(`EB.rewrite_apply_cont`), then follows the shortcut
(`EB.apply_continuation_shortcuts`) or inlines the handler
(`inline_linearly_used_continuation`). The theorems
`rebuild_apply_cont_forwarded` and `rebuild_apply_cont_inlined` ask no
rewrite and do not reach these continuations;
`rebuild_apply_cont_dropping` asks a rewrite and no shortcut and no
inlinable handler. Each theorem here rests on two of the model's rules,
composed: `apply_cont_dropping_rebuilt` with
`apply_cont_forwarded_rebuilt`, and with
`apply_cont_inlined_id_rebuilt`.

A REWRITE, THEN A SHORTCUT, `rebuild_ac_dropped_forwarded`
(`SimplifyApplyContDropForwardSpec.v`): the premises of
`rebuild_apply_cont_dropping` and `rebuild_apply_cont_forwarded`
together, without "no shortcut" and "no rewrite"; the shortcut reads as
the kept parameters `params` and one application `target`. The answers
are `answers_dropping k (Some mask) (answers_forwarded k params target
after)`, for any `after`: an exit by `k` is answered, with the values
that the mask keeps, by the exit of `target` with the parameters bound
to them.

A REWRITE, THEN THE HANDLER INLINED, `rebuild_ac_dropped_inlined`
(`SimplifyApplyContDropInlineSpec.v`): the premises of
`rebuild_apply_cont_inlined` with "no rewrite" replaced by a rewrite
that reads as a mask, and the start of the handler, the premise of
capture and the term built said of the kept arguments. The answers are
`answers_dropping k (Some mask) (answers_through k params metadata
handler after)`. The two premises that Simplify's text does not check
(distinct parameters, no capture) are shown as there.

NOT COVERED, by both: a trap action; a use specialised to another
continuation; a rewrite that adds parameters or uses one as an
invariant, or records for a use a non-empty or invalid entry of extra
arguments. By the shortcut theorem: a target whose continuation is
inlined in place or unreachable (`target_stays` reads only the entry of
the target's continuation, and does not forbid a rewrite of it);
parameters that are not distinct. By the inlined-handler theorem: a
continuation with a shortcut; an accumulator that does not rebuild
terms; parameters that are not distinct or a capture, as in
`rebuild_apply_cont_inlined`.

NOT SAID: that `rebuild_apply_cont` returns, or that its callback is
called; anything of a run that fails or does not end.

ON RUNS: reach not shown, for both: no run of Simplify on a term in
which all the premises hold together is recorded.

OF `rebuild_ac_dropped_forwarded`: COUNTEREXAMPLE AT A STORE OR HISTORY
NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in
which the compiler returns, at a store that is well typed and whose
table entry for a handle of an auxiliary simple holds a bare constant.
The fixed reading reads that handle as a variable, and gives the
readings of structure, of names and of substitution that the witness
needs. No history of the compiler's public calls is shown to make that
particular store; a reading that refuses flagged simples excludes it.
This does not say that no history of public calls can give a witness
against the claim. The formal statement has no explicit guard requiring
an admitted public-call history.

REACH OF `rebuild_ac_dropped_inlined`: SAYS NOTHING OF THE COMPILER
UNDER ANY READING SATISFYING THE STATED COVERAGE AND CONDITIONS: it
assumes `simple_equal` of `inline_terms` for every pair of simples. At
64 bits, two poisons of kind Value made with different strings in one
ordinary returning public-call history have distinct identifiers. If the
fixed reading covers both at the comparison state as
`Const (Poison Value)`, the field fails. The history starts at a valid
initialized constant table with fewer than 2^30 entries (an empty table
suffices). A reading outside this coverage is not classified by this
entry. The conditional theorem remains proved; this is not a
demonstrated failing compilation. See the entry "THE EQUALITY OF SIMPLES
THAT READ AS POISON" (the section "Claims that do not hold of the
compiler").

OF `rebuild_ac_dropped_inlined`: COUNTEREXAMPLE AT A STORE OR HISTORY
NOT ADMITTED BY THIS COUNT: A claim that it assumes has a witness in
which the compiler returns, at a store that is well typed and whose
table entry for a handle of an auxiliary simple holds a bare constant.
The fixed reading reads that handle as a variable, and gives the
readings of structure, of names and of substitution that the witness
needs. No history of the compiler's public calls is shown to make that
particular store; a reading that refuses flagged simples excludes it.
This does not say that no history of public calls can give a witness
against the claim. The formal statement has no explicit guard requiring
an admitted public-call history. This earlier witness is not the one by
which the statement is now counted.

THE COUNT. This unit adds two theorems to what the target prints. The
target printed 353 before them and prints 355 with them.

## The relation of the way up

ONE RELATION, `uacc_relates` (`SimplifyExprUpRelationSpec.v`), between
an upwards accumulator and the answers `after` under which the way up of
a term is judged (`rebuilt_under`), for the form of the statements of
the functions on expressions: at every exit by a continuation it has a
case for each kind of entry of the upwards environment: it stays (where
the handler accepts the values of the exit, the model's `accepts`, the
rebuilt term leaves as the term does; where it does not, every ending:
the model's `answers_kept_at`); it is unreachable (every ending); its
rewrite reads as a mask, and it stays (where the handler accepts the
values, it leaves with the values kept; else every ending) or is
unreachable; a shortcut, with no rewrite or with a rewrite that reads as
a mask; a handler inlinable at its one use, with no rewrite or with such
a rewrite; anything else, nothing further is said of the answers. Where
the continuation has a rewrite that reads as a mask, two more clauses
READ FROM THE ACCUMULATOR that the parameters that the mask drops are
not free in the handler (`mask_fits`) and, where a shortcut is recorded,
not free in the arguments of its target. SIMPLIFY DROPS ONLY THE
PARAMETERS THAT ITS DATA FLOW FINDS UNUSED, AND NOTHING HERE PROVES IT:
those two clauses are what the statement of the top owes of the flow
analysis where the accumulator is made (`Flow.Analysis`, `UA.create`),
and what the unit of the `Let_cont` carries down to its body; they are
owed, not tested. The handler that the `Let_cont` around binds to the
continuation is an argument (`handler_of`); where no `Let_cont` binds it
(a return or exception continuation, the toplevel), the top chooses it,
and "accepts" tests the metadata that it chooses. Known gaps: a Switch
arm absorbed through a handler that is one application; a rewrite with
extra arguments.

THE BRIDGES, each proved: every theorem of the way up of an
`Apply_cont` concludes under its own answers, and each is carried to
`after` by the model's `rebuilt_answers_weaker`: `relates_answers`
(stays or unreachable, no rewrite), `relates_dropping`,
`relates_forwarded`, `relates_through`, and, in
`SimplifyExprUpRelationRwSpec.v`, `relates_dropped_forwarded` and
`relates_dropped_inlined`. The theorems of the way up are not stated
again: "only `Fails`" at an unreachable continuation, and "only as the
term does" at one that stays, are weaker than what the relation says.
`relates_answers` takes the landed laws of the maps of continuations
(`cmaps`: no two continuations read as one): where one that stays and
one unreachable read as one, no answers read as the landed
`uacc_answers` says. FOR THE UNIT OF THE `Let_cont`: `relates_kept_at`
and `relates_kept_at_dropping` give, where the continuation stays, that
`after` says at its exits what `answers_kept_at` says with no mask or
with the mask, the form under which the model's `let_cont_kept_rebuilt`
takes the body.

THREE NAMED PREMISES of the two bridges with a rewrite, each with what
it shuts out of a real `Let_cont`: the lengths match (no call of
`rebuild_apply_cont` that returns in these two cases, a rewrite and a
use that is not specialised: where they differ the text stops with a
fatal error, which is not returning; the premise is still stated, and
not proved); for the inlined handler, distinct parameters (a `Let_cont`
that binds one name twice) and `metadata_kept` (an entry recorded with
other kinds than the handler's kept ones).

WHAT THE RELATION DOES NOT GIVE, carried beside it by the form of the
way up: `answers_fail_any`, and `answers_avoid` and `answers_stable` of
the names not in scope. WHERE IT IS MADE: at the `Let_cont` around,
whose unit must give the relation for the body from the relation
around.

THE COUNT. This adds nine theorems to what the target prints, none
about a run of Simplify. The target printed 492 before them and prints
501 with them.

## The way down of a Switch

ONE THEOREM, `simplify_switch_down` (`SimplifySwitchSpec.v`), about
`simplify_switch` of Simplify, in the form of the way down of an
[Apply_cont]. UNDER ALL THE PREMISES: let the accumulator read as
`tenv`, the [Switch] as the model's `Switch s_m arms_m`, the uses as
`old` and the arity of each arm's continuation as its metadata, and let
the premises shown hold. Let `down_to_up` give Q on return for every
accumulator whose uses are the old ones and new ones that show the
exits of the [Switch] by each continuation, and for data that describe
the [Switch] under `tenv` (`switch_described`). Then `simplify_switch`
gives Q on return. It is not a theorem that `down_to_up` is called, how
often, or in which order. `exits_shown` is of the starts with `good`,
closed static code, in range, and values of the kinds and the subkinds
of the handler's parameters; a reader who goes on to the way up gets
`rebuilt_under` of such starts only. The data that describe the
[Switch]: either a [Switch] on the canonical element of `s_m` whose arms
are arms of the source, each with an environment that follows the
[Switch] into it (`arm_starts`), every arm left out not taken
(`arm_not_taken`), and AN ARM KEPT MAY STILL BE UNREACHABLE; or the
data of one arm's [Apply_cont] under such an environment, every other
arm not taken: at most one arm may be taken, and it is not said that
one is.

COVERED, UNDER ALL THE PREMISES: the premises allow a [Switch] on the
tag of a block that has no identity, after `let tag = Get_tag x`, which
is what a match becomes. No instance of a whole run of the compiler is
given.

NOT COVERED, each by a premise that the statement shows:
- a start in which a name under a `Get_tag` relation of the environment
  holds an immediate (`good_meet_valued`: the property of a start gives
  `tags_of_blocks`, as the model's `with_tags` does). The compiler's
  meet is known to lose a value there; the unboxing of a variant
  parameter makes such environments;
- a block that has an identity (a constructor with a mutable field, a
  unique block): the model's relation `Get_tag` holds of no location,
  so no start satisfies such an environment and nothing is said;
- an environment in which no meet may be made (`typing_env_fits`), or
  in which a type has an extension with an equation (`no_extensions`);
- a scrutinee that is not a naked immediate in the environment.
A PREMISE ABOUT THE RUN (`arms_run_ok`) asks of the environment that
the meet of each arm answers what the way down of an [Apply_cont] asks
of its accumulator: the 64-bit width, arguments of the kinds of the
parameters, and that each meet of the fold that records the use of the
arm keeps its environment, for every accumulator of a family
(`run_accumulator`: the given one with the arm's environment, any uses
of the same arities and any flow). The family holds the accumulators
that the run reaches and more; it is not shown that each is reached.
`arms_run_ok` asks its property of every one of them, wherever the
calls return, at every fuel and state: more than what one run shows.

NOT SAID: that `simplify_switch` returns; the way up.

WHAT IT RESTS ON. The readings of a [Switch]
(`SimplifySwitchReadingsSpec.v`: the record `switch_readings`, four
fields). The groups of the way down of an [Apply_cont] (`texts`,
`cmaps`, `apply_conts`, `simplified`, `library`, `accumulator`,
`simples`), the shared group `environments` of the typing environment,
and ONE NEW GROUP, `switches` (`SimplifySwitchContractsSpec.v`, 21
fields, each ASSUMED): the texts of `simplify_simple`, of
`simplify_apply_cont` and of four functions of the accumulator and the
environment, what `DA.decrease_continuation_lifting_budget` keeps of
the accumulator, the getters of a [Switch] and of an arm, the maps
from
numbers, two creators of simplified expressions and the type of one
naked immediate. A test outside this tree ran 18 of them (one as first
stated) (the three
getters are true by its reading) on its inputs and found none false; a
test is not a proof. Two lemmas of the model, proved
(`FlambdaModelSwitchArmSpec.v`): the two types of the meet of an arm
are inputs of a meet, and from a start where the scrutinee is `d` the
value `d` has both. WHAT THE TARGET PRINTS UNDER `Axioms:` for the
theorem: 227 names, each a name that Simplify's Rocq text declares and
does not define: 223 of `decl/`, two of the monad and two of the texts
(`float_0` of `Simplify_switch_expr.v`, `Simple_not_in_scope` of
`Simplify_simple.v`). No name of the model and no name of this folder
is in the list.

THE COUNT. This unit adds 3 theorems to what the target prints. The
target then prints 198 theorems.

THE STRONGER WAY DOWN, `simplify_switch_down_within`
(`SimplifySwitchWithinSpec.v`), leaves `simplify_switch_down` as it is
and tells `down_to_up` more: the exits of the [Switch] at
`within_all good outers` for every list of outer places that `tenv`
knows (`exits_shown_all` of the model), that the environment of each
new use keeps `tenv` (`uses_know` of `SimplifyExprFormsSpec.v`, used
by name), and `kept dacc dacc'` for any relation `kept` with the
premises above. After the body of a
[Let_cont], Simplify's text reads the accumulator that the body hands
on; `kept` says what a [Switch] keeps of it. The three calls of the
branch that specializes are asked of `kept` only where the text takes
that branch; the relation of the step of a [Let_cont] is not kept
there, so a unit that takes it carries, by cases, that the [Switch]
does not specialize. On the tester's runs (a count outside this tree:
the tester's table of reach, version 10, at the default flags), the
accumulator given to `simplify_switch` answers `Analyzing` on 253 of
the 1116 calls; on each of those 253 the tester ran the compiler's
`simplify_switch` again, in a forked process, on the same arguments
with a `down_to_up` of its own, and no such probe takes the branch that
specializes (none sees `Lifting_out_of`).
The other premises are those of `simplify_switch_down`, word for word.
Its proof is that of
`simplify_switch_down`, adapted (its lemmas copied and changed where
they carry the list and `kept`), with the meet of each arm and the
meets of the arm's use carrying the list (`within_all_extended` of the
model), the uses of the one arm left given by the stronger way down of
an [Apply_cont] (`simplify_apply_cont_within`), and `uses_know` from
`typing_env_kept` and the equalities of `mem_simple` that the meet of
each arm and the meets of each use give. WHAT THE TARGET
PRINTS UNDER `Axioms:` for the theorem: 227 names, each a name that
Simplify's Rocq text declares and does not define: 223 of `decl/`, two
of the monad and two of the texts (`float_0` of
`Simplify_switch_expr.v`, `Simple_not_in_scope` of
`Simplify_simple.v`). No name of the model and no name of this folder
is in the list.

THE COUNT. This unit adds 1 theorem to what the target prints. The
target printed 518 before it and prints 519 with it.

REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
STATED COVERAGE AND CONDITIONS: each of them assumes
`type_simple_in_term` of `simples` (coverage and conditions: the simple
that reads as the tagged 0 and the empty environment, with the outer
kind of a type preserved); `equation_terms` of `environments` (coverage
and conditions: the input environment, which fits, with its one variable
in its own cache, the name and the type of the equation, and a faithful
reading of the modes of the environment answered), which fail separately
or cannot hold together, as specified in their respective entries (the
section "Claims that do not hold of the compiler"). A reading outside an
entry's coverage and conditions is not classified by that entry; another
entry may still apply.

ON RUNS: reach not shown.

A FIELD MENDED. The field `text_da_decrease_continuation_lifting_budget`
of the group `switches` (`SimplifySwitchContractsSpec.v`), as it stood
from the commit "Flambda 2 Rocq: Simplify: the way down of a Switch:
one theorem", was FALSE of the compiler. It said that
`DA.decrease_continuation_lifting_budget` runs as its Rocq text, which
sets the budget to `max 0 (budget - cost)` with the subtraction of Z.
The compiler's subtraction wraps at 63 bits: at a budget of 0 and the
cost `min_int` the compiler answers the budget 0, the text 2^62. Every
statement that takes the group stood under the false claim:
`simplify_switch_down`, `simplify_switch_down_within`,
`rebuild_switch_up`, `distinct_vars_merge_fails`,
`rebuild_switch_merged`, `rebuild_switch_stay` and
`rebuild_switch_kept`. The field is now
`da_decrease_lifting_budget_uses`: the answer has the uses of the
accumulator given, at every cost, which is all that the proofs took of
it (the lemma `da_decrease_cue`); nothing is claimed of the budget's
number, as the compiler's subtraction wraps and the text's does not.
The group assumes less; the seven statements print as before. Its
line of evidence: read,
`simplify/env/downwards_acc.ml` 303 to 304 and 310 to 315 (the answer is
the accumulator given or a copy of it with another budget); MAY FAIL IF
the reading of an accumulator reads the uses of the copy otherwise.
TESTED, by a test outside this tree (test 94): 693 inputs (eleven
accumulators, budgets from `min_int` to `max_int`, nine costs among
them `min_int` and `max_int`): the uses answered are physically those
given on all; and the field as first stated fails on 99 of them, where
the compiler's budget is not the text's in exact integers.

THE COUNT. This unit adds 0 theorems to what the target prints. The
target prints 559, as before.

## The way up of a Switch

ONE THEOREM, `rebuild_switch_up` (`SimplifySwitchUpSpec.v`), about
`rebuild_switch` of Simplify, in the form of the way up of an
[Apply_cont]. THE STATEMENT IS STATED AGAIN (it was first committed with
the premise `arms_not_merged`): `arms_not_merged` goes, and two premises
come, `arms_not_single` (no arm stays, or two that stay have two
[Apply_cont]s) and `merge_fails` (where the arms that stay all go to one
continuation, the merge of their arguments fails). The theorem
`arms_not_merged_covered` shows that `arms_not_merged` gives both; so
EVERY RUN THAT THE FIRST STATEMENT COVERED, THE SECOND COVERS, UNDER THE
WIDER CONTRACTS: the second also takes the group `lists` and five more
fields of `switches_up`. IT IS NOT A THEOREM THAT `after_rebuild` IS CALLED. UNDER
ALL THE PREMISES: let Simplify's data of a [Switch]
describe the model's `Switch s_m arms_m` under `tenv` as the way down
gives them (`switch_data_described`: a [Switch] on the canonical
element of `s_m`, each arm kept an arm of the source with an
environment that follows the [Switch] into it, every arm left out not
taken; an arm kept may still be unreachable), and let the accumulator
read as `after` and its free names as `names`. Let `after_rebuild` give
Q on return for every rebuilt term that reads as a term `e'` with
`rebuilt_under good tenv after (Switch s_m arms_m) e'` (of the starts
with `good`, closed static code and in range) and for every accumulator
whose upwards environment and creation accumulator are those of the one
given and whose free names are `names` and those of `e'`. Then
`rebuild_switch` gives Q on return.

NOT COVERED, each by a premise that the statement shows:
- AN ARM WHOSE CONTINUATION HAS A REWRITE IS LEFT OUT, AND SIMPLIFY
  RECORDS A REWRITE FOR EVERY CONTINUATION WHOSE [Let_cont] HANDLER IT
  REBUILDS (the compiler's simplify/simplify_let_cont_expr.ml 709 to
  712 for a non-recursive handler, 376 for a recursive one): an arm can
  be covered only where it goes to the return or exception continuation
  of a function or of the unit (simplify/simplify_expr.ml 127 and 136,
  which record no rewrite), and then subject to all the other premises.
  An account of the compiler's paths, not a theorem; how often it holds
  was not measured;
- an arm with a trap action;
- an arm whose use the specialisation map sends to another
  continuation, or whose continuation has a shortcut, a rewrite of its
  arguments, or a handler to inline in place: each continuation of an
  arm stays or is unreachable;
- a goto to a continuation whose handler is one [Apply_cont];
- a merge that succeeds: where every arm that stays goes to one
  continuation, Simplify tries to merge their arguments (an argument
  the same in every arm, an affine function of the scrutinee, or a
  lookup table); `merge_fails` asks that the merge fails. It is a
  premise about the data of this run, in the nested form of what the
  calls return; its answers are those of any run (`answer_of`: some fuel
  and some state), not only of the run of `rebuild_switch`, so it asks
  more than this run's calls give. No contract gives it, as whether an
  argument is recognised depends on the alias sets of the arms'
  environments and on the names required, which no field reads.
  The tested calls show the two ways the merge fails: on the runs W1
  (two distinct variables) and W2 (the constants 5 and 9, two arms) of
  a test outside this tree (t46_merge_fails, of the compiler's text of
  the calls, copied into the test); on the controls where the merge
  succeeds the premise is false. This shows the patterns; it does not
  show that the premise, which is over all answers, holds;
- arms rebuilt to one [Apply_cont] (`arms_not_single`): an arm kept
  whose continuation is unreachable may still be taken, `after` permits
  only `Fails` there, and the model's rules give no rebuilding of the
  [Switch] to one [Apply_cont]; a question for the model's reading of an
  unreachable continuation. Its witness is immediate: two arms that stay
  with two [Apply_cont]s;
- an accumulator that does not rebuild terms (`rebuilds_terms`). It is
  a premise about this run's accumulator, read through the TEXT of
  `UA.are_rebuilding_terms`: the run asks it of a later accumulator, and
  a premise on the declared function for the accumulator given says
  nothing of that one, as the declared function is not known to answer
  the same for both; the text reads only the creation accumulator,
  which the steps between keep.
`rebuilds_terms`, `merge_fails` and the clause of `arm_up_ok` on a goto
are obligations on what each call returns, wherever it returns (nested,
for `rebuilds_terms` and `merge_fails`): not answers observed (`true`, `None`), and not that
the calls return. In `switch_data_described`, `arm_starts` is a
conditional: it does not say that a run of an arm kept exists.

NOT SAID: that `rebuild_switch` returns.

WHAT IT RESTS ON. The readings of the way down of a [Switch] and of the
way up of an [Apply_cont], and ONE READING more, of a set of
[Apply_cont]s (`SimplifySwitchUpContractsSpec.v`, the record
`switch_up_readings`, one field). The groups of the way up of an
[Apply_cont] (`cmaps`, `apply_conts`, `up_texts`, `up_terms`), the
group `switches` of the way down of a [Switch], and ONE NEW GROUP,
`switches_up` (`SimplifySwitchUpContractsSpec.v`, 23 fields, each
ASSUMED; a test outside this tree ran 22 of them, the other true by its
reading, on its inputs, and found none false; a test is not a proof; the
fields of `List` say nothing of the order of the calls, and the proof
does not need it):
the texts of `EB.rewrite_switch_arm` and `EB.create_switch`
and of three functions of the accumulator, `EB.bind_let_conts` with no
new continuation, the getters and makers of an [Apply_cont], of an arm
and of a [Switch], `Option.is_some`, `Continuation.equal`, the sets of
[Apply_cont]s (where `get_singleton` answers `Some a`, every member that
the set is read to hold is `a`), the free names of a [Switch] and
`RE.create_switch`, and five new ones of `List.map`, `List.map2`,
`List.compare_length_with`, `List.for_all` and the singleton of a map
from numbers; and the group `lists` of `List.length` and
`List.filter_map`. The field of the text of `EB.rewrite_switch_arm`
(`runs_related`) is one way: where the declared function returns, the
text returns with the same fuel and state; it is not an equivalence of
all outcomes. The rules of the model's way up of a [Switch]
(`switch_rebuilt`, `switch_rebuilt_one`, `simple_as_canonical`) and the
two lemmas of the way up of an [Apply_cont] (`rebuilt_stays`,
`rebuilt_unreachable`) are used by name. WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem:
388 names, each a name that Simplify's Rocq text declares and does not
define: 384 of `decl/`, two of the monad and two of the texts
(`Simple_not_in_scope` of `Simplify_simple.v`,
`Argument_cannot_be_used_in_lookup_table` of `Simplify_switch_expr.v`).
For `arms_not_merged_covered`: 159 names of the same kinds (156 of
`decl/`, two of the monad, `Argument_cannot_be_used_in_lookup_table`).
No name of the model and no name of this folder is in either list.

THE COUNT. This unit adds 1 theorem to what the target prints (the
second statement replaces the first, and `arms_not_merged_covered` is
new). The target printed 349 before it and prints 350 with it.

A FIELD MENDED. The field `ac_set_add` of the group `switches_up`
(`SimplifySwitchUpContractsSpec.v`), as it stood from the commit
"Flambda 2 Rocq: Simplify: the way up of a Switch: one theorem", was
FALSE of the compiler. It said that the set that
`Apply_cont_expr.Set.add` answers holds the one added. Where the set
holds a member that compares equal to it and differs from it only in
`dinfo_scopes` or `dinfo_function_symbol` of its debugging information,
which `Apply_cont_expr.compare` ignores, the standard library's
`Set.add` keeps the member held, and the one added is not in the set.
The field now says three things of the set answered: it keeps every
member, adds none but the one given, and holds one with the
continuation, the arguments and the trap action of the one given. Its
line of evidence now cites the set's lines (`container_types.ml` 268 to
313, `stdlib/set.ml` 136 to 146), not those of the maps.
`rebuild_switch_up` stood under the false claim; `rebuild_switch_stay`
and `rebuild_switch_kept` too (and under the group `merges_up`, mended
in the same unit: the section "The merge of the arms of a Switch").
`switches_up` is now the same group with this field mended; its other
fields remain assumed. `rebuild_switch_up` prints as before; the proofs
read the [Apply_cont]s of the arms by those parts.
TESTED, by a test outside this tree on the compiler: 48 adds of an
[Apply_cont] to a set that holds one that compares equal to it and
differs only in one of the two fields (24 each), and the 65 inputs of
the earlier test; the mended field holds on all 113, and the field as
first stated fails on the 48.

## The merge of the arms of a Switch

Where the arms of a [Switch] that stay all go to one continuation,
`rebuild_switch` tries to merge their arguments: an argument the same
in every arm (an invariant argument), an affine function of the
scrutinee, the tagged scrutinee or its boolean not, or a lookup table.
`rebuild_switch_up` has the premise `merge_fails`. This unit adds:

- `distinct_vars_merge_fails`, a proved sufficient condition for
  `merge_fails`: two arms that stay with two distinct variables at one
  place. The alias set of a variable is that variable alone, so the
  intersection holds nothing and the argument is not invariant; and a
  lookup table needs a constant or a symbol in each arm, so the fold
  over the arms never returns once it reaches a variable, and the
  handler answers `None`;
- `rebuild_switch_merged`, the merge where every argument is invariant:
  the proof rebuilds the [Switch] to one [Apply_cont], each kept arm of
  the model being rebuilt to it and each arm left out proved not taken
  (`switch_rebuilt_one` of the model's rules), as each invariant simple
  has the value of the arm's argument. Its
  premise `merge_invariant` is in the nested form: its answers are those
  of any run, so it asks more than this run's calls give. No proved
  sufficient condition for it yet;
- `rebuild_switch_stay`, every arm staying while the merge fails: the
  proof rebuilds [Invalid] where the data has no arm, a [Switch] as in
  `rebuild_switch_up`, or the collapse of `EB.create_switch` to one
  [Apply_cont] (one arm, or [Apply_cont]s that compare equal in all
  the arms); the statement says only that `rebuild_switch` gives Q on
  return. So `arms_not_single` is needed only where some arm kept is
  unreachable.

NEW CONTRACTS. The group `merges` reads an alias set as the simples it
holds (`alias_elems`: its constant, and each name with its coercion) and
says that `Simple.pattern_match'` of a simple that reads as a variable
calls the function for a variable, and that `singleton`, `inter`,
`filter` and `find_best` of `Alias_set` hold or answer only what they
should. The group `merges_up` says that `Apply_cont.create` makes the
[Apply_cont] of its parts, that `List.compare_length_with` answers 0 at
the length and `List.for_all` answers `false` only where the function
does on some element, that `List.rev` reverses, and that the free names
of an [Apply_cont] by `Flambda.Import` are those of `ac_free_names`.
TESTED OUTSIDE THIS TREE, on the compiler and on inputs built by hand: 9
of the 10 fields, none against them; `ac_import_free_names` was not run.


AN ARM WHOSE CONTINUATION HAS A REWRITE IS LEFT OUT (by `arm_up_ok`),
AND SIMPLIFY RECORDS A REWRITE FOR EVERY CONTINUATION WHOSE [Let_cont]
HANDLER IT REBUILDS (the compiler's simplify/simplify_let_cont_expr.ml
709 to 712 for a non-recursive handler, 376 for a recursive one): an
arm can be covered only where it goes to the return or exception
continuation of a function or of the unit (simplify/simplify_expr.ml
127 and 136, which record no rewrite), and then subject to all the
other premises. An account of the compiler's paths, not a theorem; how
often it holds was not measured.

THE COUNT. This unit adds 3 theorems to what the target prints. The
target printed 501 before them and prints 504 with them.

REACH: reach not shown, for each of the three.

OF `rebuild_switch_merged`: COUNTEREXAMPLE AT A STORE OR HISTORY NOT
ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which
the compiler returns, at a store that is well typed and whose table
entry for a handle of an auxiliary simple holds a bare constant. The
fixed reading reads that handle as a variable, and gives the readings of
structure, of names and of substitution that the witness needs. No
history of the compiler's public calls is shown to make that particular
store; a reading that refuses flagged simples excludes it. This does not
say that no history of public calls can give a witness against the
claim. The formal statement has no explicit guard requiring an admitted
public-call history.

OF `rebuild_switch_stay`: COUNTEREXAMPLE AT A STORE OR HISTORY NOT
ADMITTED BY THIS COUNT: A claim that it assumes has a witness in which
the compiler returns, at a store that is well typed and whose table
entry for a handle of an auxiliary simple holds a bare constant. The
fixed reading reads that handle as a variable, and gives the readings of
structure, of names and of substitution that the witness needs. No
history of the compiler's public calls is shown to make that particular
store; a reading that refuses flagged simples excludes it. This does not
say that no history of public calls can give a witness against the
claim. The formal statement has no explicit guard requiring an admitted
public-call history.

NOT COVERED by the three: a merge with an affine argument, a lookup
table (it binds a static constant, which the model's rules do not
have), the tagged scrutinee or its not; an argument that is poison in
some arm; a kept arm that is unreachable while the arms collapse to one
[Apply_cont] (`rebuild_switch_kept` covers it, reading the accumulator
through `uacc_relates`); arms whose continuation has a rewrite,
a shortcut, or a handler that is one [Apply_cont] (`arm_up_ok`).

THE WITNESSES, on states built by hand by a test outside this tree:
the run W1 of the test t46 (two arms whose arguments read as two
distinct variables) has the data premise `distinct_variables` of
`distinct_vars_merge_fails`; the test prints the answer `None` of
`recognize_mergeable_argument` from its copy of the compiler's text
(the extracted text is run only through `rebuild_switch`). Its control
C (one variable in both arms, all names required) is answered
`Invariant_argument` by that copy, and the compiler's and the extracted
`rebuild_switch` both rebuild one [Apply_cont]: the case of
`rebuild_switch_merged`. The term alone shows no merge: with no name
required the copy answers `None`, and both still rebuild one
[Apply_cont], by the collapse of `EB.create_switch`. C is one observed
answer and its outcome, not `merge_invariant`, which is over all
answers. The test prints these outcomes; its count of failures does
not check them. A run is a witness, not a proof: one state, those
inputs, neither the effects nor the whole state, nor all the premises
together. REACH: reach not shown.

A GROUP MENDED. The group `merges_up`
(`SimplifySwitchMergeContractsSpec.v`), as it stood from the commit
"Flambda 2 Rocq: Simplify: the merge of the arms of a Switch", took
the readings `R` and `U` INSIDE its field `ac_import_free_names`: it
asked that the free names of an [Apply_cont] read, by EVERY reading of
names, as the model's. That holds of no compiler (where the model's
free variables are none, a reading that names one variable fails it).
So `rebuild_switch_merged` (from that commit), and
`rebuild_switch_stay` and `rebuild_switch_kept` (from that commit and
from "Flambda 2 Rocq: Simplify: the way up of a Switch with a mask
rewrite"), were true for want of an instance and said nothing. The
group now takes `R`, `X` and `U`, its field is of those readings, and
the three statements take `merges_up R X U` in the place of
`merges_up X`: their printed premise changes, and they assume less.
The group's other fields are as before, and remain assumed.
`distinct_vars_merge_fails` does not take the group and prints as
before. TESTED, by a test outside this tree, as mended, at the readings
of the other tests: 168 [Apply_cont]s built by hand (with and without
arguments, variables, symbols and constants among them, and none, a
push or a pop as trap action), against the model's
`free_variables_of_apply_cont` as Rocq extracted it: the field holds
on all, and with one variable more in the model's list it fails on
all. The test numbers the continuations itself (the converter has no
reading of a continuation; the model's function reads none). Not
tried: an argument with a coercion, an [Apply_cont] made by Simplify
on a term.

THE COUNT. This unit adds 0 theorems to what the target prints. The
target prints 559, as before.

TWO FIELDS MENDED. The fields `alias_set_singleton` and
`alias_set_find_best` of the group `merges`
(`SimplifySwitchMergeContractsSpec.v`), as they stood from the commit
"Flambda 2 Rocq: Simplify: the merge of the arms of a Switch", said
what `Alias_set.singleton` of every simple and `Alias_set.find_best`
of every set answer, at every state. On a simple with a coercion that
is not the identity the compiler reads the table of simples
(`singleton`, through `Simple.pattern_match`) or makes a simple in it
(`find_best`, through `Simple.with_coercion`), and what it answers then
hangs on what the table of the state holds, which a reading of
identifiers alone does not follow. They are now of a simple that the
reading reads as a variable of the model, and of a set each of whose
simples it so reads. The guard is of the reading, not a law that the
simple has no coercion. That no table is read holds for the reading
intended: it reads as a variable no simple with a coercion other than
the identity, and it reads the simples of a set faithfully and
completely; there the flag bits of the identifier decide
(`identifiers/int_ids.ml` 745 to 752 and 814 to 816). That is all
that `distinct_vars_merge_fails` takes of them, and no other theorem
takes the group. The group assumes less; the theorem prints as
before.
`simple_pattern_match'_var` keeps its statement; its line of evidence
now says that it MAY FAIL IF the reading reads as a variable a simple
with a coercion (the converter reads none).

THE COUNT. This unit adds 0 theorems to what the target prints. The
target prints 559, as before.

## The way up of a Switch with a mask rewrite

Simplify records a rewrite for every continuation whose [Let_cont]
handler it rebuilds (the compiler's simplify/simplify_let_cont_expr.ml
709 to 712 for a non-recursive handler, 376 for a recursive one), so
`rebuild_switch_up`, which asks for no rewrite, covers an arm only
where it goes to the return or exception continuation of a function or
of the unit. ONE THEOREM, `rebuild_switch_kept`
(`SimplifySwitchKeptSpec.v`), covers the arms whose continuation has a
rewrite that READS AS A MASK (`rewrite_mask` of
`SimplifyExprRewriteReadingsSpec.v`: no extra parameter, no extra
argument, each original parameter used or unused; the mask of all
`true` drops nothing). `EB.rewrite_switch_arm` then gives the arm's
[Apply_cont] with the arguments that the mask keeps, and the theorem
reads the accumulator through the relation `uacc_relates`
(`SimplifyExprUpRelationSpec.v`), of which the proof uses only two
things: at an exit by a continuation that stays it permits that the
rebuilt term leaves with the values kept (all of them, or those that
the mask keeps), and at one by an unreachable continuation it permits
every ending. So an arm whose continuation is unreachable may be
rebuilt to any term (`apply_cont_any_rebuilt` of the model): there is
no premise `arms_not_single` or `all_stay`, and the arms may collapse
to one [Apply_cont] with an unreachable arm kept. `merge_fails_kept`
is still a premise on the arms together.

THE PREMISES of the arms: `arm_up_kept_ok` (no use specialised; the
continuation stays or is unreachable, with no rewrite or a mask of the
length of the arm's arguments; and where its handler is known and of
no parameter, `RE.to_apply_cont` of it answers `None` wherever it
returns, whatever the arm's arguments, as the mask may drop them all);
and `merge_fails_kept`, `merge_fails` of the arms that stay with or
without a mask and of the arguments that their rewrites keep, in the
same nested form: its answers are those of any run, so it asks more
than this run's calls give. `rebuilds_terms` is as for
`rebuild_switch_up`.

NOT COVERED: an arm whose use is specialised; a continuation with a
shortcut, a rewrite that does not read as a mask (one with extra
parameters or extra arguments, for which `EB.rewrite_switch_arm` makes a
wrapper), or a handler to inline in place; a goto to a continuation
whose handler is one [Apply_cont]; an arm with a trap action; a merge
that succeeds; an accumulator that does not rebuild terms. NOT SAID:
that `rebuild_switch` returns. HOW MUCH IS LEFT OUT, on the same runs
(the tester's table of reach, version 10, a count outside this tree):
of the 1926 arms that `rebuild_arm` meets, 589 have a rewrite that does
not read as a mask and 382 a shortcut (359 have no rewrite, 978 a mask,
of which 15 drop an argument); of the 925 calls of `rebuild_switch`,
the compiler merges the arms in 47.

WHAT IT RESTS ON. The groups of `rebuild_switch_up` and `merges_up`,
the group `rewrites` of the rewrites of an [Apply_cont], and ONE NEW
GROUP, `kepts` (`SimplifySwitchKeptContractsSpec.v`, one field,
ASSUMED): `Apply_cont_rewrite.does_nothing` runs as its Rocq text. A
test outside this tree (test 62) ran it on 520 rewrites built by hand
with the compiler's `Apply_cont_rewrite.create`, with both answers, and
found none against it; it compares the booleans returned only, not the
fuel, the state after or the effects, and it was not run on rewrites of
real terms. The
model's rules `switch_rebuilt`, `switch_rebuilt_one`,
`simple_as_canonical`, `apply_cont_rebuilt`,
`apply_cont_dropping_rebuilt` and `apply_cont_any_rebuilt`, the lemma
`rebuilt_stays` of the way up of an [Apply_cont] and `rebuilt_weaker`
of the relation are used by name. WHAT THE TARGET PRINTS UNDER
`Axioms:` for the theorem: 397 names, each a name that Simplify's Rocq
text declares and does not define: 393 of `decl/`, two of the monad
and two of the texts (`Simple_not_in_scope` of `Simplify_simple.v`,
`Argument_cannot_be_used_in_lookup_table` of `Simplify_switch_expr.v`).
No name of the model and no name of this folder is in the list.

THE COUNT. This unit adds 1 theorem to what the target prints. The
target printed 504 before it and prints 505 with it.

REACH: reach not shown. On runs of Simplify on the tree's test units (a
count outside this tree: the tester's table of reach, version 10, row
rebuild_switch_kept, at the default flags, 975 units simplified), the
premises that a run decides hold together on 324 of the 925 calls of
`rebuild_switch` (5 of them with a mask that drops an argument);
`uacc_relates` and the model's premises in `switch_data_described`
(`arm_starts`, `arm_not_taken`) are decided by no run there, and
`merge_fails_kept`, the readings of the environments of all but three
arms and `uacc_names` only in part. (The count reads the extra
arguments of a rewrite at every use that the rewrite records, as
`rewrite_mask` asks.)

COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY THIS COUNT: A claim
that it assumes has a witness in which the compiler returns, at a store
that is well typed and whose table entry for a handle of an auxiliary
simple holds a bare constant. The fixed reading reads that handle as a
variable, and gives the readings of structure, of names and of
substitution that the witness needs. No history of the compiler's public
calls is shown to make that particular store; a reading that refuses
flagged simples excludes it. This does not say that no history of public
calls can give a witness against the claim. The formal statement has no
explicit guard requiring an admitted public-call history.

## The way down of a `Let`

TWO THEOREMS (`SimplifyLetDownSpec.v`), about `simplify_expr` of
Simplify at a term that is a `Let`, in the form that the statements of
the functions on expressions share (`down_step`,
`SimplifyExprFormsSpec.v`): `let_down_step`, of every defining
expression, and `let_binary_down_step`, of a binary primitive, which
follows from the first. Each is the step of a `Let` in the induction on
the fuel that gives the way down of every term.

WHAT IT SAYS. If `simplify_expr` at every fuel below `f` goes down
rightly at the terms that are covered, then at `f` it goes down rightly
at the covered terms that are a `Let`. TO GO DOWN RIGHTLY IS A
CONDITIONAL (`down`, `SimplifyExprFormsSpec.v`): whatever holds of what
the `down_to_up` given returns, on EVERY accumulator and simplified
expression of which the three things below hold FOR SOME VARIANT of the
term, holds of what `simplify_expr` returns. (The variant is the form's
`alpha_equivalent`: here, the `Let` with the variable that the opening
shows, and a variant of its body.) IT IS NOT SAID THAT `simplify_expr`
RETURNS, NOR THAT THE `down_to_up` IS CALLED.
- The new uses of each continuation show the exits of the variant WITH
  EVERY LIST OF OUTER PLACES KEPT (`exits_shown_all`,
  `FlambdaModelExitsSpec.v`). HERE AND BELOW, A LIST OF OUTER PLACES IS
  A LIST THAT THE ENVIRONMENT GIVEN KNOWS (`outers_known`, that file:
  each environment of the list is well formed, and the environment given
  knows its variables), NOT AN ARBITRARY LIST. And the environment of
  each keeps the environment given (`uses_know`: the model's
  `typing_env_kept`, and what may occur in terms under the environment
  given may occur in terms under it).
- THE ACCUMULATOR KEEPS THE ONE GIVEN, under the relation `kept` that
  the form is given. The statement is of EVERY relation that is
  reflexive and transitive and that the calls of a `Let` on the
  accumulator keep (`kept_by_let_calls`, the section 6).
- The simplified expression has the data of the variant
  (`let_described`, below).
THE STATEMENT IS OF EVERY DEFINING EXPRESSION: what `simplify_named`
gives at the defining expression is a premise, in two parts.
- OF WHAT IS KEPT (`named_binds_as rd`, `SimplifyNamedBindsAsSpec.v`):
  of an Invalid answer, the defining expression has, from no start under
  the environment given, a value of the kind on a run in range
  (`named_no_value`: nothing is said of a run out of range); of a
  result, the term kept does as the defining expression does from a
  start (`named_as`). These are the two weaker forms that the model's
  rules for a `Let` take.
- OF THE ACCUMULATOR OF A RESULT (`after_named`, the section 6): it
  keeps the uses of the one given, and keeps it under `kept`; and the
  accumulator that goes to the body reads as ONE environment that keeps
  the environment given (`typing_env_kept`), under which what may occur
  in terms under the environment given may occur in terms
  (`terms_kept`), and that follows the `Let` with every list of outer
  places kept.
A THEOREM THAT CONCLUDES `named_binds_fully`
(`SimplifyBindsFullySpec.v`) GIVES THE TWO PARTS, except the uses and
what the body asks: the second statement is proved so.

THE `Let` OF A BINARY PRIMITIVE (`let_binary_down_step_statement`, the
section 8). The same conclusion, at the `Let`s of a binary primitive of
the model on two simples, at the kind of its results (`is_let_binary`),
with the reading of the kept term of `SimplifyResultBindsSpec.v`. THE
PREMISE ON WHAT `simplify_named` RETURNS IS GONE, IN ITS TWO PARTS: the
declared `simplify_named` runs as its text (one more claim, the group
`named_text`), and the theorem of `SimplifyNamedBinaryBindsFullySpec.v`
says what the text returns: what is kept, and that the accumulator of a
result keeps the one given and reads as one environment that keeps the
environment given, with what may occur in terms, and follows the `Let`.
IN ITS PLACE ARE THE PREMISES OF THAT THEOREM.
- On what `Let.defining_expr` returns (`binary_named_asks`): it is a
  primitive that reads, on two simples that read and that the
  environment knows at the normal mode; the types of the environment are
  well formed; `pattern_binds`; and the two nests `primitive_premises`,
  of the accumulator that goes to `simplify_named`. THAT THE VARIABLE
  SHOWN IS FRESH IS INSIDE THEM: the model's side of the premises of the
  binding asks that the environment has not the variable.
- On `kept`, three things more: `DA.add_variable`, `DA.map_denv` with
  every function that keeps the typing environment, and
  `DA.merge_debuginfo_rewrite` keep it (`kept_by_add_variable`,
  `kept_by_map_denv`, `kept_by_merge_debuginfo`,
  `SimplifyBindsFullySpec.v`).
- THE GROUP `result_names` (`SimplifyBindsFullySpec.v`, one claim on the
  free names of the term that a result keeps), at a reading `U` of the
  sets of names. IT IS A PREMISE BECAUSE THAT THEOREM TAKES IT. What the
  theorem says with it, of the free names of the binding, is not in the
  conclusion of the way down: the data of a `Let` (`let_described`) do
  not carry the free names.
THAT `simplify_named` KEEPS THE USES IS NOT ASKED: the theorem is taken
at the relation that says `kept` and that the record of the uses is the
same, which the three calls keep by their texts (claims of the groups of
that theorem). WHAT IS STILL ASKED AFTER A RESULT (`body_asks_after`):
what the body asks of its own run, under EVERY environment that the
accumulator that goes to it reads as, that keeps the environment given,
with what may occur in terms, and that follows the `Let` with every list
of outer places kept. The other groups of claims are those of that
theorem, with the three of this section.

WHAT THE TEXT DOES at a `Let` (`Simplify_expr.v`, `simplify_expr` and
`simplify_let`; `Simplify_let_expr.v`, the lines 455 to 461 and 377 to
453 of the original), and what the proof is to have of each step.
1. `Expr.descr` answers a `Let` (a premise of the reading).
2. The declared `Simplify_let_expr.simplify_let` is called with
   `simplify_expr` at a fuel that is below (a claim of text).
3. `Let.pattern_match` OPENS THE `Let`. IT SHOWS A FRESH VARIABLE AND
   NOT THE ONE THAT THE TERM STORES, and the body with that variable. So
   the run is of a variant of the term. What an opening shows is the
   argument `shown`; the premises of the reading say what it reads as.
4. The lifted constants of the accumulator are set aside
   (`DA.get_and_clear_lifted_constants`: a claim of text; the typing
   environment and the uses are kept).
5. The declared `simplify_named` is called on the pattern and the
   defining expression: THE PREMISE.
6. An answer that is Invalid: the simplified expression is the
   terminator Invalid, and the `down_to_up` given is called on THE
   ACCUMULATOR GIVEN (`kept` is reflexive). No use is new; the model's
   `let_wrong`, whose premise `named_no_value` is, and
   `wrong_exits_shown` give the exits.
7. An answer with a result: the lifted constants are put back and the
   binding is recorded for the data flow
   (`DA.add_to_lifted_constant_accumulator`: a claim of text here;
   `DA.map_flow_acc`: a claim of text of the group `texts`,
   `SimplifyExprContractsSpec.v`; the typing environment and the uses
   are kept). Then `simplify_expr` goes down the body, at a fuel below,
   under the environment that follows the `Let`; its `down_to_up` makes
   the simplified `Let` (`SE.simplified_let`) and calls the one given,
   on an accumulator that keeps the one that went to the body (`kept` is
   transitive). The model's `let_exits_shown` gives the exits.

THE PREMISES, each an argument or a hypothesis of the statement.
- THE READING (`let_reading`, of the arguments `reads` and `shown`): NOT
  CLAIMS OF THIS FILE. The statement of the top names the reading and
  has to discharge them, by claims about the compiler's abstraction of
  names. (1) Of an expression that reads as a `Let`, `Expr.descr`
  answers a `Let`, and every opening that is shown of it reads: the
  pattern is one bound variable, which reads at the normal mode; the
  body reads; and the `Let` of that variable and that body is a variant
  of the term. (2) `Let.pattern_match` runs its function on an opening
  that is shown.
- THE READING OF THE USES (`uses_of`) reads the record of the uses of
  the accumulator and nothing else of it: two accumulators with the same
  record have the same uses.
- THE RELATION `kept`: reflexive (`kept_refl`), transitive
  (`kept_trans`), and kept by the calls of a `Let` on the accumulator
  around what `simplify_named` does (`kept_by_let_calls`: ONE premise on
  the three calls, in the order of the text).
- WHAT THE `Let` ASKS OF ITS RUN (`let_asks`), a nest on the declared
  calls, each asked at every fuel and in every state: IT IS NOT ONE
  TRACE OF ONE RUN. For every opening shown: the body shown is covered;
  what `simplify_named` returns is `named_binds_as rd` (THAT THE
  VARIABLE SHOWN IS FRESH IS NOT A PREMISE HERE: the proof does not need
  it; a theorem about `simplify_named` asks it where it needs it, as the
  theorem of the binding does of the typing environment); and, after a
  result (`after_named`):
  (a) THE USES OF CONTINUATIONS ARE KEPT by `simplify_named`
      (`uses_kept`, under the reading of the uses that the form is
      given);
  (b) `simplify_named` keeps the accumulator under `kept`;
  (c) THE ACCUMULATOR THAT GOES TO THE BODY READS AS ONE ENVIRONMENT of
      which four things hold. It keeps the environment before as a meet
      keeps an environment (`typing_env_kept`, `FlambdaMeetKeepsSpec.v`:
      it fits, `typing_env_fits`; what fitted the environment before,
      was of a kind in it or was known to it, is so in this one). What
      may occur in terms under the environment before may occur in terms
      under it (`terms_kept`, `SimplifyBindingTermsSpec.v`). THE FORM
      ASKS THESE TWO OF THE ENVIRONMENT OF EVERY NEW USE; the uses of a
      `Let` are those of its body, which the hypothesis on the fuels
      gives from the environment of the body. It follows the `Let` with
      every list of outer places kept (`let_starts_all`: the form says
      the exits with every such list kept, and the model's rule for the
      exits of a `Let` asks `let_starts` at the property that is kept).
      And the body has what it asks of its own run, under the
      accumulator that goes to it.
  (b) AND THE FIRST THREE THINGS OF (c) ARE WHAT THE FORM
  `binding_after` OF `SimplifyBindsFullySpec.v` SAYS of the accumulator
  of a result, where the two calls that follow keep the reading. What a
  test decides of `typing_env_fits` on a test call: that the environment
  is well formed, that its types are well formed, and that no name has
  an obviously bottom type; not that its levels agree, nor that it is
  kinded.
- `asks` gives `let_asks` at a `Let`, and `data` at a `Let` is
  `let_described` of the data of the body: the top defines `asks` and
  `data` so.

THREE NEW GROUPS OF CLAIMS, 7 FIELDS, OF WHICH 6 ARE NEW CLAIMS. EACH IS
ASSUMED, NOT PROVED. Each has a comment that begins ASSUMED.
- `let_texts`, 3 fields: the declared `simplify_let` and two functions
  of the accumulator run as their texts.
- `let_results`, 3 fields, OF WHICH ONE IS REPEATED: what
  `SE.simplified_invalid` returns and the parts of what
  `SE.simplified_let` returns (new); and what `SE.notify_removed` keeps,
  WHICH IS A FIELD OF THE GROUP `switches` OF
  `SimplifySwitchContractsSpec.v`. A field that is repeated is the same
  claim, and is counted once.
- `named_text`, 1 field: the declared `simplify_named` runs as its text.
  The second statement alone takes it.
THE SIX NEW CLAIMS WERE TESTED OUTSIDE THIS TREE, ON STATES BUILT BY
HAND (test 66): the comment of each field says the inputs tried and the
control. The repeated field is not of that test: its comment has the
count of the test of the landed field. NOT A RUN OF SIMPLIFY ON A TERM.
A test that a function runs as its text compares the compiler's function
with the OCaml extracted from the text, on the inputs tried; the
extracted function calls the extracted texts of what it calls, so an
agreement is of all of them together. THE COMPARISON. AN AGREEMENT IS
ONE OF TWO THINGS: both return the same value, or BOTH RAISE THE SAME
EXCEPTION. For `simplify_let` and `simplify_named` each of the two runs
in a process of its own, for 30 seconds at most, and the same value is:
the two values, written out with their closures, are the same bytes, or
are not the same bytes and, read back, are the same word for word. THE
SECOND CASE DID NOT OCCUR: every pair of values that the two returned in
those processes was the same bytes. For
the two functions of the accumulator the two run in one process, and the
same value is: the same word for word. The same exception is: the two
print as the same string (every fatal error of the compiler prints as
one). ONLY WHAT A CALL RETURNS OR RAISES IS COMPARED, not the state that
it leaves. A call that does not end is no agreement; in a process of its
own it is counted apart, as no answer, and there was none. So the test
says nothing of a call that does not terminate. THE LIMITS OF THAT TEST:
one accumulator, at the toplevel of a unit, and those that the
compiler's functions answer from it; patterns of one variable; no set of
closures, no static constants and no `Rec_info` as a defining
expression; the function for the bodies of functions is never called.

WHAT RUNS OF THE COMPILER SHOW, of the premises that a run decides. By a
count outside this tree (version 10 of the table of reach, row
simplify_let), on runs of the compiler's Simplify on the test units of
its tree, default flags: 19795 `Let`s checked (this count, and 14800 and
19770 below, as version 21 of the table of reach gives them, with the
bound 33000 on the checker's work in a unit); the checker reports no
failure among its selected checks on 14800. Where one failed, the
pattern was not one variable (a static pattern, or a set of closures:
NOT COVERED), or the count could not read the environment (a type that
the model has not). The environment that goes to the body knows every
name that the environment given knows on all 19770 that reach the body,
and the uses of each continuation in the accumulator of the result are
those of the accumulator given on the same 19770. `simplify_named`
answered `Rewritten` on none of the answers seen. NOT CHECKED BY THAT
COUNT: that the levels of the environment after agree and that its
aliases are kinded (two parts of `typing_env_fits`); the two parts of
`typing_env_kept` on types and kinds; `terms_kept`; `let_starts_all`;
what the term kept does (`named_as`, `named_no_value`); anything of
`kept`, which is an argument; what the body asks of its own run; the
claims. A PREMISE THAT IS OF EVERY FUEL AND EVERY STATE, or of every
start, is not shown by a count of calls: the count shows what was
observed on them.

REACH OF `let_binary_down_step`: SAYS NOTHING OF THE COMPILER AS STATED:
it assumes `make_constant_of_number` and `make_zero` of `makers`;
`make_naked_constant` of `result_makers`; `make_bool_constant` of
`physical_equality`; `num_minus_one` of `numbers`, which cannot all hold
of the compiler, with no condition on the reading (the section "Claims
that do not hold of the compiler").

REACH OF THE OTHER STATEMENTS, AND ON RUNS FOR ALL: reach not shown. By
the count above, on runs of Simplify on the tree's test units the cited
checker reports no failure among its selected checks on 14800 of the
19795 `Let`s that it checked (of 22501; 14800 and 19795 as version 21
of the table of reach gives them, with the bound 33000 on the checker's
work in a unit); it does not check `named_as`, `named_no_value`,
`let_starts_all`, `kept`, `terms_kept`, two parts of `typing_env_fits`,
two parts of `typing_env_kept`, nor what the body asks of its own run.
It counts no claim of the groups. THE COUNT IS OF THE FIRST STATEMENT,
on every `Let`. Of what the second asks of the defining expression
(`binary_named_asks`) it checks that the pattern is one variable, and
nothing else.

OF `let_down_step`: COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED BY
THIS COUNT: Under a faithful reading of the Let, of its variables as
different, and of the free names of the body answered, `let_descr` and
`let_opens` cannot hold together for the opening shown. A finite history
of public calls makes the counter and the stamp of that opening, and it
needs 2^63 - 1 temporary creations with resets between them; such a
history is not counted as one that a run can perform. The formal
statement has no explicit guard requiring an admitted public-call
history.

NOT COVERED: an answer `Rewritten` of `simplify_named` (`named_binds_as`
refuses it); a pattern that is not one variable; what the premise on
`simplify_named` does not cover. By the second statement: every `Let`
whose defining expression is not one of the binary primitives that read,
or whose kind is not the kind of the results of the primitive; what the
theorem of `SimplifyNamedBinaryBindsFullySpec.v` does not cover. NOT
SAID: that `simplify_expr` returns; anything of the way up (the `Let`
rebuilt or dropped), which is another statement.

## A witness for premises of the way down of a `Let`

FOUR THEOREMS (`SimplifyLetWitnessSpec.v`). A WITNESS, NOT A RESULT
ABOUT SIMPLIFY: they show that premises of the way down of a `Let` can
hold. Two are about the model alone; one is about the reading of the
uses of a continuation of this folder; one is about a relation between
accumulators that holds of every two. NO THEOREM OF THIS SECTION SAYS
ANYTHING OF WHAT A CALL OF THE COMPILER RETURNS.

WHAT IS WITNESSED.
- THE OPENING OF A `Let` (`opening_of_a_let_statement`). The reading of
  a `Let` asks that the `Let` of the variable that the opening shows,
  with the body shown, is a variant of the term (the last part of
  `opening_reads`). Here: a `Let` that stores the variable 1, whose body
  applies a continuation to that variable, and the `Let` of the variable
  2 with the body on the variable 2, are variants, for every kind,
  defining expression and continuation. So the premise can hold where
  the opening shows a variable that the term does not store.
- THE HYPOTHESIS ON THE READING OF THE USES
  (`uses_read_reads_the_record_statement`). The statement of the way
  down takes any reading of the uses of a continuation that reads the
  record of the uses of the accumulator and nothing else of it. The
  reading `uses_read` of `SimplifyExprReadingsSpec.v` is one.
- AN ENVIRONMENT THAT FOLLOWS A `Let` WITH EVERY LIST OF OUTER PLACES
  KEPT AND KEEPS THE ONE BEFORE, WITH WHAT MAY OCCUR IN TERMS
  (`after_a_let_statement`). Under the environment that knows nothing,
  with the property that every valuation has (`good_always`): the
  environment in which the one variable is defined, at the kind of
  values, follows the `Let` of that variable at that kind, for every
  defining expression, with every list of outer places kept that the
  environment that knows nothing knows (`let_starts_all`, `outers_known`
  of `FlambdaModelExitsSpec.v`: not an arbitrary list; with the list of
  no place that is `let_starts`); it keeps the environment that knows
  nothing (`typing_env_kept`: it fits, and what fitted that one or was
  of a kind in it is so in this one); and what may occur in terms under
  that one may occur in terms under it (`terms_kept`: constants only).
- THE PREMISES ON `kept` (`kept_can_hold_statement`). The two statements
  of the way down are of every relation `kept` between accumulators that
  is reflexive and transitive and that the calls named keep. The
  relation that holds of every two accumulators (`kept_always`) has the
  six premises. WITH IT THE PART OF THE CONCLUSION ON `kept` ASKS
  NOTHING MORE. The form of the way down still says, with any relation,
  what it says of the uses of each continuation (`uses_know`,
  `SimplifyExprFormsSpec.v`). A relation that says something is for the
  statement of the top to give, with the proof that the calls keep it.

WHAT THIS DOES NOT SHOW. That the premises on the calls hold (what
`Expr.descr`, `Let.pattern_match`, `simplify_named` and the functions of
the accumulator return): a test decides parts of them on the calls
tried, and a premise that is of every fuel and every state is not proved
by it. That an environment that Simplify builds after a `Let` fits: the
third statement is of one environment, with no equation. NO JOINT
INSTANCE OF ALL THE PREMISES OF THE WAY DOWN OF A `Let` HAS BEEN
ESTABLISHED, here or by the tests.

THE COUNT. This unit adds six theorems to what the target prints. The
target printed 552 before them and prints 558 with them.

## The equations on the parameters at a use

ONE THEOREM, `add_equations_on_params` (`SimplifyJoinEquationsSpec.v`),
about the loop of that name in `Join_points.v` of Simplify. Where a
continuation is used, Simplify gives each parameter, in the environment
of the use, the type of its argument: by an equation, or, where the
subkind of the parameter says something, by a meet of that type with
the unknown type of the subkind and then an equation. UNDER ALL THE
PREMISES OF THE STATEMENT, IF IT RETURNS, the environment returned
reads as an environment of the model with `equations_added`: it keeps
the environment given (`typing_env_kept`), the same simples may occur
in terms, and it HOLDS WHERE THE PARAMETERS HOLD THE VALUES OF THE
ARGUMENTS. That last part supposes four things of a valuation: the
static environment is valid; the valuation satisfies the environment
given strictly; no name under a `Get_tag` relation of that environment
holds an immediate in it; each parameter holds in it the value of its
argument, which is of the kind of the parameter and of its subkind.
Such a valuation gives one that agrees with it on what the environment
given knew, satisfies the environment returned strictly, and in which
no name under a `Get_tag` relation of the environment returned holds an
immediate.

THE PREMISES that are not groups. `equations_inputs_fit`: the
environment fits and knows the parameters, and the type of each
argument fits it and is of the kind of its parameter; so ill-kinded
code is shut out, and there are as many types as parameters.
`loop_asks`: what is asked of the calls of the loop. IT IS NO RECORD OF
ONE RUN: of each call that the loop makes, from the environment that
the call before it answered, it asks a property wherever that call
returns, with every fuel and from every state; it does not say that a
call returns, nor that the loop ends. The properties: where the loop
asks an environment the width of the machine, the answer is the 64-bit
one; the environment after each meet and after each equation still
fits (`meet_keeps`, `equation_keeps`), which no contract claims. THE
WIDTH IS ASKED ONLY WHERE THE LOOP ASKS IT, for a parameter whose
subkind says something: a loop over no parameter, or over parameters of
which none has such a subkind, is not shut out on a 32-bit build.

A MEET THAT ANSWERS BOTTOM. The compiler then gives the parameter the
bottom type. The statement holds there too: the environment returned
reads and keeps the one given, and no valuation has the four things
supposed (by the contract of a meet that is bottom). That is said of
those valuations only, not of every run of the compiler in which a meet
answers Bottom.

THE READINGS (`SimplifyJoinReadingsSpec.v`), NEW: a record
`join_readings` of four fields that Rocq cannot define (a variable and
a name of the compiler as the model's; the list of the parameters of a
continuation; the variable and the kind with a subkind of a parameter),
and two definitions: a kind of the compiler as the model's, constructor
for constructor, and the parameters of a continuation read as the
model's variables, kinds and subkinds.

THE GROUP `parameters` (`SimplifyJoinContractsSpec.v`), NEW: five
fields, each ASSUMED, each with the lines of the OCaml original that
were read: `Bound_parameters.to_list` returns the parameters;
`Bound_parameter.name` returns a name that reads as the variable of the
parameter; `Bound_parameter.kind` returns its kind with a subkind;
`K.With_subkind.kind` returns a kind that reads as the kind of the
reading; `T.bottom` returns a type that reads as the model's bottom
type of the kind.

WHAT IT RESTS ON. The group `environments` of
`SimplifyTypingEnvContractsSpec.v` (the claims about `T.meet`,
`T.Typing_env.add_equation` and `T.unknown_with_subkind`) and the group
`parameters`. WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem:
116 names, each a name that Simplify's Rocq text declares and does not
define: 114 of `decl/` and two of the monad. No name of the model and
no name of this folder is in the list.

WHAT IT DOES NOT SAY: that the loop returns (it stops where there are
more parameters than types); that the environment returned knows no
variable that the one given did not (a meet of the loop may define a
variable that exists only in types), which the join asks of a use; what
the caller does with the environment.

THE COUNT. This unit adds one theorem to what the target prints. The
target then prints 199 theorems.

## The parameters of a continuation, defined

ONE THEOREM, `define_parameters` (`SimplifyJoinDefineSpec.v`), about
`DE.define_parameters` of Simplify (`env/Downwards_env.v`), for either
value of its flag `extra`. `Join_points.v` calls it where it makes the
environment of a use of a continuation and the environment of its
handler: it defines each parameter, in turn, in the typing environment,
with the kind of the parameter. UNDER ALL THE PREMISES OF THE
STATEMENT, IF IT RETURNS, the typing environment of the environment
returned reads as an environment of the model with `params_defined`,
which has four parts. It keeps the environment given
(`typing_env_kept`). The names that it knows, at any name mode, are
those of the environment given and the parameters, and no other. The
simples that may occur in terms are those that could and the
parameters. And a valuation that satisfies the environment given
strictly, with the parameters bound to values of their kinds, one for
one, satisfies it strictly; if no name under a `Get_tag` relation of
the environment given held an immediate in the first, none of the
environment returned does in the second.

THE ENVIRONMENT RETURNED IS NOT NAMED: the statement does not say that
it is the model's environment after its own definitions of the
parameters. What it says is what the claims about `TE.add_definition`
say (the group `definitions` of `SimplifyBindingSpec.v`), for each
parameter in turn.

THE PREMISES that are not groups: the typing environment given reads
and fits; the parameters read; they are distinct; and the environment
knows none of them. The last two are what no contract covers: the
compiler stops on a variable that is bound already only where it checks
its invariants.

THE THREE NEW GROUPS (`SimplifyJoinDefineContractsSpec.v`), each field
ASSUMED, each with the lines that were read and with what was tested
outside the tree. `denv_texts`, one field: `DE.define_parameters` runs
as its Rocq text, through the reading of a downwards environment as
the text's record; the text and `define_variable0`, which it calls,
were read beside the OCaml original, line for line; the compiler's
function and the OCaml that Rocq extracts from the text answered the
same, word for word, in two runs: 224 inputs on environments that were
few distinct values, then 132 inputs on 11 environments that are each
another value; in 5 of the 132 neither returns. `folds`, one field:
`List.fold_left`,
as an invariant of the elements gone through and of the value reached;
tested on 15 folds. `parameter_variables`, one field:
`Bound_parameter.var_and_uid` returns the variable of the parameter;
tested on 120 parameters.

WHAT IT RESTS ON. The group `definitions` of `SimplifyBindingSpec.v`
(the claims about `TE.add_definition` and `Bound_var.create`), the
group `parameters` of `SimplifyJoinContractsSpec.v`, the three new
groups, and the lemma of `SimplifyDefineVariableLemmas.v` about the
text of `define_variable0`, which came with the binding. WHAT THE
TARGET PRINTS UNDER `Axioms:` for the theorem:
124 names, each a name that Simplify's Rocq text declares and does not
define: 122 of `decl/` and two of the monad. No name of the model and
no name of this folder is in the list.

WHAT IT DOES NOT SAY: that the function returns (an empty stack of the
variables defined by scope CAN make it stop, on the branch that is
neither `extra` nor a lifted variable; with `extra`, for a lifted
variable, or for no parameter, the stack is not looked at); AT WHICH
KIND the environment returned has each parameter (the model's join
asks that the source and a use have a name at one kind; no claim about
`TE.add_definition` says the kind); anything of the other fields of
the downwards environment, which are all that the flag changes; what
the caller does with the environment.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 272 before it and prints 273 with it.

## The model's join for runs, and the exits of a body at a join

19 THEOREMS OF THE MODEL, AND NONE ABOUT SIMPLIFY: seven in
`FlambdaModelJoinOnRunsSpec.v` and twelve in
`FlambdaModelJoinExitsSpec.v` (each to be reviewed: its definitions and
its statements; the proofs in the two Proofs files). The four files
name the model only and are here until the model's folder takes them.
They say what a theorem about the environment that Simplify gives a
handler has to conclude with, so that the rules for exits (the section
"The model's rules for exits") take it.

WHY THE RUNS ARE A PARAMETER. The model's strict contract of a join
(`join_guarantees`) is of every valuation that satisfies a use and the
source, and instances of the transcribed join have it not (the model's
`transcribed_join_not_strict`). What the model proves is for some runs.
`join_guarantees_on` is the contract with the property of the runs
given: so it may be true of the transcribed join, of the join as the
compiler has since changed it, and of the binary join, each for its own
runs. The first three statements say how it sits beside the model's
two contracts; `join_guarantees_on_in_machine` is the model's statement
in the machine for it; `model_join_with_guarantees_on` puts the model's
theorems about the transcribed join together: it has the contract for
the runs `run_with_values` (the static environment is valid, every
variable that the use knows has a value, the blocks have tags in
range).

WHICH JOIN. The transcribed join, and the model's join wherever this
section names it, are the model's text of the compiler's N-WAY join of
typing environments (the model's `types/join/FlambdaJoinEnv.v`, which
follows the compiler's `types/env/join_env.ml`). THE COMPILER'S
DEFAULT IS THE BINARY JOIN, of which the model has no text. For the
join of the uses of a continuation the compiler reads a flag for the
join algorithm (`types/join_levels.ml` 60 to 127), with three values:
binary, the default (`driver/oxcaml_flags.ml` 212), where it makes the
binary join; n-way, where it makes the n-way join; and checked, where
it makes both and answers from what the n-way join answers. So no
statement of this section about the transcribed join or about the
model's join is about the join that the compiler makes by default.
Tested outside this tree (test 75, 27 November 2026): the default is
the binary join at `-Oclassic`, `-O2`, `-O3` and with no such flag;
and on two instances built by hand the model's meet answers the type
that the compiler's meet answers with the flag at n-way, the new
variables renamed, and not the type that it answers with the flag at
binary or at checked.

THE EXITS OF A BODY (`FlambdaModelJoinExitsSpec.v`). The body is any
term, run alone, and no term is rewritten. No function that makes an
environment is named in the main statements: the source of the join
and the environments of its uses are any environments of which two
things are shown. `source_shown`: the source holds where the
environment of the `Let_cont` holds, with the parameters bound.
`use_shown`: for a valuation that starts an application, with the
parameters bound to the values of the arguments, which are in range and
of the kinds and subkinds of the handler, SOME VALUATION THAT AGREES
WITH IT on what the environment of the application knows and on the
parameters (`agrees_at_use`) satisfies the environment made for the
use and has a property `good_use`. IT NEED NOT BE the valuation of
the application itself: an environment of a use is made with meets, a
meet may define a variable that exists only in types, and a property
asked of the valuation of the use may ask a value of that variable
(satisfaction alone does not). Under them and
the five other premises, `joined_exits_admit` concludes `exits_admit`:
at every exit of the body by the continuation that `exits_admit`
covers (the start under the environment of the `Let_cont`, the static
code closed, the start in range, the values of the kinds and subkinds
of the handler), the variables of the start, with the parameters bound
to the values of the exit, start the handler under the target.

NO JOIN, AND ONE APPLICATION. `target_shown` is what is shown of an
environment for a handler that is made without a join (in Simplify,
the parameters at the unknown types of their subkinds):
`unjoined_exits_admit` concludes `exits_admit` from it. For one
application whose handler is put in its place, what is to be shown is
of the application (`application_starts` of the rules for exits), and
the model's `application_admits` gives it.

THE RANGE. `use_shown` and `target_shown` suppose that the values to
which the parameters are bound are in range; at an exit from a start in
range they are (`exit_in_range` of the rules for exits). So a property
of the valuation of a use may say that the valuation is in range where
the use knows (`known_in_range`), and `known_in_range_run` gives from
it, WHERE THE STATIC ENVIRONMENT IS VALID AS WELL (`statics_valid`, a
premise apart: `known_in_range` does not have it), the property of the
runs of the transcribed join.

WHAT THE STATEMENTS DO NOT GIVE. They are true with the runs and the
properties of valuations as parameters. TODAY THEY ARE DISCHARGED FOR
NO JOIN THAT LEARNS ANYTHING WHERE THE BODY BINDS A VARIABLE: what is
proved of the transcribed join is for uses that know the variables of
the source and no other, and where the answer passes a test
(`kept_defined_at_uses_b`), which a join of such uses can fail (the
model's `arms_shared_field`). That join is the transcribed join with a
meet that is given and has its two contracts; nothing here is of the
compiler's join. `target_good` IS A PREMISE: of the valuation of the
target the contract gives satisfaction, agreement with the valuation
of the use on what the use and the source know, and the definitions of
the analysis, and no more. Not given, so: that the valuation of the
target gives a value to every variable that the target knows; that
those values are in range; that no name under a `Get_tag` relation
holds an immediate in it, which a meet after the join needs. Not here
either: a recursive handler; the uses that are satisfied only with the
exemption of the names that hold poison; the extra parameters of a
handler.

WHAT THE TARGET PRINTS UNDER `Axioms:` for each of the 19: "Closed
under the global context".

THE COUNT. This unit adds 19 theorems to what the target prints. The
target printed 273 before them and prints 292 with them.

A WITNESS OF THE HYPOTHESES OF `target_good`
(`FlambdaModelJoinExitsWitnessSpec.v`, two
theorems, to be reviewed: its three definitions and its two
statements). `target_good` is a premise of the form "of every use and
valuations of which twelve things hold, the valuation of the target
has a property"; it is of use only if the twelve can hold together.
`target_good_run_parts` says that `target_good` is that premise, with
the twelve as one definition (`target_good_run`; its name says "run",
the word of `FlambdaModelJoinOnRunsSpec.v` for the index of a use with
a valuation of it: NO TERM IS RUN, in the model or in the compiler).
`target_good_run_witnessed` gives a use and valuations of which they
hold: the join of `FlambdaModelTagsJoinInstanceSpec.v` (three uses of
a parameter: an immediate 0 or 1, a block of tag 0, a block of tag 1;
the model's join with the model's meet and the compiler's choices),
its first use, and the valuation of the first use of that file, in
which the parameter holds the immediate 0. THE APPLICATION IS
TAKEN TO BE THE USE ITSELF, with no argument, and the handler to have
no parameter: nothing is bound, and the valuation of the use is that
of the application. The static environment is the empty one. The
property at the application and at the use is `valid_tags_in_range`
(the static environment is valid; no name under a `Get_tag` relation
holds an immediate; THE WHOLE STATIC ENVIRONMENT IS IN RANGE, the
numbers of the code that it binds and what each symbol is bound to,
`statics_in_range`: of the empty one nothing is asked; every variable
that the environment knows has a value in range). The
valuation of the use satisfies the source too; the valuation of the
target has `valid_in_range` at the target (the same without the tags);
and IT HAS NOT THE TAGS at the target: a premise `target_good` that
concluded the tags would be false of these valuations. SO THE PAIR WITNESSES
THE HYPOTHESES OF `target_good`, NOT `target_good`.
WHAT IT DOES NOT WITNESS. The six other premises of
`joined_exits_admit` together with this one: no body is here. THAT THE
CONTRACT `join_guarantees_on` HOLDS OF THIS JOIN: IT IS PROVED OF NO
CLOSED JOIN THAT LEARNS SOMETHING; what is proved of the transcribed
join supposes a test on the answer (`kept_defined_at_uses_b`), which
this join does not pass. A handler with a parameter that is bound, or
an application that knows less than its use. Anything of the
compiler's join.

WHAT THE TARGET PRINTS UNDER `Axioms:` for each of the two: "Closed
under the global context".

THE COUNT. This pair adds 2 theorems to what the target prints. The
target printed 299 before them and prints 301 with them.

ONE RULE FOR VALUATIONS IN RANGE (`FlambdaModelJoinInRangeSpec.v`, one
theorem, to be reviewed: its two definitions and its statement).
`joined_in_range_exits_admit` puts together three statements: the
rule of a join at the exits of a body (`joined_exits_admit`), that the
valuations in range have the property of the runs
(`good_runs_in_range`), and that the valuation of the target is in
range (`target_valued_in_range`,
`FlambdaModelJoinTargetRangeSpec.v`), so that a statement about
Simplify has ONE rule with the premises that are left. ITS
CONCLUSION (`exits_admit`) IS OF THE EXITS THAT IT SPEAKS OF, AND OF
NO OTHER: a run of the body from a start that has the property, with
closed static code and a start in range, that leaves by the
continuation with values of the kinds and subkinds of the handler, to
which the parameters are bound. Of each such exit a run starts under
the target, with a valuation that has
`valid_in_range_with extra` at the target: the static environment is
valid; THE WHOLE STATIC ENVIRONMENT IS IN RANGE and every variable
that the target knows has a value in range (`known_in_range`); and
`extra` holds. THE PREMISES THAT ARE LEFT. Of the rule of a join: the
exits of the body are shown of the applications, each with a
valuation that also satisfies the environment of the `Let_cont`; the
source and the uses are shown of them (`source_shown`, `source_known`,
`uses_shown`), where the property of the valuation of a use gives
that the static environment is valid and that the valuation is in
range where the use knows; THE JOIN HAS THE CONTRACT ON THE RUNS WITH
VALUES (`join_guarantees_on` at `run_with_values`): A PREMISE, proved
of no closed join that learns something. Of the range of the target
(`answer_in_range`), WHICH NO FILE OF THIS FOLDER SHOWS OF A JOIN THAT
LEARNS SOMETHING:
each use knows every variable that the source knows; every variable
that the target knows is known to the source or has a definition in
the analysis (IT FAILS WHERE THE TARGET KNOWS A VARIABLE THAT THE
SOURCE DOES NOT KNOW AND THAT HAS NO DEFINITION IN THE ANALYSIS. IT
FAILS OF THE MODEL'S OWN JOIN ON INSTANCES, computed and not proved,
in no file of this folder: THE JOIN BRINGS INTO THE TARGET, UNDER ITS
OWN NAME, A VARIABLE THAT THE USES KNOW and that the source does not
know, and the analysis has no definition for it (the imported
variables of the model's `types/join/FlambdaJoinEnv.v`). Tested
outside this tree (28 November 2026), on inputs built by hand: where
both of two uses know the variable, the target knows it and the
analysis has no definition for it on 6 of 6 inputs; where one of the
two uses knows it, on 4 of 12 inputs, and on the other 8 the target
does not know it. THE COMPILER'S N-WAY JOIN BRINGS VARIABLES IN ON
UNITS OF THE TREE'S TESTS. A count outside this tree (version 16 of
the table of reach, 27 November 2026: runs of the compiler's Simplify
on those units UNDER THE FLAG OF THE N-WAY JOIN, which is not the
compiler's default; no input built by hand): the compiler's join of
the uses of a continuation defines in its result a variable of the
environments joined at 502 of 2516 joins at the default flags and at
724 of 3133 at `-O3`; at 41 of the 3133, and at none of the 2516, it
brings in a variable, with an equation, that some and not all of the
environments joined know. IT IS A COUNT OF WHAT THE COMPILER'S JOIN
DEFINES, NOT OF WHETHER THE ANALYSIS HAS A DEFINITION: that was not
counted; and nothing was counted of the binary join, the compiler's
default, of which the model has no text. WHETHER A MEET OF THE LAST
PHASE OF A JOIN CAN DEFINE SUCH A VARIABLE TOO IS NOT KNOWN HERE. A
CLOSED INSTANCE AT WHICH IT FAILS is `use_witness_not_in_range`, of
the witness of the rule where the join brings in a variable that the
uses know, below: its target is CHOSEN, and the contract of a join is
proved of it; NO JOIN IS COMPUTED THERE); the
analysis describes the uses; at each use, every variable with a
definition that the source does not know has a simple there, and a
constant of a definition there is in range. And, for `extra`: what the
contract gives of the valuation of the target gives `extra` of it
(`target_good` at `extra`). For the property that every valuation has
this premise is discharged by a theorem (`target_good_always`); it
stays a premise of the statement. FOR THE TAGS IT IS A
PREMISE THAT NO FILE OF THIS FOLDER SHOWS, and that is false of one
join that the model computes (the witness, above).
WHAT IT DOES NOT SAY: that a join has the contract, or the things of
`answer_in_range`; anything of the compiler's join; anything of a
handler that is recursive.

A CLOSED WITNESS OF THOSE PREMISES
(`FlambdaModelJoinInRangeWitnessSpec.v`, three theorems, to be
reviewed: its definitions and its three statements).
`joined_in_range_witnessed`: the eight premises of the rule hold
together of ONE CLOSED INSTANCE: the environment that knows nothing
(`Typing_env.create`); the term that applies the continuation 1 to no
argument; a handler with no parameter; one application, of that
environment and no argument; and the inputs of a join whose source
and whose one use are that environment, WITH A TARGET AND AN ANALYSIS
THAT ARE CHOSEN: the target is the source, and the analysis is the
one that says nothing. THE CONTRACT OF A JOIN IS PROVED OF THEM
DIRECTLY; no function of the model that computes a join is called,
and no statement says that the model's join answers this target. The
property of the valuations, at the start and at the use, is that the
static environment is valid and in range
(`valid_in_range_with good_always`). `joined_in_range_run`: a run of
the term from the empty static environment, with no variable, the
empty heap and no read, and a valuation that has the property, leaves
by the continuation, and every premise of `exits_admit` about the run
holds: the conclusion of the rule is not empty at the instance.
`in_range_witness_admits`: what the rule then gives of it.
WHAT THE WITNESS DOES NOT SHOW, IN PLAIN WORDS: THE TARGET OF THE
WITNESS LEARNS NOTHING (it is the source) and the environment
knows no variable, so the things of `answer_in_range` and what is
shown of the source and of the use hold of no variable at all. NO
WITNESS WITH A JOIN THAT LEARNS SOMETHING IS PROVIDED: the contract
of the join is proved of no closed join that learns something. No
term of the compiler is run, and nothing is said of the compiler's
join.

WHAT THE TARGET PRINTS UNDER `Axioms:` for each of the four theorems:
"Closed under the global context".

THE COUNT. The two pairs add 4 theorems to what the target prints. The
target printed 431 before them and prints 435 with them.

THE RULE WHERE THE JOIN BRINGS IN A VARIABLE THAT THE USES KNOW
(`FlambdaModelJoinInRangeUseSpec.v`, two theorems, to be reviewed:
its definition and its two statements). The rule for valuations in
range, above, takes `answer_in_range`, whose second part (every
variable that the target knows is known to the source or has a
definition in the analysis) fails of a join that brings into its
target, under its own name, a variable that the uses know, that the
source does not know and that has no definition in the analysis.
`joined_in_range_use_admit` IS THAT RULE, WORD FOR WORD, WITH
`answer_in_range_at_uses` IN THE PLACE OF `answer_in_range`. WHAT THE
NEW PREMISE ASKS: the analysis describes the uses; and, OF EACH USE
THAT IS NOT BOTTOM: the use knows every variable that the source
knows; every variable that the target knows is known to the source,
OR TO THAT USE, or has a definition in the analysis; every variable
with a definition that the source does not know has a simple at that
use, and a constant of a definition there is in range. Of a use that
is bottom these three things are not asked (`answer_in_range` asks
the first and the last of every use): the proof takes them of a use
that a valuation satisfies strictly, and no valuation satisfies so a
use that is bottom. That the analysis describes the uses is asked of
all the uses, bottom or not. `in_range_gives_at_uses`:
`answer_in_range` gives the new premise, so this rule says no less
than the rule above. The proof
of the rule applies, at each use, `target_valued_in_range_at_use`
(`FlambdaModelJoinTargetRangeUseSpec.v`). WHAT THE NEW PREMISE COVERS,
AND WHAT IT DOES NOT. A variable that the target knows, that the
source does not know and that EVERY use that is not bottom knows: the
second thing holds of it at each such use. A variable that the target
knows, that the source does not know, that has no definition and that
SOME use that is not bottom does not know: the second thing FAILS at
that use, so of a join that brings in a variable that some of its
uses know and others do not, this rule says nothing either. Whether a
meet of the last phase of a join can define a variable of the target
that no use knows is not known here. WHAT WAS COMPUTED OF THE MODEL'S
OWN JOIN, not proved, in no file of this folder (28 November 2026),
on inputs built by hand: where both of two uses know the variable,
everything that the new premise asks holds of the answer of the
model's join on 6 of 6 inputs (the analysis has no definition there,
so what is asked of definitions asks nothing); where one of the two
uses knows it, on the 4 of 12 inputs on which the target knows the
variable the second thing fails at the other use, which is not
bottom. THE OTHER PREMISES are those of the rule above: THE JOIN HAS
THE CONTRACT ON THE RUNS WITH VALUES stays a premise, proved of no
closed join that learns something. WHICH JOIN: none is named; where a
caller takes the model's join, it is the text of the compiler's
N-WAY join; the compiler's default is the BINARY join, of which the
model has no text; it makes the n-way join where the flag for the
join algorithm says n-way, and beside the binary join where it says
checked. NOTHING WAS COUNTED OF THIS STATEMENT: its premises on the
join (the contract, `answer_in_range_at_uses`) are shown of no join
of the compiler, and of no closed join of the model that learns
something. WHAT WAS COUNTED AT THE COMPILER'S N-WAY JOIN, outside
this tree, is of three things of the compiler that are LIKE three of
the things asked of each use. THEY ARE NOT THESE PREMISES, AND THE
COUNTS ARE NO BOUNDS ON WHERE THE PREMISES HOLD: the second thing
counted can fail where the premise holds (the variable may have a
definition in the analysis, which was not counted), and the third
was not decided at some uses. (The notes of version 17b of the table
of reach, 28 November 2026: runs of the compiler's Simplify on 1021
units of the tree's tests under the flag of the n-way join, which is
not the compiler's default; no input built by hand.) The joins of the
uses of a continuation are 2516 at the default level and 3133 at
`-O3`; their
uses that are not bottom are 2516 (one at each join) and 3720. "The
use knows every variable that the source knows": at every one of
those uses. "Every variable that the join brings into its result
under its own name is known to the use": at 2516 of 2516 and at 3673
of 3720; IT FAILS at 47 uses, of 41 joins, all at `-O3`: there the
second thing asked fails unless the analysis has a definition for the
variable, which was not counted. "Every variable that the join makes
has a simple at the use": at 2516 of 2516 and at 3714 of 3720; not
decided at 6 uses, of 2 joins. All three at every use that is not
bottom: at 2516 of 2516 joins and at 3091 of 3133. NOT COUNTED: that
a constant of a definition is in range; that the target knows no
other variable (one that a meet of the last phase of the join
defines: whether that can be is not known here); the contract;
anything of the binary join. WHAT IT DOES NOT
SAY: that a join has the contract, or the things of
`answer_in_range_at_uses`; anything of the compiler's join; anything
of a handler that is recursive.

A CLOSED WITNESS OF THE PREMISES OF THAT RULE
(`FlambdaModelJoinInRangeUseWitnessSpec.v`, four theorems, to be
reviewed: its three definitions and its four statements).
`in_range_use_witnessed`: the eight premises of the rule hold
together of ONE CLOSED INSTANCE. The term, the handler, the
application and the property of the valuations are those of the
witness above, by their names. The source of the join is the
environment that knows nothing; ITS ONE USE IS THAT ENVIRONMENT WITH
ONE VARIABLE DEFINED, at the kind of values and at the name mode of
the variables that may occur in types only, with the unknown type of
the kind; THE TARGET IS CHOSEN TO BE THAT USE, and the analysis is
the one that says nothing; the one variable to avoid is that
variable. THE CONTRACT OF A JOIN IS PROVED OF THEM DIRECTLY.
`use_witness_inputs_fit`: the inputs are well formed in the sense of
the model's contract of a join of environments, and the use is
kinded. `use_witness_not_in_range`: `answer_in_range` IS FALSE of
that target and that analysis; so the contract of a join does not
give it, and the rule above says nothing of this instance.
`in_range_use_witness_admits`: what the new rule gives of the
witness; the term and the start are those of `joined_in_range_run`,
which names no join, so the conclusion is not empty at the instance.
WHAT THE WITNESS DOES NOT SHOW, IN PLAIN WORDS. NO FUNCTION OF THE
MODEL THAT COMPUTES A JOIN IS CALLED, AND THE MODEL'S OWN JOIN DOES
NOT ANSWER THIS TARGET ON THESE INPUTS: computed and not proved, in
no file of this folder (28 November 2026), the model's join answers
there a target that does not know the variable, with the compiler's
choices and with the repaired ones, with the variable to avoid or
with none (the use says nothing of the variable but its kind). So it
is a witness that the premises are not contradictory where the
target knows a variable of the use, and NO WITNESS THAT A JOIN BRINGS
THIS VARIABLE IN. THE USE IS NOT THE ENVIRONMENT OF THE APPLICATION:
that environment knows nothing, no term binds the variable, and what
is shown of the use is shown with a valuation that gives the
variable the tagged immediate 0, chosen in the proof. THE TARGET HAS
NO EQUATION: it says nothing of the variable but its kind, and
LEARNS NOTHING, as the target of the witness above; the contract of
a join is still proved of no closed join that learns something.
There is one use: nothing is shown of a variable that some uses know
and others do not, of a definition in the analysis, of a parameter.
No term of the compiler is run, and nothing is said of the
compiler's join.

WHAT THE TARGET PRINTS UNDER `Axioms:` for each of the six theorems:
"Closed under the global context".

THE COUNT. The two pairs add 6 theorems to what the target prints. The
target printed 563 before them and prints 569 with them.

## The environment of a use

TWO THEOREMS (`SimplifyJoinUseEnvSpec.v`) about `Join_points.v` of
Simplify, where it makes the environment of a use of a continuation:
from the environment recorded with the use, it sets the replay
history, defines the parameters of the continuation
(`define_parameters`, above) and gives each the type of its argument
(the loop `add_equations_on_params`, above).

`add_equations_on_params_names`: THE LOOP, A SECOND TIME. The model's
statement of the join of environments is for uses that know the
variables of the source and no other. The first theorem of the loop
does not say that the environment returned knows no new variable, and
it cannot: a meet of several cases, under the flag of the n-way join,
defines variables that exist only in types. So the second statement
has ONE MORE PREMISE ABOUT THE CALLS OF THE LOOP, `loop_adds_no_name`,
in the form of `loop_asks`: wherever a call of the loop returns, the
meet and the equation that follow answer an environment that knows no
name that the one given did not. IT IS NO RECORD OF ONE RUN and it
does not say that a call returns. Under it, and the premises of the
first statement, IF THE LOOP RETURNS, the environment returned has
`equations_added` and knows no name that the one given did not
(`no_new_name`). A loop with a meet that defines a variable is shut
out.

`compute_use_env_with_ids`: THE ENVIRONMENT OF A USE. UNDER ALL THE
PREMISES OF THE STATEMENT, IF IT RETURNS, the typing environment of
the environment returned reads as an environment of the model with
`use_made`, which has four parts. It keeps the environment of the use
(`typing_env_kept`). The names that it knows are those of the
environment of the use and the parameters, and no other. The simples
that may occur in terms are those that could and the parameters. And
IT IS SHOWN OF THE USE (`use_shown`, `FlambdaModelJoinExitsSpec.v`),
for a handler whose parameters have the kinds and the subkinds read:
where a run starts at the use with a valuation that has the property
`good`, and the parameters are bound to the values of the arguments,
which are in range and of the kinds and the subkinds, some valuation
agrees with that one on what the environment of the use knew and on
the parameters, satisfies the environment returned strictly and has
`use_good`.

`use_good` has three parts: the static environment is valid; no name
under a `Get_tag` relation of the environment holds an immediate;
every variable that the environment knows has a value in range AND
what every symbol is bound to is in range (`known_in_range` of
`FlambdaModelExitsSpec.v`). The first two are what the claims of a
meet suppose of a valuation. The first and the third give the property
`run_with_values` of the model's join, by `known_in_range_run` of
`FlambdaModelJoinExitsSpec.v`; they are not that property, and the
third asks more of numbers than it does. (The join also asks that the
valuation satisfies the source: that is in the statements of the
exits, not here.) The property `good` of the statement is any property
that gives `use_good`.

THE PREMISES that are not groups. `use_inputs_fit`: the environment of
the use fits; the parameters are distinct and it knows none of them;
the arguments may occur in terms under it; the type of each argument
fits it and is of the kind of its parameter. `use_asks`: what is asked
of the calls: wherever the call that sets the replay history returns,
and from what it returns wherever the definition of the parameters
returns, the loop from that environment is asked `loop_asks` and
`loop_adds_no_name`. IT IS NO RECORD OF ONE RUN.

THE TWO NEW GROUPS (`SimplifyJoinUseEnvContractsSpec.v`), each field
ASSUMED, each with the lines that were read and with what was tested
outside the tree. `use_texts`, two fields:
`One_continuation_use.env_at_use` and `One_continuation_use.arg_types`
return the environment and the types of the text's record; on 495
uses the compiler's functions and the text answered the same.
`use_denv_texts`, two fields: `DE.with_replay_history` and
`DE.map_typing_env` run as their Rocq texts, through the reading of a
downwards environment as the text's record; the compiler's functions
and the OCaml that Rocq extracts from the texts answered the same on
99 inputs (in 22 neither returns) and on 55 inputs (in 12 neither
returns). Not seen: a replay history made by a pass of Simplify.

WHAT IT RESTS ON. The two theorems above it (`add_equations_on_params`,
`define_parameters`) and their groups; the definitions `use_shown` and
`known_in_range` of the model's side (`FlambdaModelJoinExitsSpec.v`,
`FlambdaModelExitsSpec.v`); the two new groups. WHAT THE TARGET PRINTS
UNDER `Axioms:`: for `add_equations_on_params_names` 116 names (114 of
`decl/` and two of the monad), for `compute_use_env_with_ids` 144
names (142 of `decl/` and two of the monad), each a name that
Simplify's Rocq text declares and does not define. No name of the
model and no name of this folder is in the lists.

WHAT IT DOES NOT SAY: that either function returns; AT WHICH KIND the
environment returned has each parameter (the model's join asks that
the source and a use have a name at one kind; no claim about
`TE.add_definition` says the kind); anything of the other fields of
the downwards environment; anything of the identifier
and the kind of the use, which the function returns with the
environment; that the valuation of the TARGET of a join is in range
(no statement of the model gives it); what the caller does with the
environment.

THE COUNT. This unit adds two theorems to what the target prints. The
target printed 292 before them and prints 294 with them.

## The parameters at the unknown types of their subkinds

ONE THEOREM, `add_parameters_unknown_types`
(`SimplifyJoinUnknownTypesSpec.v`), about
`DE.add_parameters_with_unknown_types` of Simplify
(`env/Downwards_env.v`), called with neither of its optional arguments,
for either value of its flag `extra`. `Join_points.v` calls it so where
it makes the environment of a handler without a join, and
`Simplify_let_cont_expr.v` for the parameters of a recursive handler:
it defines each parameter, in turn, and gives it the unknown type of
its kind and subkind. UNDER ALL THE PREMISES OF THE STATEMENT, IF IT
RETURNS, the typing environment of the environment returned reads as
an environment of the model with `params_typed`, which has four parts.
It keeps the environment given (`typing_env_kept`). THE NAMES THAT IT
KNOWS, at any name mode, ARE THOSE OF THE ENVIRONMENT GIVEN AND THE
PARAMETERS, AND NO OTHER. The simples that may occur in terms are those
that could and the parameters. And a valuation OF WHICH THREE THINGS
ARE SUPPOSED (the static environment is valid; it satisfies the
environment given strictly; no name under a `Get_tag` relation of that
environment holds an immediate in it), with the parameters bound to
values of their kinds and subkinds, one for one, gives a valuation that
gives each variable that the environment returned knows the value that
the first, parameters bound, gives it, satisfies the environment
returned strictly, and in which no name under a `Get_tag` relation of
it holds an immediate.

THE ENVIRONMENT RETURNED IS NOT NAMED: the statement does not say that
it is the model's environment after its own definitions and equations.
What it says is what the claims about `TE.add_definition` (the group
`definitions`), about `T.Typing_env.add_equation` and about
`T.unknown_with_subkind` (the group `environments`) say, for each
parameter in turn.

THE PREMISES that are not groups. The typing environment given reads
and fits; the parameters read; they are distinct; the environment
knows none of them. If there is a parameter, the width of the machine
of the downwards environment is the 64-bit one: the claims about
`T.unknown_with_subkind` are of that width only. `unknown_types_asks`:
what is asked of the calls. IT IS NO RECORD OF ONE RUN: wherever the
call that makes one unknown allocation mode for each parameter
returns, wherever, for each parameter in turn, the two calls that make
its type return (the kind with a subkind of the parameter; the unknown
type of it, at the mode and the width: `types_ask`), and then, for
each parameter in turn, wherever the calls of its definition return,
the environment after the equation on the parameter
still fits (`equation_keeps`) and knows no new name
(`equation_adds_no_name`); and so on, from the environment that the
equation answers. It does not say that a call returns. No contract
claims what an equation keeps, nor that it defines no variable.

THE TWO NEW GROUPS (`SimplifyJoinUnknownTypesContractsSpec.v`), each
field ASSUMED, each with the lines that were read. `unknown_types_texts`,
one field: `DE.add_parameters_with_unknown_types` runs as its Rocq
text, through the reading of a downwards environment as the text's
record, for any value of its flag and of its two optional arguments;
the text and the three functions of that file that it calls were read
beside the OCaml original, line for line. `two_lists`, two fields:
`ListLabels.map2` and `List.fold_left2` return only on two lists of one
length; the first returns, at each place, what the call on the two
elements at that place returned, and the second is said as an invariant
of the elements gone through and of the value reached. EACH OF THE
THREE FIELDS IS TESTED ON INPUTS BUILT BY HAND (a test outside this
tree, test 61), not on a run of Simplify on a term.

WHAT IT RESTS ON. The groups `environments`
(`SimplifyTypingEnvContractsSpec.v`), `parameters`
(`SimplifyJoinContractsSpec.v`), `definitions`
(`SimplifyBindingSpec.v`), `parameter_variables`
(`SimplifyJoinDefineContractsSpec.v`), the two new groups, the lemma of
`SimplifyDefineVariableLemmas.v` about the text of `define_variable0`,
and lemmas of the three Proofs files of the sections before it. WHAT
THE TARGET PRINTS UNDER `Axioms:` for the theorem: 137 names,
each a name that Simplify's Rocq text declares and does not define. No
name of the model and no name of this folder is in the list.

WHAT IT DOES NOT SAY: that the function returns (as for
`DE.define_parameters`, an empty stack of the variables defined by
scope can make it stop; so can two lists of two lengths); AT WHICH KIND
the environment returned has each parameter; anything of the function
called with allocation modes or with a name mode; anything of the other
fields of the downwards environment; what the caller does with the
environment. WHAT THE FLAG `extra` CHANGES: of an environment THAT IS
RETURNED, only fields other than the typing environment (the replay
history, the variables defined by scope); AND WHETHER THE FUNCTION
RETURNS: with the flag set, the calls on the replay history and on the
stack of the variables defined by scope are not made, so the stop at
an empty stack is passed by.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 294 before it and prints 295 with it.

## The environment of a handler, where no join is made

ONE THEOREM, `compute_handler_env_no_join`
(`SimplifyJoinHandlerNoJoinSpec.v`), about `compute_handler_env` of
`Join_points.v`, which makes the environment under which the handler
of a continuation is simplified, from the environment of the
`Let_cont` (the fork) and the uses of the continuation in the body.

WHICH CASE. THE CONTINUATION HAS TWO USES OR MORE, AND THE FLAG OF THE
JOIN AT JOIN POINTS IS OFF. Where the flag itself is not set, it is
off with no level of optimisation given and at `-Oclassic`, and ON at
`-O2`, `-O3` and `-O4` (`driver/oxcaml_flags.ml` 183 to 189, 207, 253,
274 to 296 and 303). The compiler then
makes no join: it gives each parameter, in the environment of the fork,
the unknown type of its kind and subkind (the theorem of the section
before this one). The two other cases are for other statements: one
use that is inlinable, where the handler is simplified under the
environment of that use; and a join.

NOT COVERED, IN PLAIN WORDS. EXTRA PARAMETERS FROM AN EARLIER PASS: the
statement supposes that the extra parameters given to the function are
none (`no_extra_params`); a continuation to which an earlier pass (an
unboxing, a lifting) gave extra parameters is shut out. CONSTANTS
LIFTED AFTER THE FORK, WHERE ADDING THEM LOSES A READING: the
statement supposes (in `no_join_asks`) that, on each return of the call
which adds them, under each return of the calls before it, the typing
environment returned reads as EVERY environment of the model that the
typing environment before the call read as. ONE WAY: it is not asked
that the two read as the same environments, nor that nothing changed.
NOT EVERY LIFTING IS SHUT OUT BY THIS: an addition that keeps every
earlier reading is not excluded by this condition, subject to all the
other premises. One run that was observed does not give the premise:
it is over every fuel and state. A COMPILER IN WHICH SOME STATE HAS
THE FLAG SET: below, `join_flag_off`.

WHAT IT SAYS. UNDER ALL THE PREMISES OF THE STATEMENT, IF IT RETURNS,
the result says that it is not the case of one inlinable use, it has
the extra parameters and arguments that were given, and the typing
environment of its environment for the handler reads as an
environment `target` of the model with `handler_made`, which has four
parts. It keeps the environment of the fork (`typing_env_kept`). The
names that it knows are those of that environment and the parameters,
and no other. The simples that may occur in terms are those that could
and the parameters. And IT IS SHOWN AS A TARGET (`target_shown`,
`FlambdaModelJoinExitsSpec.v`), for every handler whose parameters
have the kinds and the subkinds read: where a valuation that has
`use_good` at the environment of the fork satisfies that environment
through the variables of the machine, the variables, with the
parameters bound to values in range, of the kinds and subkinds,
satisfy `target` through a valuation that agrees with the first,
parameters bound, on what the environment of the fork knows and on the
parameters, and that has `use_good` at `target` (the static
environment is valid; no name under a `Get_tag` relation of the
environment holds an immediate; THE WHOLE STATIC ENVIRONMENT IS IN
RANGE, the numbers of the code that it binds and what each symbol is
bound to, `statics_in_range`; and every variable that the environment
knows has a value in range).
WHAT IT IS FOR: the model's statement of the exits where several
applications are not joined (`unjoined_exits_admit`) takes
`target_shown`.

THE PREMISES that are not groups. The environment of the fork reads
and fits; the parameters read, are distinct, and that environment
knows none of them; there are two uses or more. `join_flag_off`:
wherever the compiler's function that reads the flag returns, WITH
EVERY FUEL AND FROM EVERY STATE, it returns `false`: A PREMISE ABOUT
THE CONFIGURATION OF THE COMPILER, and no claim. THE FLAG IS MUTABLE:
the function reads a reference at each call
(`ui/flambda_features.ml` 40 to 41; `driver/oxcaml_flags.ml` 303), and
from a state in which the flag is set it returns `true`. SO THE
PREMISE IS FALSE WHERE ONE STATE THAT THE STATEMENT RANGES OVER HAS
THE FLAG SET, and it ranges over every state of the declared type of
the states: THE PREMISE HOLDS OF NO COMPILER IN WHICH SOME STATE HAS
THE FLAG SET, whatever the flags of a run are, and of such a compiler
the theorem says nothing. That the flag is off, or is never set, in
one run does not give the premise. The statement read over fewer
states is another statement, which is not made here and would need
its own argument. THE THEOREM BY CASES ON THE FLAG, with no premise
that the flag has one value, is `compute_handler_env_at_fork`
(`SimplifyJoinHandlerJoinSpec.v`).
`no_extra_params`, above. `no_join_asks`: what is asked
of the calls. IT IS NO RECORD OF ONE RUN: wherever the call that sets
the replay history returns, and from what it returns wherever the call
that adds the lifted constants returns, the typing environment reads
as before; if there is a parameter, the width of the machine is the
64-bit one; and the calls for the parameters are asked
`unknown_types_asks`. It does not say that a call returns.

THE TWO NEW GROUPS (`SimplifyJoinHandlerContractsSpec.v`), each field
ASSUMED, each with the lines that were read. `handler_texts`, two
fields: `DE.with_join_analysis` and `DE.mark_as_cold` run as their Rocq
texts, through the reading of a downwards environment as the text's
record. THE SECOND IS A REPEAT: it is, word for word, the field
`text_de_mark_as_cold` of the group `switches` of the Switch, stated
again so that this theorem does not take the twenty other claims of
that group; it is one claim, tested once, there. `maps`, one field:
`List.map` returns, at each place, what the call on the element at
that place returned. The two fields that are not the repeat are
TESTED ON INPUTS BUILT BY HAND (a test outside this tree, test 61),
not on a run of Simplify on a term; for `DE.with_join_analysis` the
test is with no analysis only, and it HAS NO CONTROL.

WHAT IT RESTS ON. The theorem of the section before this one and its
groups; the group `use_denv_texts` (the text of
`DE.with_replay_history`); the two new groups; the definitions
`target_shown` and `known_in_range` of the model's side and `use_good`
of the section "The environment of a use".
WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem: 207
names, each a name that Simplify's Rocq text declares and does not
define. No name of the model and no name of this folder is in the
list.

WHAT IT DOES NOT SAY: that the function returns (it makes the
environment of every use first, which this handler does not need: if
that stops for one use, the function stops); AT WHICH KIND `target`
has each parameter; anything of the other fields of the downwards
environment, so not whether it is marked cold; anything of the field
`escapes` of the result; what the caller does with the result.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 295 before it and prints 296 with it.

## The environment of a handler, for one inlinable use

ONE THEOREM, `compute_handler_env_one_use`
(`SimplifyJoinHandlerOneUseSpec.v`), about `compute_handler_env` of
`Join_points.v`.

WHICH CASE. THE CONTINUATION IS NOT RECURSIVE AND HAS ONE USE, WHICH IS
INLINABLE. The compiler then makes no join and does not start from
the environment of the `Let_cont` (the fork): THE HANDLER IS SIMPLIFIED
UNDER THE ENVIRONMENT OF THAT USE, with the parameters defined and
given the types of the arguments (the theorem of the section "The
environment of a use"). From the environment of the fork it takes four
fields that are no typing environment (the inlining state, the tracker
of the inlining history, the inlined debugging information, whether it
is at the toplevel of the unit).

NOT COVERED, IN PLAIN WORDS. EXTRA PARAMETERS FROM AN EARLIER PASS: the
statement supposes that the extra parameters given to the function are
none (`no_extra_params`). (The extra ARGUMENTS given are looked up for
the use, and the function stops if there is none or if they say that
the use is invalid: so nothing is supposed of them.) CONSTANTS
LIFTED AFTER THE FORK, WHERE ADDING THEM LOSES A READING: the
statement supposes (in `one_use_asks`) that, on each return of the call
which adds them, under each return of the calls before it, the typing
environment returned reads as EVERY environment of the model that the
typing environment before the call read as. ONE WAY: it is not asked
that the two read as the same environments, nor that nothing changed.
NOT EVERY LIFTING IS SHUT OUT BY THIS: an addition that keeps every
earlier reading is not excluded by this condition, subject to all the
other premises. One run that was observed does not give the premise:
it is over every fuel and state.

WHAT IT SAYS. UNDER ALL THE PREMISES OF THE STATEMENT, IF IT RETURNS,
the result says that it is the case of one inlinable use, it has the
extra parameters and arguments that were given, and the typing
environment of its environment for the handler reads as an environment
`target` of the model with `one_use_made`, which has four parts. It
keeps the environment of the use (`typing_env_kept`). The names that it
knows are those of that environment and the parameters, and no other.
The simples that may occur in terms are those that could and the
parameters. And THE APPLICATION STARTS THE HANDLER UNDER IT
(`application_starts`, `FlambdaModelExitsSpec.v`), for every handler
whose parameters have the kinds and the subkinds read: where a run
starts at the use with a valuation that is `good`, and the arguments
have values in range, of the kinds and subkinds, the variables of the
use with the parameters bound to those values start a run under
`target`, with a valuation that has `use_good` (the static environment
is valid; no name under a `Get_tag` relation of the environment holds
an immediate; THE WHOLE STATIC ENVIRONMENT IS IN RANGE, the numbers of
the code that it binds and what each symbol is bound to,
`statics_in_range`; and every variable that the environment knows has
a value in range).
WHAT IT IS FOR: the model's rules for a handler that is put where its
one application is take `application_starts`. The rule of the way down
takes it with ONE property on both sides: it is to be a property that
gives `use_good` and that `use_good` gives.

THE PREMISES that are not groups. Those of the theorem of the
environment of a use (the use reads; the parameters read; the inputs
fit, `use_inputs_fit`; what is asked of its calls, `use_asks`; `good`
gives `use_good`). `use_inlinable`: wherever the getter of the kind of
the use returns, it returns `Inlinable`: a premise about this use, and
no claim. `no_extra_params`, above. `one_use_asks`: what is asked of
three calls. IT IS NO RECORD OF ONE RUN: wherever the function that
makes the environment of the use returns, wherever the setting of the
typing environment of what it returned to itself then returns, and
wherever the call that adds the lifted constants then returns, the
typing environment reads as before. It does not say that a call
returns.

THE THREE NEW GROUPS (`SimplifyJoinHandlerOneUseContractsSpec.v`),
each field ASSUMED, each with the lines that were read.
`typing_env_texts`, two fields: `DE.typing_env` and
`DE.with_typing_env` run as their Rocq texts. BOTH ARE REPEATS: they
are, word for word, the fields `text_de_typing_env` and
`text_de_with_typing_env` of the group `texts` of the expressions,
stated again, in a group of their own, so that a theorem about a
handler does not take the eight other claims of that group; each is
one claim, tested once, there. `setter_texts`, four fields: four
setters of the downwards environment (`set_inlining_state`,
`set_inlining_history_tracker`, `set_inlined_debuginfo`,
`set_at_unit_toplevel_state`) run as their Rocq texts.
`param_definitions`, one field: `TE.add_definitions_of_params` of
parameters that are none, WHERE IT RETURNS, returns the environment
that it was given; it is not claimed to return.
The five fields that are not repeats are TESTED ON INPUTS BUILT BY
HAND (a test outside this tree, test 61), not on a run of Simplify on
a term.

WHAT IT RESTS ON. The theorem of the section "The environment of a
use" and its groups; the group `two_lists` of the section "The
parameters at the unknown types of their subkinds"; the three new
groups; the definition `application_starts` of the model's rules for
exits; `no_extra_params` of the section before this one.
WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem: 206
names, each a name that Simplify's Rocq text declares and does not
define. No name of the model and no name of this folder is in the
list.

WHAT IT DOES NOT SAY: that the function returns; AT WHICH KIND `target`
has each parameter; anything of the other fields of the downwards
environment, so not of the four that are taken from the environment of
the fork; nothing is supposed of the environment of the fork; what the
caller does with the result.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 296 before it and prints 297 with it.

A SECOND THEOREM OF THE SAME CASE, `handler_env_made_of_one_use`
(`SimplifyJoinHandlerOneUseMadeSpec.v`). THE CALL, THE CASE, THE
READINGS, THE TWELVE GROUPS AND EVERY PREMISE ARE THOSE OF
`compute_handler_env_one_use`; no definition of a premise is new.
UNDER ALL OF THEM, THE CONCLUSION SAYS MORE: the TYPING environment
of the environment for the handler reads as a `target` that has
`use_made` (`SimplifyJoinUseEnvSpec.v`), of which
the last part is that it is SHOWN OF THE USE (`use_shown`,
`FlambdaModelJoinExitsSpec.v`): where a run starts at the use with a
valuation that is `good`, and the arguments have values in range, of
the kinds and subkinds, THERE IS A VALUATION THAT AGREES WITH THE
VALUATION OF THE USE, WITH THE PARAMETERS BOUND TO THOSE VALUES, ON
WHAT THE ENVIRONMENT OF THE USE KNOWS AND ON THE PARAMETERS, satisfies
`target` strictly and has `use_good`. `one_use_made` follows from
`use_made` where the parameters are distinct (the first lemma of
`SimplifyJoinHandlerOneUseProofs.v`). NO CONVERSE IS PROVED HERE, and
none is refuted. `application_starts` gives a valuation that agrees
with the variables of the run on those that may occur in terms; it
does not explicitly retain the agreement that `use_shown` states:
with the valuation of the use, on every variable that the environment
of the use knows, and on the parameters. WHAT IT IS FOR: the model's
rule for a handler that is put where its one application is, taken at
a property that keeps a place around the term (`within`,
`FlambdaModelExitsSpec.v`), asks that the application starts the
handler with that place kept; it is kept by a valuation that agrees
with the valuation of the use on what its environment knows.

REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
STATED COVERAGE AND CONDITIONS: each of them assumes `equation_terms` of
`environments` (coverage and conditions: the input environment, which
fits, with its one variable in its own cache, the name and the type of
the equation, and a faithful reading of the modes of the environment
answered), which fails as specified in its entry (the section "Claims
that do not hold of the compiler"). A reading outside an entry's
coverage and conditions is not classified by that entry; another entry
may still apply.

ON RUNS: reach not shown. A count outside this tree (version 8 of the
table of reach, 27 November 2026, row `compute_handler_env_one_use`,
whose premises this statement shares): at the default flags, 2454
calls of the function in this case, of which 2357 are calls where no
premise that a run decides fails; at -O3, 2613 and 2514. The premises
about the calls made inside are not decided there, and the table has
no count of the conclusion. No run of Simplify on a term is recorded
in which the premises hold together. The premises are those of the first
theorem of the section, and what is said there of what was checked
and of what is outside holds here, word for word.

THE PROOF is the proof of `compute_handler_env_one_use` written again,
step for step, with another last step; the lemmas of
`SimplifyJoinHandlerOneUseProofs.v` about the setters and the extra
parameters are used by their names. No new group and no new field.
WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem: names that
Simplify's Rocq text declares and does not define, and no name of the
model and no name of this folder.

WHAT IT DOES NOT SAY: that the function returns; at which kind `target`
has each parameter; anything of the other fields of the downwards
environment.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 435 before it and prints 436 with it.

## The join at a join point

ONE THEOREM, `join_points_join` (`SimplifyJoinPointsJoinSpec.v`), about
`join` of `Join_points.v`, which `compute_handler_env` calls where the
environment of a handler is made by joining the environments of the
uses of its continuation.

IN ONE SENTENCE: `join` passes to the handler what is shown of the
answer of the join of typing environments, under the reading: the
typing environment of the environment that it returns reads as an
environment that has `shown`, where the answer of that join does. IT
DOES NOT SAY THAT IT IS THE ANSWER ITSELF (the proof keeps the answer;
the statement shows only its reading, and a reading need not tell two
environments apart). THE STATEMENT IS TRUE OF EVERY PROPERTY `shown`
OF THAT ANSWER, ALSO OF ONE THAT NO ENVIRONMENT HAS: it says nothing
of what a join answers, and it shows something only where a statement
that uses it gives a `shown` that holds of the answer (a statement of
`compute_handler_env` where a join is made).

WHAT THE FUNCTION DOES. It asks the join of the equations of common
subexpressions; it brings the extra parameters into the environment of
the fork and into the environment of each use; it calls the join of
typing environments (`T.cut_and_n_way_join`) on the typing environment
of the fork and those of the uses; it sets the answer as the typing
environment of the fork's environment; and, where the join answered an
analysis, it adds extra parameters from it.

WHERE IT IS CALLED. `compute_handler_env` calls `join` where the flag
of the join at join points is set, or the continuation has one use (or
none). AT THE DEFAULT FLAGS THAT IS: no use, or one use that is not
the inlinable use of a continuation that is not recursive.

REACH: reach not shown. A count outside this tree (version 8 of the
table of reach, 27 November 2026, row `compute_handler_env_join`):
the table has no row for `join`; its row of the caller where a join
is made has, at the default flags, 2516 calls, of which 2234 are
calls where no premise of the caller's statement that a run decides
fails (3133 and 2783 at -O3). The premises about the calls made
inside, and so the four premises of this statement, are not decided
there. No run of Simplify on a term is recorded in which the four
premises hold together.

WHICH PREMISES. For the readings and arguments chosen in this
instance, the four conditions below are premises that the statement
shows and that no contract covers, not tests of one run. Their return
requirements range over every fuel and every state, subject to the
guards and choices in their definitions. The theorem cannot be applied
with those readings and arguments when one of these premises fails;
this does not rule out other instances. THE FOUR:
(1) THE JOIN OF THE EQUATIONS OF COMMON SUBEXPRESSIONS ANSWERS NOTHING
(`cse_join_nothing`): it does so where no equation is propagated to
the handler; a run in which one is propagated is NOT covered. (2)
THERE IS NO EXTRA PARAMETER FROM AN EARLIER PASS (`no_extra_params`).
(3) FOR EACH USE THE EXTRA ARGUMENTS ANSWER `Ok` (`extra_args_ok`):
where they have nothing for a use the function stops; where they say
that the use is invalid, the function drops that use from the join,
and such a run is NOT covered. (4) THE JOIN OF TYPING ENVIRONMENTS,
WHERE IT RETURNS, ANSWERS NO ANALYSIS (in `join_answers`): the
compiler's join answers an analysis under the n-way join
(`types/join_levels.ml` 46 to 69) and none under the binary join,
which is the default; SO A RETURN OF THE N-WAY JOIN IS SHUT OUT BY
THIS PREMISE (the statement is about the declared function and says
nothing of the flags; of a call that does not return it holds
emptily). WITH THE FLAG FOR THE JOIN ALGORITHM AT CHECKED the compiler
makes both joins and answers an analysis (`types/join_levels.ml` 70 to
127): that return is shut out too. THE MODEL'S JOIN IS THE TEXT OF THE
N-WAY JOIN, AND THE MODEL HAS NO TEXT OF THE BINARY JOIN: so no
theorem of the model about its own join is about the binary join. THE
RUNS OF THE COUNT ABOVE MADE THE BINARY JOIN: they had no flag for the
join, and the
default is the binary join at `-O3` too (`driver/oxcaml_flags.ml`
212; a test outside this tree, test 75, 27 November 2026, read the
default at `-Oclassic`, `-O2`, `-O3` and with no such flag: the
binary join at each). Each premise concerns the calls specified by
the readings and arguments of this instance. IT IS NO RECORD OF ONE
RUN: the return requirements range over every fuel and every state,
subject to the guards and choices in their definitions. They do not
assert that `Join_points.join` itself returns.

WHAT IT SAYS. Under all the premises of the statement, for every
property `shown` of environments of the model: if, wherever the join
of typing environments returns on the typing environment of the fork,
the typing environments of the uses, in their order, with their ids
and kinds, and the parameters, it answers no analysis and an
environment that reads as an environment of the model that has `shown`
(`join_answers`), then, IF THE FUNCTION RETURNS, it returns no
analysis, the extra parameters and arguments that it was given, and an
environment whose typing environment reads as an environment of the
model that has `shown`.

NO PROGRAM OF THE COMPILER IS WRITTEN IN THE STATEMENT. The text gives
the join of the equations of common subexpressions three getters,
functions of a use. The premise `cse_join_nothing` does not write
them: it is said of SOME three getters that do, on the uses of the
list, what `getters_of_uses` says (the first runs as the getter of the
typing environment of the environment of the use; the second returns
the id of the use and leaves the state; the third runs as the getter
of the equations of the environment of the use). The three of the text
do so, and one claim, `cse_join_getters`, takes the premise to the
call of the text.

THE NEW GROUP (`SimplifyJoinPointsContractsSpec.v`), `join_calls`, two
fields, each ASSUMED, each with the lines that were read.
`filter_map_inv`: `List.filter_map`, where every call answers an
element, returns at each place the element that the call on the
element at that place answered; nothing is claimed where a call
answers no element. `cse_join_getters`: the join of the equations of
common subexpressions uses its three getters only by calling them on
the uses that it is given; with three other getters that run the same
on each of those uses, what holds of what it returns holds too. THIS
FIELD IS A PARTICULAR CLAIM ABOUT THIS FUNCTION OF THE COMPILER, an
extensionality in its getters on the uses given: it is assumed, not
proved here; it is false if the function told two getters apart
otherwise than by what they do on the uses. It carries a property of
every return of the join with the first getters to every return with
the second; it does not pair two runs of the join from one state.
BOTH FIELDS ARE TESTED ON INPUTS BUILT BY HAND, not on a run of
Simplify on a term (the comment of each field says what the test
did). Of the second: three triples of getters that agree on the uses
given; the three answers are the same AS PRINTED (a printed
projection: each new variable named by its place, the lines of the
extension and the allowed names sorted), and ONE COUNTER SHARED BY
THE THREE GETTERS is at three times the number of the uses (the
total: not the calls of one getter, nor those on one use). THE TEST
IS NOT OF THE PREMISE AS STATED (two getters that end with the same
state, from every state); and a test of some triples does not show
the claim of every triple.

WHAT IT RESTS ON. The groups `parameters`
(`SimplifyJoinContractsSpec.v`), `denv_texts` and `folds`
(`SimplifyJoinDefineContractsSpec.v`), `two_lists`
(`SimplifyJoinUnknownTypesContractsSpec.v`), `maps`
(`SimplifyJoinHandlerContractsSpec.v`), `typing_env_texts` and
`param_definitions` (`SimplifyJoinHandlerOneUseContractsSpec.v`), the
new group; `no_extra_params` of the section "The environment of a
handler, where no join is made"; lemmas of the Proofs files of the
sections before it and one of the unit of `Apply_cont`.
WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem: 172
names, each a name that Simplify's Rocq text declares and does not
define. No name of the model and no name of this folder is in the
list.

WHAT IT DOES NOT SAY: that the function returns (an assertion of the
function on the scope of the fork stops it where it fails); what a
join of typing environments answers; anything of a run in which an
equation of a common subexpression is propagated, there is an extra
parameter, a use is dropped as invalid, or the join answers an
analysis; anything of the other fields of the environment returned;
what the caller does with the result.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 429 before it and prints 430 with it.

## The environment of a handler, made from the environment of the fork

ONE THEOREM, `compute_handler_env_at_fork`
(`SimplifyJoinHandlerJoinSpec.v`), about `compute_handler_env` of
`Join_points.v`.

WHICH CASE (`not_one_inlinable`): EVERY CASE BUT THE ONE INLINABLE USE
OF A CONTINUATION THAT IS NOT RECURSIVE (the section "The environment
of a handler, for one inlinable use"). In this case the compiler
starts from the environment of the fork. WITH NO USE, OR WITH ONE USE,
it makes the environment of the handler by a join of the environments
of the uses. WITH TWO USES OR MORE IT READS THE FLAG OF THE JOIN AT
JOIN POINTS: where the flag reads true it makes the join; where it is
off it makes none, and gives each parameter the unknown type of its
kind and subkind. Where the flag itself is not set, it is off with no
level of optimisation given and at `-Oclassic`, and ON at `-O2`,
`-O3` and `-O4` (`driver/oxcaml_flags.ml` 183 to 189, 207, 253, 274
to 296 and 303).

BY CASES ON THE FLAG. THE STATEMENT HAS NO PREMISE THAT THE FLAG HAS
ONE VALUE. The flag is mutable, and a premise "wherever the function
that reads it returns, it returns `false`" is over every state: it
holds of no compiler in which some state has the flag set. That is the
premise `join_flag_off` of the theorem of the section "The environment
of a handler, where no join is made", which stays, with those words.
Here the call that reads the flag is in its place among the calls of
which something is asked (`flag_asks`): where it returns `true`, the
premises of the join are asked (`join_side`); where it returns
`false`, those of the handler with no join (`no_join_side`). And the
conclusion, for two uses or more, is one or the other. With this
theorem and the one of the section "The environment of a handler, for
one inlinable use", every case of the function has a statement that
ASSUMES NO FIXED VALUE OF THE FLAG (what is asked of the calls on each
side of the flag still constrains what they return).

REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
STATED COVERAGE AND CONDITIONS: it assumes `equation_terms` of
`environments` (coverage and conditions: the input environment, which
fits, with its one variable in its own cache, the name and the type of
the equation, and a faithful reading of the modes of the environment
answered), which fails as specified in its entry (the section "Claims
that do not hold of the compiler"). A reading outside an entry's
coverage and conditions is not classified by that entry; another entry
may still apply.

ON RUNS: reach not shown. A count outside this tree (version 8 of the
table of reach, 27 November 2026, rows `compute_handler_env_join` and
`compute_handler_env_no_join`, which split the calls of this case):
where a join is made, 2516 calls at the default flags, of which 2234
are calls where no premise that a run decides fails (3133 and 2783 at
-O3); where none is made, 386 and 377 (that row is of the statement
with the premise on the flag). The premises about the calls made
inside are not decided there. No run of Simplify on a term is
recorded in which the premises hold together. OUTSIDE, by the premises. WHERE A
JOIN IS MADE OR MAY BE (no use; one use; two uses or more if the flag
reads as set from some state): a use whose arguments have types that
are not aliases, AS THE USE THAT A CALL RECORDS FOR ITS EXCEPTION
CONTINUATION HAS, AND FOR ITS RETURN CONTINUATION WHERE THE RESULT
TYPES OF THE CALLEE ARE NOT KNOWN (the types are the unknown types of
the arity): so a continuation that has such a use IS OUTSIDE. Where
the result types of the callee are known, the use of the return
continuation has alias types, of variables that the environment of the
use has for types only: whether the other premises hold of such a use
was not looked at. A RECURSIVE CONTINUATION IS OUTSIDE, where a join is
made or may be, WHERE ONE OF THE USES GIVEN IS A USE OF A
CONTINUATION WHOSE HANDLER HAS A PARAMETER OF ITS OWN (`uses_fit`,
which is of each use): the function is given the invariant
parameters only, and such a use has also the argument types of the
handler's own parameters (read in the text of the compiler; that
there is such a use is not read: it is of the term). In the tester's
runs at the default flags a use has another number of argument types
than there are parameters on 134 calls of the case of a join and on
4 of the case without, each of them a call for a recursive
continuation. Also outside: a use whose environment has, since the
fork, an equation of a common subexpression that is propagated; a
join of typing environments that returns an analysis, as the n-way
join does. THE MODEL'S JOIN IS THE TEXT OF THE N-WAY JOIN, AND THE
MODEL HAS NO TEXT OF THE BINARY JOIN, the compiler's default: so no
theorem of the model about its own join is about the binary join. THE
RUNS OF THE COUNTS ABOVE MADE THE BINARY JOIN: they had no flag for
the join.
WHERE NO JOIN IS MADE OR MAY BE (two uses or more if the flag reads as
off from some state): where there is a parameter, a machine that is
not of 64 bits. IN EVERY CASE: a parameter whose kind with a subkind
does not read as one of the model (`params_read`, a premise of the
statement itself, on both sides of the flag); an addition of the
constants lifted after the fork after which, on some return of the
call, the typing environment does not read as each environment of the
model that it read as before; extra parameters.

THE JOIN, IN ONE SENTENCE: where a join is made, the typing
environment of the environment of the handler READS AS an environment
of the model that a relation `joined` relates to a source, which the
environment of the fork with the parameters defined reads as, and to
environments that those made for the uses read as. IT DOES NOT SAY
THAT THE ENVIRONMENT OF THE HANDLER IS THE ANSWER OF THE JOIN ITSELF:
the statement shows a reading, and a reading need not tell two
environments apart. THE STATEMENT IS TRUE OF EVERY RELATION `joined`
BETWEEN A SOURCE, THE ENVIRONMENTS OF THE USES AND AN ANSWER, ALSO OF
ONE THAT NOTHING HAS: it says nothing of what a join answers. What a join answers is in the premise `handler_asks`, about
the calls; `joined` is what a statement that uses this one supposes of
the answer.

WHAT IT SAYS. UNDER ALL THE PREMISES OF THE STATEMENT, IF IT RETURNS,
the result says that it is not the case of one inlinable use, it has
the extra parameters and arguments that were given, and the typing
environment of its environment for the handler reads as an
environment `target` of the model of which ONE OF TWO THINGS HOLDS.
NO JOIN: there are two uses or more, and `target` has `handler_made`
(of the section "The environment of a handler, where no join is
made": it keeps the environment of the fork; the names that it knows
are those of that environment and the parameters, and no other; and
it is shown as a target, `target_shown`). A JOIN: there are a source
and an environment for each use, of the model, such that the source
is the environment of the fork with the parameters defined
(`params_defined`, of the section of `DE.define_parameters`), the
environment for each use is made of its application (`use_made`, of
the section "The environment of a use"), and `joined` holds of the
source, those environments and `target`. WHICH OF THE TWO HOLDS IS
NOT SAID.

THE PREMISES that are not groups. The environment of the fork reads
and fits; the parameters read, are distinct, and that environment
knows none of them. `good` gives `use_good`. `not_one_inlinable`: if
there is one use, the continuation is recursive or the getter of the
kind of the use returns `Non_inlinable` wherever it returns.
`no_extra_params`. `handler_asks`: what is asked of the calls. IT IS
NO RECORD OF ONE RUN: wherever the environments of the uses are made
(`use_envs_ask`: use by use, the function of the text that makes the
environment of one use); wherever the call that sets the replay
history then returns; wherever the call that adds the lifted constants
then returns, the typing environment returned reads as every
environment of the model that the one before the call read as (one
way); and, AT THE FLAG (`flag_asks`): of no use and of one use,
`join_side`; of two uses or more, wherever the function that reads the
flag returns, `join_side` if it returns `true` and `no_join_side` if
it returns `false`. `join_side`: `uses_fit` (each use reads as its
application, an environment and arguments: THE TYPE OF EACH ARGUMENT
IS AN ALIAS OF A SIMPLE; and has the premises of the theorem of the
environment of a use, with no replay history); and, wherever the
definition of the parameters returns, the three premises of the
theorem of `join` about its calls (`extra_args_ok`,
`cse_join_nothing`, `join_answers`), the last with `joined` of every
source and every environments that those of the calls read as.
`no_join_side`: if there is a parameter, the width of the machine is
the 64-bit one; and the calls for the parameters are asked
`unknown_types_asks`. It does not say that a call returns. SO, OF TWO
USES OR MORE: under an interpretation of the declared names in which
the flag reads as set from one state and as off from another, BOTH
SIDES ARE ASKED, whatever the flag is in a run that is looked at. NO
PROGRAM OF THE COMPILER IS WRITTEN IN THE STATEMENT: the list function
through which the text makes the environments of the uses is not
named.

THE NEW GROUP (`SimplifyJoinHandlerJoinContractsSpec.v`),
`timed_calls`, one field, ASSUMED, with the lines that were read:
`Profile.record_call` returns only what its function returns. TESTED
ON INPUTS BUILT BY HAND (three functions, the argument `accumulate`
absent, true and false: the same outcome as the function alone in 9
of 9, the function called once; one control differs; only the branch
with no timer was exercised); not a run of Simplify on a term.

WHAT IT RESTS ON. The theorems of `DE.define_parameters`, of the
environment of a use, of `join` and of the parameters at the unknown
types of their subkinds, and their groups; two lemmas of the proof of
the theorem of the handler where no join is made; the groups
`handler_texts` and `maps`; the new group.
WHAT THE TARGET PRINTS UNDER `Axioms:` for the theorem: 208
names, each a name that Simplify's Rocq text declares and does not
define. No name of the model and no name of this folder is in the
list.

WHAT IT DOES NOT SAY: that the function returns; which of the two
things holds; what a join of typing environments answers; anything of
a use whose arguments have types that are not aliases, where a join is
made; anything of the other fields of the downwards environment, so
not whether it is marked cold; anything of the field `escapes` of the
result; what the caller does with the result.

THE COUNT. This unit adds one theorem to what the target prints. The
target printed 430 before it and prints 431 with it.

## The forms of the statements on expressions

`SimplifyExprFormsSpec.v` HAS NO THEOREM. It fixes the form of a
statement about Simplify's functions on expressions, shared by the
statement of `simplify_expr` and `rebuild_expr` (the top) and by the
statement of each constructor, on each way (`down_step`, `up_step`). The
way down (`down`) tells the term after it three things: the exits of the
term at every property that is `good` seen from outer places (the
model's `exits_shown_all`: the rules of the handler of a `Let_cont` ask
the exits of its body in that form); that the environment of each new
use keeps the environment given (`uses_know`: the model's
`typing_env_kept`, and every simple that may occur in terms under the
environment given may occur in terms under it); and that a relation
`kept` holds between the accumulator given and the one handed on.
`kept` is an argument: a statement of one constructor holds for every
`kept` under premises on it (`kept_refl`, `kept_trans`, `kept_by` of
each call on the accumulator), because the way down of a `Let_cont`
reads that accumulator and not only its uses. The way up (`up`) has
the form of the landed theorems of the way up, with a property
`acc_ok` of an upwards accumulator more: it is asked of the
accumulator given, and what comes after the rebuilding is asked only
of accumulators that have it. Of the accumulator that a rebuilding
hands on, the form says three things only (the upwards environment and
the creation accumulator of the one given, and the free names); a step
that read more of it would have to ask that of every accumulator with
those three things, which do not give the other properties that such a
step may need, and such a premise may be false of some accumulators
that have them. `acc_ok` is an argument: a statement of one
constructor holds for every `acc_ok` that the calls by which it makes
the accumulator handed on keep, and the top chooses it. At
`acc_always`, which holds of every accumulator, the form is that of
before. The file also defines the
data of a term by its constructor (`term_data`, built from the data of
the units in work, an argument), the variants of a term (the model's
alpha-equivalence), and the reading of the uses is an argument (the
landed `uses_read` reads only uses whose types are aliases of simples).
ONE NEW CLAIM, ASSUMED: the eliminator of a simplified expression runs
its function on the parts that `se_parts` reads (tested outside this
tree, on 8 terms built by hand). NOT COVERED by the forms:
`Let_set_of_closures` and `Let_static` (their data is False).

THE COUNT. This commit adds no theorem to what the target prints. The
target prints 559, as before.

## The model's statements about a primitive, said of its run

FORTY THEOREMS ABOUT THE MODEL ALONE, in nine pairs of files:
twenty-nine in six pairs by the owner of the model's
`simplify/FlambdaSimplifyPrimitivesSpec.v`, and eleven in three pairs by
the owner of the model's `heap/FlambdaHeapSpec.v`.
They name the model and each other, and no file of Simplify in Rocq.
THEOREMS OF THIS FOLDER ABOUT SIMPLIFY USE THEM, in the proofs that
follow Simplify through a `Let`. `SimplifyBindingProofs.v`,
`SimplifyIntArithTaggedBindsProofs.v`,
`SimplifyIntCompTaggedBindsProofs.v`,
`SimplifyPhysEqualBindsProofs.v`,
`SimplifyPrimitiveBinaryBindsProofs.v` and
`SimplifyUnaryBindsProofs.v` apply theorems of
`FlambdaModelPrimitiveRunsProofs.v`.
`SimplifyIntArithTaggedBindsProofs.v`,
`SimplifyIntCompTaggedBindsProofs.v`, `SimplifyPhysEqualBindsProofs.v`
and `SimplifyUnaryBindsProofs.v` apply theorems of
`FlambdaModelResultTypesFitProofs.v` too;
`SimplifyIntArithTaggedBindsProofs.v` and `SimplifyUnaryBindsProofs.v`
apply `argument_typed_fits` of `FlambdaModelArgumentFitsProofs.v`;
`SimplifyIntArithTaggedBindsProofs.v` applies
`argument_typed_may_occur` of `FlambdaModelArgumentInTermsProofs.v`;
`SimplifyPrimitiveBinaryBindsProofs.v` applies
`kind_mismatch_never_runs` of `FlambdaModelKindMismatchRunsProofs.v`;
and `SimplifyUnaryBindsProofs.v` applies `get_tag_of_immediate_runs`
of `FlambdaModelUnaryPrimitiveRunsProofs.v`. The statement of
`SimplifyBindingSpec.v` is written with `runs_typed` of
`FlambdaModelPrimitiveRunsSpec.v`. They move to the
model later.

WHY. The model's statements about a primitive of which Simplify knows
the result are about the `Let` that binds it: the `Let` is refined by
the `Let` of a constant, or it is equivalent to Invalid. A proof that
follows a run of the machine asks the same facts of the run of the
defining expression. The proofs of the model have those facts on their
way, without a name. Here they have names.

THE FORMS (`FlambdaModelPrimitiveRunsSpec.v`: four definitions, to be
reviewed). Each of the first three is said of every state that
satisfies the environment strictly, on every heap and with every read
record. `never_runs`: the defining expression has no value. `runs_as`:
where it runs, another defining expression runs to the same value, the
same heap and the same record. `runs_typed`: every value that a run of
it gives satisfies a type, under the variables of the machine. None
has a premise on the kind of the value. `argument_typed` is the type
of an argument as Simplify has it where it simplifies a primitive.
Simplify simplifies the arguments first, so the primitive that it then
looks at has the canonical elements for arguments, with the types that
the environment answered for the arguments of the term. So
`argument_typed` says of an argument and a type: the type is the one
that the environment answers for the argument (the model's
`argument_type`), or for a `Simple` of which the argument is the
canonical element.

THE SEVENTEEN THEOREMS OF THAT FILE. `runs_as_simple`: to run as a
`Simple` is to have its value and to leave the heap and the record as
they came. `never_runs_let`, `runs_as_let`: the statements about the
`Let` follow (it is equivalent to Invalid; it is refined by the `Let`
of the other). `type_satisfied_in_valuation`: a type whose variables may
occur in terms says the same of a value under the variables of the
machine and under a valuation that agrees with them, with the variable
of the `Let` bound. Four about `argument_typed`: the two ways to have
it, such a type is well formed, and the value of the argument has it.
Then the conclusions of the model's statements, each with the premises
of the statement about the `Let` that it stands beside and with
`argument_typed` in the place of `argument_type`.
`prim_canonical_runs`: a primitive at the canonical elements of its
arguments runs as the primitive runs (an equality of the two runs).
The arithmetic of two tagged immediates, over the numbers that the two
arguments may be. `int_arith_tagged_runs` has four conclusions, each
under its own condition on every result that the two arguments may
give: no result but one number, it runs as that constant; no result
but its second argument, or but its first, it runs as that argument;
no result, it has no value. `int_arith_tagged_prim_runs` has four
more, likewise: no result but the negation of an argument, it runs as
that negation; no result but the complement of an argument, it runs as
that complement. NO STATEMENT SAYS THAT ONE OF THESE CONDITIONS HOLDS.
`int_arith_tagged_these_runs`: for a list that has every result, every
value has the type of the tagged immediates of the list.
`int_arith_tagged_any_runs`, with no condition: every value is a
tagged immediate, whatever the arguments. Their comparison, each
statement under its own condition: `int_comp_tagged_none_runs` (no
pair of numbers that the two arguments may be: no value),
`int_comp_tagged_one_runs` (one result on every pair: it runs as that
naked immediate) and `int_comp_tagged_these_runs` (for a list that has
the result of every pair: every value has the type of the naked
immediates of the list). `phys_equal_runs`: where the model's prover
proves a boolean of the types of the two arguments, `Phys_eq` runs as
that boolean and `Phys_neq` as the other.

THE TYPES OF THE RESULTS FIT (`FlambdaModelResultTypesFitSpec.v`, two
theorems). The model's statements about the meet ask, of a type that
is given to a name, that it fits the environment (`type_fits`).
`result_types_fit`: the tagged immediates of a list, the naked
immediates of a list and the type of every tagged immediate fit every
environment. `this_const_fits`: so does the alias type of a constant.

THE ARGUMENT AND THE KIND OF ITS TYPE (`FlambdaModelArgumentFitsSpec.v`,
three theorems). `argument_typed_fits`: in an environment that fits
(`typing_env_fits`, what the model's statements about the meet ask of
an environment), an argument so typed is of the kind of its type, its
type fits the environment, and so does the alias type of the argument
itself at that kind. `argument_typed_kinded` is the same from what is
needed of that: the environment passes the model's test of
well-formedness, and its aliases are kinded (`aliases_kinded`: two
`Simple`s that the aliases make equal are of one kind).
`typing_env_fits_kinded`: an environment that fits has both. THE TEST
OF WELL-FORMEDNESS ALONE DOES NOT GIVE THE THREE FACTS: it asks nothing
of the kinds of two `Simple`s that the aliases make equal. The model
does not claim that the environments of the compiler have
`aliases_kinded`.

THE ARGUMENT MAY OCCUR IN TERMS (`FlambdaModelArgumentInTermsSpec.v`,
five theorems). The model's `argument_type` says that the argument of
the term may occur in terms. It does not say so of its canonical
element, which is the argument that Simplify looks at.
`canonical_may_occur`: IN A WELL-FORMED ENVIRONMENT, the canonical
element that the environment answers at the normal name mode for a
`Simple` that may occur in terms may occur in terms.
`argument_typed_may_occur`: so, in a well-formed environment, an
argument so typed may occur in terms; `argument_typed_fits_may_occur`
is the same of an environment that fits. WITH NO PREMISE ON THE
ENVIRONMENT: `argument_typed_type_in_scope` (every free variable of
the type of an argument so typed may occur in terms; it is the model's
`argument_type_in_scope` for `argument_typed`) and
`argument_typed_alias_in_scope` (so may every free variable of the
alias type of the argument at any kind). The model's statements about
the type of the variable of a `Let` ask that scope. WHAT THE FIVE
CONCLUDE is that a `Simple` is bound at the normal name mode, or that
a variable is in scope. None says that a valuation exists, none says
that two kinds agree, and the scope of the alias type at any kind does
not say that the alias type fits the environment at that kind (the
paragraph before says at which kind it fits). The proof uses the
well-formedness only where the canonical element is a symbol.

A MISMATCH OF KINDS (`FlambdaModelKindMismatchRunsSpec.v`, one
theorem). `kind_mismatch_never_runs`: a primitive that is not one of
the heap, whose arguments so typed are not of the kinds that the
primitive takes, or not as many as it takes, has no value
(`never_runs`). It is the model's statement about the `Let` of such a
primitive, said of the run. OF A PRIMITIVE OF REGIONS IT IS TRUE AND
SAYS NOTHING OF SIMPLIFY: the model's test of the kinds answers no of
each of them whatever it is given, and the model's machine gives none
of them a value.

GET_TAG OF A TAGGED IMMEDIATE (`FlambdaModelUnaryPrimitiveRunsSpec.v`,
one theorem). `get_tag_of_immediate_runs`: where the model's prover
`prove_is_int` proves, of the type of an argument so typed, that every
value of it is a tagged immediate, `Get_tag` of the argument has no
value (`never_runs`). It is the model's
`let_get_tag_of_immediate_statement`, said of the run and with
`argument_typed` in the place of `argument_type`. On a heap `Get_tag`
has a value on a location whose cell is a block; the premise leaves
that case out, because no value of a type of which the prover proves
an answer is a location. It rests on two decisions of the model: the
states satisfy the environment strictly (D26), and `Get_tag` has no
value on a tagged immediate (D5). It does not say that Simplify asks
the prover, nor of which type, and it says nothing of the other
answers of the prover.

THE LOAD OF A FIELD OF A BLOCK (`FlambdaModelBlockLoadRunsSpec.v`, five
theorems, by the owner of the model's heap). `load_of_constant_no_value`:
a `Block_load` whose argument is a constant has no value, in every
state of the machine and on every heap, whatever its access kind, its
field and its mark: a constant is no block, no symbol and no location,
and those are the three things that a load reads.
`load_of_constant_never_runs` is the same in the form
`never_runs`; it asks nothing of the environment. Simplify answers
Invalid for a load marked `Mutable` of a constant
(`simplify_mutable_block_load`); for a load with another mark its
dispatcher calls another function, which the theorem of the
dispatcher of the unary primitives does not cover (its reason:
through the meet), and nothing of that way is said here.
`block_load_runs_typed`: every value of a `Block_load` has the unknown
type of the kind of the values. IT SAYS THE KIND AND NOTHING MORE:
there is no general law here of which value a load marked `Mutable`
reads from a location (the laws of the model's `heap/FlambdaHeapSpec.v`
say that); the witness shows one such read. `unknown_fits`: the
unknown type of a kind fits every environment. `block_load_witnesses`:
two closed runs, so that the first theorem is seen to be about the
argument: from a constant the load has no value, and from a variable
bound to a location of a mutable block it has the value of the field.

THE STORE TO A FIELD OF A BLOCK (`FlambdaModelBlockSetRunsSpec.v`,
three theorems, by the same owner). `block_set_value`: every value
that a run of a `Block_set` gives is the unit constant, the tagged
immediate 0. `block_set_runs_typed`: so it has the type of that one
constant, which is the type that Simplify gives the variable of a
store (`simplify_block_set`, by `create_unit`). `block_set_witness`:
one closed run of a store, with the heap after. THE FIRST TWO SAY
NOTHING OF THE HEAP AFTER A STORE, NOR THAT A STORE RUNS: there is no
general law of either, and the witness shows one store. A store has no
value on anything but a location whose cell is a block made
`Mutable`.

OF THE EIGHT, NOTHING IS ASSUMED: `Print Assumptions` answers "Closed
under the global context" of each. No decision of the model is about a
load from a constant: that it has no value is how the machine is
defined. WHICH THEOREMS ABOUT SIMPLIFY USE THEM (the section "The load
and the store of a field of a block, for the `Let`").
`simplify_mutable_load_binds` uses three theorems of
`FlambdaModelBlockLoadRunsProofs.v`: `load_of_constant_never_runs`
where the argument is a constant, and `block_load_runs_typed` and
`unknown_fits` where it is not. `simplify_block_set_binds` uses one of
`FlambdaModelBlockSetRunsProofs.v`, `block_set_runs_typed`. The
readings of a load and of a store in
`SimplifyBlockAccessContractsSpec.v` are written with the definitions
`block_load` and `block_set` of the two Spec files, and the two closed
instances of `SimplifyBlockAccessWitnessSpec.v` with those and with
`any_value_field`, `one_cell_heap` and `cell_with_field`. NO PROOF OF
A THEOREM ABOUT SIMPLIFY APPLIES THE OTHER FOUR DIRECTLY. Two of them
are applied in the proofs of the two files themselves, so the
theorems about Simplify rest on them: `load_of_constant_no_value` in
the proof of `load_of_constant_never_runs`, and `block_set_value` in
the proof of `block_set_runs_typed`. The two witnesses,
`block_load_witnesses` and `block_set_witness`, are applied in no
proof. The eight move to the model later, beside
`heap/FlambdaHeapSpec.v`.

THE LOAD OF AN IMMUTABLE FIELD OF A BLOCK OF VALUES
(`FlambdaModelImmutableLoadRunsSpec.v`, three theorems, by the owner
of the model's heap). `load_known`: where the model's prover
`Provers.meet_block_field_simple` answers a simple of the type of
the argument, the load runs as the simple, the simple may occur in
terms, and every value of the load has the alias type of the simple.
No premise on the block: where the prover answers, no value of the
type is a location. `load_has_shape` IS OF ONE STATE, and no typing
environment is in it: a load that has run from a state in which the
argument holds a block of values that is no location
(`holds_a_block_of_values`) leaves the heap and the record as they
came, and the value of the argument has the type of the shape
(`load_shape`) under every valuation in which the variable holds the
value loaded. `load_shape_no_names`: the shape names nothing in a
relation. WHY THE PREMISE ON THE BLOCK: the model's load tests the
kind of the one field that it loads, and a load marked `Immutable`
or `Immutable_unique` has a value on a location whose cell was made
`Immutable_unique`; the type of the shape holds of neither. NOT
SAID: of which environments every state holds such a block. The
unknown type of the kind of the values holds of a location and of a
block of any shape: THAT TYPE ALONE shuts neither out (an
environment may say more of the argument than its type: an alias of
it fixes its value). Not said either: that a load has a
value; anything of a load from a location. OF THE THREE, NOTHING IS
ASSUMED: `Print Assumptions` answers "Closed under the global
context" of each. NO THEOREM ABOUT SIMPLIFY USES THEM YET. They are
of what Simplify's function for a `Block_load` marked `Immutable` or
`Immutable_unique` does with the prover and with the shape; no
statement about that function is in this folder.

WHAT IT RESTS ON. Nothing is assumed: of each of the twenty-nine,
`Print Assumptions` answers "Closed under the global context". The
decisions of the model that the statements beside them rest on: the
states satisfy the environment strictly (D26); the types asked about
and the types of the environment are well formed (D32); the width of
the tagged immediates is that of a 64-bit target (D17); a division by
zero has no value (D14); a mismatch of kinds is undefined where it is
executed (D10). The proofs use the model's proofs and two files of
this folder by the same owner,
`FlambdaModelIntArithOtherPrimitiveProofs.v` and
`FlambdaModelIntCompPossibleProofs.v`. Some of them follow a proof of
the model: PROVENANCE.md names each.

WHAT IT DOES NOT SAY: that Simplify makes these rewrites, and on which
inputs; the environment after the `Let`; the kind of the value of a
primitive; the other rewrites of the unary primitives. Not that the
environments of the compiler are well formed, fit, or have
`aliases_kinded`. Not that Simplify answers Invalid on a mismatch of
kinds: where the compiler's checks of kinds are on, it stops with a
fatal error. Not that the kinds of the model are those of the
compiler's test.

THE COUNT. The files of this section add forty theorems to what
the target prints. Of the twenty-nine by the owner of the model's
statements, twenty-eight came together: seventeen of
`FlambdaModelPrimitiveRunsProofs.v`, two of
`FlambdaModelResultTypesFitProofs.v`, three of
`FlambdaModelArgumentFitsProofs.v`, one of
`FlambdaModelKindMismatchRunsProofs.v` and five of
`FlambdaModelArgumentInTermsProofs.v`. The target printed 224 before
them and prints 252 with them. One came after, of
`FlambdaModelUnaryPrimitiveRunsProofs.v`: the target printed 253
before it and prints 254 with it. Eight more are by the owner of the
model's heap: five of `FlambdaModelBlockLoadRunsProofs.v` and three of
`FlambdaModelBlockSetRunsProofs.v`. The target printed 363 before them
and prints 371 with them. Three more are by the same owner, of
`FlambdaModelImmutableLoadRunsProofs.v`. The target printed 560 before
them and prints 563 with them.

## Closed instances of the model's statements about a primitive

CLOSED INSTANCES (`FlambdaModelPrimitivesInstances.v`, and
`FlambdaModelUnsignedCompareInstance.v` for one statement). THE ONE
ENVIRONMENT OF THE INSTANCES IS AN EXAMPLE OF THE MODEL AND NOT AN
ENVIRONMENT OF THE COMPILER: it is `example_env` of the model's
`types/env/FlambdaTypingEnvExamplesSpec.v`, in which `p` is known to be
the tagged immediate 7 or 8, `x` and `y` are aliases of `p` and `c` is a
closure, with the machine in which `p` holds 7. That meets may be made
in it and that the machine satisfies it strictly is `example_env_fits`
(the section "An environment with aliases in which meets may be made").
The two files are by the owner of the model's typing environment. They
name the model and files of this folder that name the model only, and no
file of Simplify in Rocq. THEY HAVE NO THEOREM: 65 lemmas in the first
and one in the second.

WHAT THEY PROVE. Eleven pairs of this folder that name the model only
have 39 theorems about a primitive of tagged immediates, about the type
of an argument and about a run: the pairs of
`FlambdaModelIntArithOtherPrimitiveSpec.v`,
`FlambdaModelIntArithTheseTypedSpec.v`, `FlambdaModelIsIntProvedSpec.v`,
`FlambdaModelIntCompPossibleSpec.v`,
`FlambdaModelUnsignedCompareSpec.v`, `FlambdaModelPrimitiveRunsSpec.v`,
`FlambdaModelKindMismatchRunsSpec.v`,
`FlambdaModelUnaryPrimitiveRunsSpec.v`,
`FlambdaModelArgumentFitsSpec.v`, `FlambdaModelArgumentInTermsSpec.v`
and `FlambdaModelResultTypesFitSpec.v`. Of the 39, 33 have a premise.
FOR EACH OF THE 33 there is a lemma, named after the theorem with
`_instance`, whose statement is the conclusion of the theorem at
arguments written out and whose proof applies the theorem to proofs of
ALL ITS PREMISES; so the premises of each can hold together. THE LEMMA
OF `unsigned_compare_by_signs` IS IN THE SECOND FILE AND THE 32 OTHERS
ARE IN THE FIRST: the second file is in this folder because it imports
the pair of `FlambdaModelUnsignedCompareSpec.v`, whose Spec file is a
mixed file with a question open at its head; the first file imports that
pair no more: it names the model and pairs of the folder that name the
model only. No such lemma has a premise of its own. An argument on which
no premise of the theorem bears is left general: the variable, the kind
and the body of a `Let`; in one lemma the primitive, the heap and the
record; in one lemma two values. The arguments written out in the first
file: `x`, whose type has the two numbers 7 and 8; `x` and `y`, which
are not canonical; the closure `c`, which may be no tagged immediate;
and constants. The provers answer of them by computation. So `x` times
zero runs as zero, one times `x` runs as `x`, `x` divided by zero has no
value, minus one times `x` runs as the negation of `x`, `x` less than
100 runs as 1, a comparison of `c` has no value, `Is_int` of `x` is 1,
`Get_tag` of `x` has no value, and `x` and `p` are physically equal. The
lemma of the second file is of two numbers and of no environment: the
unsigned comparison of minus one and one is 1. The six other theorems
have no premise (`int_arith_prim_identities`, `int_comp_values`,
`result_types_fit`, `this_const_fits`, `int_arith_tagged_any_runs`, and
`runs_as_simple`, an equivalence). Two more lemmas say what three of the
conclusions give of the machine: `x` times one runs to 7, as `x` does;
`x` divided by zero and `Get_tag` of `x` have no value.

WHAT THEY DO NOT SHOW. That the compiler reaches the arguments of an
instance: the environment is the model's example. That a premise is
needed. Anything of other arguments than those written out. Nothing in
the two files is about Simplify.

THE COUNT. This commit adds no theorem to what the target prints. The
target prints 517, as before.

## The aliases of a `Simple`, in the model

TWO DEFINITIONS AND THREE THEOREMS ABOUT THE MODEL ALONE, in one pair
of files by the owner of the model's typing environment
(`types/env/FlambdaTypingEnv.v`): the model's `aliases_of_simple`,
what its set has, and that, at the normal name mode and in every state
that satisfies the environment, every `Simple` of the set has the
value of the `Simple` asked about, WHERE THAT `Simple`, IF IT IS A
VARIABLE, MAY OCCUR IN TERMS; the premise is needed because a state
satisfies the environment through a valuation that agrees with the
machine only on the variables that may occur in terms, so that the
machine may bind another variable to any value, or not bind it. They
name the model, and no file of Simplify in Rocq. NO THEOREM OF THIS
FOLDER ABOUT SIMPLIFY USES THEM YET: they are here for the way up of a
`Switch` whose arms all go to one continuation, where Simplify looks
for a `Simple` that is an alias of the argument of every arm. They
are in this folder; the first is a mixed file, with a question open
at its head.

THE DEFINITIONS (`FlambdaModelAliasesOfSimpleSpec.v`, to be reviewed).
`aliases_of_simple` is the compiler's `Typing_env.aliases_of_simple`,
which the model did not have: the set that `Aliases.get_aliases`
answers for a `Simple`, without the aliases whose name mode in the
environment is not at least the one asked for.
`alias_name_mode_at_least` is its test on one alias. It has no answer
where the compiler stops with a fatal error: the alias is a variable
that the environment does not bind. THE FILE IS MIXED: the two
definitions write out that function of the compiler
(`middle_end/flambda2/types/env/typing_env.ml`, lines 1034 to 1043),
and a `CR mshinwell` under its head asks which notice it should carry.

THE THEOREMS. `aliases_of_simple_has`: the set has the aliases of the
`Simple` that pass the test, and no other `Simple`.
`aliases_of_simple_in_scope`: at the normal name mode, a variable of
the set may occur in terms. `aliases_of_simple_same_value`: at the
normal name mode, where the `Simple` asked about is a symbol, a
constant, or a variable that may occur in terms, every `Simple` of the
set has the value of the `Simple` asked about, in every state that
satisfies the environment (`env_satisfies`, and so in every state that
satisfies it strictly).

WITHOUT THE PREMISE the third theorem would say that no state
satisfies an environment in which a variable that may not occur in
terms has an alias at the normal name mode. The premise asks nothing
of a symbol or of a constant.

WHAT THEY DO NOT SAY. That the `Simple` asked about is in the set;
that a symbol of the set is defined; what Simplify does with an
argument that is a constant that is poison, for which its
`find_all_aliases` does not call the function (the definitions and
the theorems make no exception of such a constant: aliases are exact,
poison included); which `Simple` of the set Simplify takes; anything
of the intersection of the sets of several environments. They do not
say that Simplify calls the function, nor with which arguments.

THE COUNT. This commit adds three theorems to what the target prints.
The target printed 269 before them and prints 272 with them.

## An environment with aliases in which meets may be made

ONE THEOREM ABOUT THE MODEL ALONE, in one pair of files by the owner
of the model's typing environment (`types/env/FlambdaTypingEnv.v`).
Theorems of this folder have `typing_env_fits` among their premises
(`SimplifyBindingSpec.v`, `SimplifySwitchSpec.v`,
`SimplifyApplyContSpec.v` and others), and `SimplifyBindingSpec.v`
speaks of the runs that start under the environment (`starts` of
`FlambdaModelExitsSpec.v`: a valuation satisfies the environment
strictly). The closed environments that the model names and proves
`typing_env_fits` of have no alias between two names.
`example_env_fits` IS A WITNESS THAT TWO PREMISES HOLD TOGETHER OF ONE
ENVIRONMENT WITH ALIASES: `typing_env_fits`, and strict satisfaction
by a machine (`env_satisfies_strictly`, which gives `env_satisfies`).
IT IS NOT A WITNESS OF ALL THE PREMISES OF A THEOREM: each theorem of
this folder that has these two has other premises, and nothing here
says that the others hold with these two, or that the theorem has an
instance.

THE ENVIRONMENT IS AN EXAMPLE OF THE MODEL, PATTERNED ON A SITUATION
OF SIMPLIFY, and not an environment that the compiler has built. It is
the model's `example_env` (`types/env/FlambdaTypingEnvExamplesSpec.v`),
a term of Rocq made by applying the functions of the model's typing
environment. The head of that file of the model says that they are
called as the compiler calls its own for a small term; that is the
model's reading of the source of the compiler, it is not proved, and
nothing here compares the example with an environment of a run of the
compiler. In the example `p` is the tagged immediate 7 or 8, `x` and
`y` are aliases of `p`, and `c` is a closure whose value slot holds
`p`. The theorem says: the example is built; meets may be made in it;
it is not bottom; the machine where `p` holds 7 satisfies it strictly;
`p` has the type of the tagged immediates 7 and 8; `x` and `y` have
the alias type of `p` and the aliases know each to be equal to `p`.

THE MACHINE IS A VALUATION, AND NOTHING RUNS. It is the list of the
values that the four variables hold, written out; no term is stepped
to reach it. The static environment is the empty one
(`empty_static_env`): the code `f` of the closure is not bound in it.

It names the model, and no file of Simplify in Rocq. IN THE COMMIT
THAT ADDS THE PAIR NO OTHER FILE OF THIS FOLDER IMPORTS IT, so no
theorem about Simplify uses it there.

WHAT IT DOES NOT SAY. Anything of an environment that the compiler
builds: `example_env` is built by the functions of the model. The
model does not claim that every environment of Simplify has the five
conditions of `typing_env_fits`; a run of the compiler is what can
tell. The environment of the witness has no symbol, no constant among
its aliases, one scope, and no name of a kind other than that of
values.

THE COUNT. This commit adds one theorem to what the target prints. The
target printed 350 before it and prints 351 with it.

## A variant of a term, in the model

THREE THEOREMS ABOUT THE MODEL ALONE, in one pair of files by the
owner of the model's statements for these proofs. Simplify opens a
binder at a fresh name (the variable of a `Let`, the parameters of a
handler), so what is shown of its run is shown of the term with those
names, and not of the term that it was given. ONCE THE TERM WITH
THOSE NAMES IS SHOWN TO BE `alpha_equivalent` TO THE TERM GIVEN
(`nominal/FlambdaAlphaSpec.v`), WHICH THESE FILES DO NOT DO, it is a
variant of it. The model says that such terms are equivalent under
all environments and have their code closed together. These three
theorems are what was lacking to carry a conclusion from a variant to
the term that was given. They name the model, and no file of Simplify
in Rocq. NO THEOREM OF THIS FOLDER USES THEM YET: they are for the
statement about a whole unit.

THE THEOREMS. `alpha_numbers_in_range`: two terms that are
`alpha_equivalent` have their numbers in range together
(`numbers_in_range`); the model had it of a term and its renaming.
`refines_from_variant`: in every state, a term that refines a variant
of the source refines the source. `unit_refines_from_variant`: the
same of two units, each run on its own from the same imports
(`unit_refines`).

WHAT THEY DO NOT SAY. That a term which Simplify builds at fresh
names IS `alpha_equivalent` to the term that it was given: that is
for the proofs about Simplify, by the rules of the relation. The six
rules that rename a bound name each ask that the code of the term
renamed is closed and that the renaming fixes its other free names;
the rule of code asks only that the code is closed; the four rules
that make it an equivalence under contexts ask neither. Nothing is
said of a variant of the term that refines. Nothing is said of the
static environment at an exit, which the refinement of the model does
not compare.

THE COUNT. This commit adds three theorems to what the target prints.
The target printed 356 before them and prints 359 with them.

## Steps of the model's typing environment that keep `typing_env_fits`

FOUR THEOREMS ABOUT THE MODEL ALONE, in one pair of files by the owner
of the model's typing environment (`types/env/FlambdaTypingEnv.v`).
`typing_env_fits` (the model's `types/meet/FlambdaMeetSpec.v`) is a
premise of the model's statements about meets, and theorems of this
folder take it as a premise too. The model shows that four steps by
which an environment grows keep it, but in three other forms: of the
functions of `Meet_env`, as lemmas of a Proofs file, and with a
premise that two other theorems give. These four theorems say the
four of `Typing_env` and of `Flambda2_types`, with the model's
premises and no other. They name the model, and no file of Simplify
in Rocq. IN THE COMMIT THAT ADDS THE PAIR NO OTHER FILE OF THIS
FOLDER IMPORTS IT, so no theorem about Simplify uses the four there.

THE THEOREMS. `defined_variable_fits`: a variable that is not bound is
defined. `replaced_equation_fits`: a name is given a type by
`Typing_env.replace_equation`. `added_alias_fits`: two `Simple`s are
made equal by `Typing_env.add_alias`, where it answers
`Some (Ok result)`. `model_add_equation_kept`: a name is given a type
by a meet, `Flambda2_types.add_equation`, made with the model's join
and the choices `repaired_choices`, where the meet answers `Some` of
an environment; it concludes `typing_env_kept`, whose first part is
that the environment answered fits. EACH HOLDS UNDER ALL THE PREMISES
OF ITS STATEMENT. The first premise of each is that the environment
given fits. The third and the fourth are conditional on what the
function answers: neither says that `add_alias` or the meet answers,
and neither is a statement that they end.

WHAT THE PREMISES EXCLUDE. Of the second: a type that is obviously
unknown or obviously bottom, and AN ALIAS TYPE GIVEN TO A CANONICAL
NAME. A variable that has just been defined is canonical, so the
second theorem does not give it an alias type: the variable and the
`Simple` are made equal by the step of the third, and the name that
this step demotes is then given the alias type. Of the third: a
`Simple` that has been demoted, and two `Simple`s of two kinds. Of
the fourth: THE CHOICES OF THE COMPILER (`compiler_choices` of the
model's `types/meet/FlambdaMeet.v`), which differ from
`repaired_choices` in their three fields; the model states nothing as
kept for them.

WHAT THEY DO NOT SAY. That an environment which the compiler makes is
one that these steps make. That a type which is given fits, and that
the first environment fits. Anything about values. THEY DO NOT GIVE
the field `definition_kept` or the premise `binding_keeps` of
`SimplifyBindingSpec.v`: those are of what the text of Simplify in
Rocq calls, and these four are of the functions of the model, the
fourth at the model's join and the repaired choices only.

THE COUNT. This commit adds four theorems to what the target prints.
The target printed 359 before them and prints 363 with them.

## The environment of a use with declared parameters

THREE THEOREMS ABOUT THE MODEL ALONE, in one pair of files by the owner
of the model's typing environment (`types/env/FlambdaTypingEnv.v`),
with a file of closed instances. They name the model, and no file of
Simplify in Rocq. The environment that they speak of is made from one
that is given: parameters are defined
(`Typing_env.add_definitions_of_params`), and each is then given a
type (`Typing_env.replace_equation`, the first parameter first:
`with_equations` of the Spec file). IN THE COMMIT THAT ADDS THE PAIR NO
OTHER FILE OF THIS FOLDER IMPORTS IT, so no theorem about Simplify
uses the three there.

THE THEOREMS. `declared_kept`: the parameters are defined.
`equation_kept`: one variable is given a type. `use_env_kept`: the two
together. Each concludes `typing_env_kept` (the model's
`types/meet/FlambdaMeetKeepsSpec.v`: the second environment fits, and
what fitted the first, was of a kind in it or was bound in it is so in
the second) and `simples_in_terms_kept`: every `Simple` that may occur
in terms under the first environment may occur in terms under the
second, which `typing_env_kept` does not say. EACH HOLDS UNDER ALL THE
PREMISES OF ITS STATEMENT. The first premise of each is that the
environment given fits.

THE UNKNOWN TYPE. `replaced_equation_fits` of
`FlambdaModelFitsKeptSpec.v` excludes a type that is obviously
unknown. `equation_kept` admits one where no level before the current
one has an equation on the variable (`no_earlier_equation`).
`declared_kept` concludes that of each parameter, and `equation_kept`
concludes that an equation keeps it of every variable; so
`use_env_kept` has no premise of it, and a parameter may be given the
unknown type of its kind. THAT PREMISE IS NEEDED: the lemma
`drop_needs_the_last_premise` of the file of instances has a closed
environment, with an equation on a variable in an earlier level, of
which every other premise of `equation_kept` holds for the unknown
type and of which the environment with the equation does not fit.

WHAT THE PREMISES EXCLUDE. A parameter that the environment binds
already, and two parameters that are one variable. A type that is
obviously bottom. AN ALIAS TYPE FOR A PARAMETER: `use_env_kept` asks
that no type is an alias, and a parameter that has just been defined
is canonical. A type that does not fit the environment given, and a
type of another kind than its parameter.

WHAT THEY DO NOT SAY. That an environment which the compiler makes
for a use is this one. That the types which the compiler gives the
parameters fit, are of the kinds of the parameters, are no aliases
and are not obviously bottom. Anything about values: what a state
satisfies after these steps is not said.

THE INSTANCES (`FlambdaModelParamsKeptInstances.v`; lemmas, which the
target does not print). The environment that knows nothing, two
parameters of the kind of values, and the types `unknown Value` and
`any_tagged_immediate`: every premise of the three theorems holds,
one type is obviously unknown, and what the environment of the use
has for the two parameters is computed.

A NAME. The model's `types/join/FlambdaJoinUsesProofs.v` defines
`with_equations` too, and it is another thing, a relation of two
environments. The Proofs file and the file of instances require that
file without importing it.

THE COUNT. This commit adds three theorems to what the target prints.
The target printed 537 before them and prints 540 with them.

## Tests of two conditions of `typing_env_fits`

ELEVEN THEOREMS ABOUT THE MODEL ALONE, in one pair of files by the
owner of the model's typing environment
(`types/env/FlambdaTypingEnv.v`). `typing_env_fits` (the model's
`types/meet/FlambdaMeetSpec.v`) is a premise of the model's
statements about meets, and theorems of this folder take it as a
premise too. The model has a test of the types of an environment,
`types_fit_b` (`simplify/FlambdaSimplifyPruningSpec.v`), which gives
`typing_env_fits` with the invariant of typing environments and
`aliases_kinded`. One part of the invariant,
`typing_env_well_formed`, is a test. The other part, `levels_agree`,
and `aliases_kinded` had no test. The pair gives each of the two a
test, a function to booleans, and says what an answer shows. The
theorems name the model, and no file of Simplify in Rocq. IN THE
COMMIT THAT ADDS THE PAIR NO OTHER FILE OF THIS FOLDER IMPORTS IT, so
no theorem about Simplify uses the eleven there.

WHAT THE PAIR IS FOR. `env_fits_b` is the test by which
`typing_env_fits` can be shown of an environment of the model that
is read from a run of the compiler: where it answers `true`, with a
comparison of two types that accepts them only where they are equal,
the environment fits. Where it answers `false`, that alone does not
show that the environment does not fit: it goes by which of the four
tests answered `false`, as below. The reading of an environment from
a run, and the running of the extracted tests on such an environment,
are outside this tree: nothing in this commit extracts the tests, and
nothing in it runs them on an environment read from the compiler.
The proofs of the three closed environments below do evaluate the
tests, by computation in Rocq, on terms of the model.

THE TEST OF THE LEVELS TAKES A COMPARISON OF TWO TYPES.
`levels_agree` asks the same type, by the equality of Rocq, and the
model's `type_eqb` decides a coarser relation (`type_equal`: a map
is compared as a map and a set as a set). So `levels_agree_by` takes
the comparison as an argument. `levels_agree_by_up_to`: whatever the
comparison, the test answers `true` exactly when each equation that
counts is of a type that the comparison accepts with the type of the
environment. `levels_agree_by_sound`: with a comparison that accepts
two types only where they are equal, `true` gives `levels_agree`. NO
SUCH COMPARISON IS GIVEN IN ROCQ. THE TRUST: where the tests are run
as extracted OCaml with the structural equality of OCaml for the
comparison, that this equality accepts two extracted types only
where the types are equal is trusted and not proved; it is not a
function of Rocq. `levels_agree_by_complete` and
`levels_agree_type_eqb`: with a comparison that accepts every type
with itself, as `type_eqb` does, `false` shows that `levels_agree`
fails.

THE TEST OF THE ALIASES. `aliases_kinded_b` goes through the names
that the aliases have demoted and asks of each: if the name is of a
kind, its canonical element is of that kind (`kind_of_simple`, which
`kind_of_simple_of_kind` relates to `simple_of_kind`).
`aliases_kinded_b_sound`: `true` gives `aliases_kinded`, of any
environment. `aliases_kinded_b_complete`: `false` shows that
`aliases_kinded` fails, IN AN ENVIRONMENT OF WHICH
`typing_env_well_formed` ANSWERS `true`.

THE FOUR TESTS TOGETHER. `env_fits_b` is `typing_env_well_formed`,
`levels_agree_by`, `aliases_kinded_b` and `types_fit_b`.
`env_fits_b_fits`: with a comparison that accepts two types only
where they are equal, `true` gives `typing_env_fits`. `false` OF
`env_fits_b` DOES NOT BY ITSELF SHOW THAT `typing_env_fits` FAILS: it
goes by the test that answered `false`. Of `types_fit_b`, nothing is
shown: it asks of every name that its type is not obviously bottom,
where `typing_env_fits` asks it only in an environment that is not
bottom, and no converse of the model's `types_fit_b_fits` is stated.
Of the three others: `typing_env_well_formed`, `levels_agree` and
`aliases_kinded` are parts of `typing_env_fits` (through
`typing_env_invariant` and `typing_env_kinded`). So `false` of
`typing_env_well_formed`, or a `false` of one of the two tests of
this pair that shows, by the theorems above, that its condition
fails, is a failure of `typing_env_fits`.

THREE CLOSED ENVIRONMENTS, EACH A TERM OF THE MODEL'S FUNCTIONS AND
NONE AN ENVIRONMENT OF THE COMPILER. `example_env_passes`: the
model's `example_env`, which has aliases between names, passes the
four tests with `type_eqb`. `wrong_kind_env_fails`: a variable of
the kind of naked immediates is made equal to a variable of the kind
of values by `Typing_env.add_alias`; the invariant holds,
`types_fit_b` answers `true`, `aliases_kinded_b` answers `false`,
and `aliases_kinded` and `typing_env_fits` fail.
`stale_level_env_fails`: a variable is given a type in one level and
the unknown type in the next, which that level does not record;
`typing_env_well_formed` and `types_fit_b` answer `true`,
`levels_agree_by type_eqb` answers `false`, and `levels_agree` and
`typing_env_fits` fail. So each of the two tests is seen to answer
both ways, and each `false` is of an environment in which meets may
not be made.

WHAT THEY DO NOT SAY. That an environment which the compiler builds
passes the tests, or fails one. That an environment of which
`env_fits_b` answers `false` does not fit. Anything about values.

THE COUNT. This commit adds eleven theorems to what the target prints.
The target printed 418 before them and prints 429 with them.

## The bridge: three ways from the compiler's types to the model's

The port's functions are over the compiler's types as `decl/` has them.
The model's Spec files are over the model's own types. Each statement
says which of these it uses, for each thing that it crosses with.

1. DIRECT. The function touches only data that the port defines or that
   Rocq has, and what it calls is defined or has a proved law. No
   hypothesis is needed for the crossing.
2. A CONTRACT. For a thing that `decl/` only declares, the Spec file names
   a proposition that says what the declared function does, in the form
   of `../contracts/README.md`: for every fuel and state; on a stated
   domain; what holds of the value and of the state if the call returns;
   which exceptions it may raise. The claim is as weak as the proof can
   use. The statement has it as a premise. It is a claim about the
   compiler that is not proved, and it goes into the table above.
3. A MAP. Where `decl/` has the compiler's type as an inductive type or a
   record and the model has its own type for the same thing, the Spec
   file defines the map, constructor for constructor. The map reads a
   value; it gives no declared parameter a definition.

The theorems of the tables use a map for the operation
(`int_arith_op_of_port`, `signedness_of_port`) and four contracts for the
numbers. The theorems about Invalid use the first way for the result of
`simplify` (`decl/` has its type as an inductive type and a record, and
`is_invalid_result` is a definition on its constructors), and two
contracts more, for the declared fold and for the declared maker of a
result.

No file of this folder has an `Axiom`, a `Parameter` or an `Admitted`. A
contract is A PREMISE OF THE THEOREM: it stands in the statement. How a
proof comes by it differs. Three Proofs files
(`FlambdaPortIntArithTableProofs.v`,
`FlambdaPortIntArithTableKindsProofs.v`,
`FlambdaPortIntArithInvalidProofs.v`) prove their main lemmas in a
`Section` that has the contracts as hypotheses; when the Section closes,
Rocq makes such a hypothesis a premise of each lemma that uses it.
`FlambdaPortIntArithInvalidTermProofs.v` has no Section: each proof
introduces the premises of its statement. `Print Assumptions` of a
theorem does not list its premises. It lists the parameters that the
proof reaches: those of `decl/`, those of the port's kit, and whatever
the model's theorems that it uses rest on.

## The bridge, a fourth way: one reading that the reader gives

The three ways are not enough for a type of `decl/` that is a parameter
and that the model has as a type of its own: a type, a typing
environment. There is no constructor to map, and a contract of the
second way has no word of the model for what a declared function of
the types library answers. Two facts decide the fourth way. The model
has the function: its files of types say that they transcribe the
compiler's (`types/provers/FlambdaProvers.v`: to be reviewed, line by
line, against `types/provers.ml`), over a smaller grammar. And a
reading from the compiler's types to the model's exists, but in OCaml:
the converter of the model's tests
(`middle_end/flambda2/tests/semantics/types/type_converter.ml`, with
the numbering of names `model_names.ml`), and for a typing environment
the replay of `provers_of_compilations.ml`. Rocq cannot define that
reading: the compiler's types are parameters there.

4. ONE READING THAT THE READER GIVES, WITH THE MODEL'S FUNCTION AS THE
   CONTRACT. The Spec file has, as variables of a section, a type
   `numbering` and relations that take a numbering first (`env_reads n
   te tenv`, `type_reads n ty ty_m`). They are relations, not functions:
   a value of the compiler may have no reading, and two may have the
   same. A statement is for every numbering and every relations, and
   requires that ITS OWN inputs are related at one `n`. The contract of
   a declared function of the types library is written with what the
   MODEL's function says of the related arguments, as weak in what it
   says of an answer as the proof uses; it names the declared entry
   that the ported code calls. It is a claim about the compiler's types
   library that is not proved. It is never a claim about a function of
   Simplify.

THE SHARED `n` RECORDS THAT ONE NAMESPACE IS MEANT. IT PROVES NO
COHERENCE: relations that a reader gives may ignore `n`, or disagree. A
law of coherence that a proof needs is an explicit premise. The theorems
of the three sections on the model's term need none. The last two
theorems of the section "What the ported Simplify returns where its
table answers The_other_side" have a third relation, `simple_reads n s
s_m`, between a `Simple.t` of the compiler and a simple of the model: a
variable too, and their proofs do not use its two premises. What a
reading of a simple would be is said in that section; it is not in
Rocq.

THE FIRST LAW OF COHERENCE THAT A PROOF NEEDS is
`constants_read_as_constants`, an explicit premise of the last two
theorems of the section "What the ported Simplify returns where its
table answers Exactly": a simple that a relation of the reader relates
to a number reads, at the one `n` of the statement, as the model's
constant of the tagged immediate that the number reads as. It is between
two relations of the reader and the reading of a number. Nothing
supplies it.

WHAT A THEOREM UNDER THE FOURTH WAY IS: FOUR THINGS THAT ITS SPEC KEEPS
APART. (1) The conditional theorem, for the relations that are given:
that is what is proved. (2) That related inputs exist: not shown; the
relations are variables, and with relations that relate nothing the
theorem says nothing. (3) That the other premises hold together with
calls that return: not shown. (4) That the relations are the converter
and the replay of the model's tests: not shown, and Rocq does not have
them; the Spec file names them, by file, as the reading that is meant.

WHAT THE READING THAT IS MEANT LEAVES OUT, by the reading of the owner
of the model's tests. NO READING: the converter refuses a type with an
array head, a simple with a coercion that is not the identity, and the
size of a case of blocks where the compiler does not give it back; the
replay refuses an environment of another machine width than the model's,
and one in which a type mentions a name that the environment has not. An
environment is lost whole if any of its names has a type with no
reading. A READING THAT FORGETS: two values of the compiler may read as
one value of the model. A name reads as a number and no more: not its
text, not its compilation unit.

## Statements that take a claim only from states that listed calls reach

WHAT THE TWO SECTIONS AFTER THIS ONE HOLD, AND WHAT THEY DO NOT. They
hold definitions, and theorems about one function of Simplify,
`try_to_reify`. The theorems about the function are about its Rocq
text, under premises about the compiler that are not proved. Neither
section shows that a premise holds of the compiler. Neither shows that
a run of the compiler calls the function where the premises hold.

WHY ANOTHER FORM OF STATEMENT. The section "Claims that do not hold of
the compiler" is about claims that statements of the sections above
take about declared functions of the compiler (functions that
`../decl/` gives as parameters, with no body in Rocq). It says of
those claims that they "are asked at every fuel and every state of the
compiler, under the guards that each of them states, and not only at
the states of one run", and that "A reading is fixed and does not take
the state." The state is `ocaml_state` (`../monad/real/Port_monad.v`):
everything mutable in the compiler that the port does not define,
among it the tables from which identifiers are made. One of the
entries of that section, in the compiler's terms: a constant in a term
is known by an identifier (a `Simple.t`) that a global table of
constants gives out, and which identifier a constant gets depends on
what the table holds already. The makers of the tagged 0 and of the
naked 0, in alternative calls from the same empty table, answer the
same identifier. A reading that does not take the state has to read
that one identifier as a tagged constant and as a naked constant. So
`make_zero` (`SimplifyContractsSpec.v`) and `make_naked_constant`
(`SimplifyIntCompContractsSpec.v`) cannot hold together under one
reading of simples. A theorem that takes both remains a proved
implication; its premises together are not true of the compiler,
whatever that reading is. That section says of the statements that it
names: "Stating it again under a new name needs a domain of states,
readings and laws of its own, which these words do not supply." The
two sections after this one define states and readings of that kind,
name the laws as premises, and state one theorem again there.

THE FORM. In the two sections after this one, a claim about what a
declared function returns is taken

- only from a state that calls of ONE FIXED LIST reach from starting
  states. The list is a definition in Rocq (`list_of_record`): the
  declared functions whose types as written take no function, the
  constants, constructors and fields of the declared types, and the
  constructors and fields of the types of the Rocq text, each of the
  forms that the generators read (the entries left out are named), and
  selected calls that the text makes of a declared function with
  functions of its own;
- only of arguments that such a state HOLDS: they were carried by the
  arguments of a start, or a call of the list returned them on the way
  (a pair, a list or an option is held where its parts are);
- with readings of the compiler's values that take the state: what
  an identifier reads as may differ at two states. A claim about the
  maker of the tagged 0 would then read the identifier returned at the
  state after the call.

WHAT THE FORM DOES NOT GIVE.

- It does not show that a claim taken so holds of the compiler. Each
  claim is still a premise of the theorem that takes it.
- THE STARTING STATES ARE NAMED AND NOT DEFINED. They are a parameter
  of each statement. Rocq is not given the states and the arguments
  with which the driver calls `Simplify.run`
  (`middle_end/flambda2/flambda2.ml`, line 212), and no theorem shows
  that a call in a run of the compiler is from a state that is reached
  and holds its arguments. The states of these theorems are not the
  states of one run of the compiler.
- The laws that say when a value that is held reads the same at a
  later state are premises too. Nothing here proves them of the
  compiler's tables.
- A claim that a declared function runs as its Rocq text is not of
  this form: it is still asked at every fuel and from every state. The
  section on `try_to_reify` takes four. The reading of an accumulator
  (`accumulator_reads`) is still the one of the sections above, by two
  declared calls at every fuel and from every state; it stands in one
  of the laws and in the conclusion of the theorem about
  `try_to_reify`.
- No statement of the sections above is changed or withdrawn, and the
  section "Claims that do not hold of the compiler" stands as it is.
  One theorem of the sections above, `try_to_reify_binds`, has here a
  second theorem. It concludes the same definition, `reified_binds`,
  with the readings of the state in which the call ends, from premises
  of this form.

HOW THE TWO SECTIONS WERE CHECKED. Rocq compiles the files, and `make
against-model` prints each theorem of a file of proofs with its whole
statement and what it rests on (the section "How it is checked"). A
second reader, the reviewer, read files of both sections; each section
says what it read and gives its words. NOT CHECKED BY ANYONE: that a
premise holds of the compiler; that the starting states are states
from which the driver starts; that the function returns.

THE TWO SECTIONS. "The states that a list of calls reaches" has the
definitions that the statements of this form use, with theorems about
them; none of those theorems is about one function of Simplify.
"`try_to_reify`, from the states that listed calls reach" has the
theorems about `try_to_reify`.

## The states that a list of calls reaches

THE THING ITSELF. These 32 files define the states, the list of calls
and the word "held" that the statements of the next section use, and
prove laws about them. None of their theorems is about one function of
Simplify.

- THE STATES (`SimplifyReachedSpec.v`): the states that calls of one
  fixed list reach from named starting states, each call made on an
  input whose parts were already reached. The set is defined
  inductively; no axiom is added. NO THEOREM SHOWS THAT A RUN OF THE
  COMPILER STAYS IN THAT SET, AND THE SET MAY HOLD STATES THAT NO RUN
  IS IN.
- THE LIST (`list_of_record`, `SimplifyTextCallsSpec.v`): the entries
  that a generator writes from `../decl/`, of the forms that it reads:
  the calls of the declared functions whose argument and answer types
  as written take no function, and the declared constants,
  constructors and records, made and taken apart (6674 entries kept of
  the 6699 written: 5139 calls and 1535 values;
  `SimplifyDeclCallsSpec.v`; the 25 left out are named); the entries
  that a generator writes from the Rocq text, the constructors and
  records of the types that it defines, of the forms that it reads,
  made and taken apart (850 kept of the 856 written,
  `SimplifyTextValuesSpec.v`; the 6 left out are named); and, written
  by hand, selected calls that the Rocq text makes of a declared
  function that takes a function, with the function that the text
  passes, and entries of other forms, among them the values of the
  fuel (`SimplifyCallSites.v`, whose head counts them by form, and two
  such calls in `SimplifyTextCallsSpec.v`).
- HELD (`SimplifyStatesSpec.v`): at a state of the set, a value is held
  when each part of it of a declared type, or of a type of the Rocq
  text, is a reached value there. To say "each part", each type that a
  statement names has a code: a description of how it is built from
  pairs, lists, options and such types (`SimplifyCodesSpec.v`; the
  codes of 451 declared types and of 182 types of the Rocq text are in
  `SimplifyCodesDecl.v`). A function has no code: a statement takes it
  as a parameter, with premises on what it does.
- PROVED (the files `*Proofs.v`, 63 theorems): that held follows the
  build of the type, and that where a call of the list, from a state
  of the set and a held input, returns or raises, the state after is
  of the set, holds its answer or its exception and everything that
  was held before, and comes after the state before. No theorem says
  that a call returns or raises. The forms in which a
  claim is asked from such states, each with its lemmas, are in
  `SimplifyStatesSpec.v` and `SimplifyStatesProofs.v`.
- STATED AND NOT PROVED: how the compiler's tables are read
  (`state_laws`, `SimplifyStateLawsSpec.v`; and the readings of
  expressions, `SimplifyExprStateLawsSpec.v`). They are premises of
  the statements that take them, never axioms.
- THE SAME FORMS OVER ANY MACHINE, a type of states with computations
  and a run (`SimplifyMachineSpec.v`, the files
  `SimplifyStateLawsMachine*.v`); the port's monad is one machine.
  ONE EXAMPLE MACHINE
  (`SimplifyStatesJointExample.v`), whose calls write a table: it
  proves that the forms over a machine, with the laws stated over it,
  are met together at that one machine. That is not about the
  compiler.

THE FIVE GENERATED FILES. `SimplifyCodesDecl.v`,
`SimplifyDeclCallsSpec.v`, `SimplifyDeclCallsCheck.v`,
`SimplifyTextValuesSpec.v` and `SimplifyTextValuesCheck.v` are made by
the programs of `../tools/listgen` (`make list-of-record`) from
`../decl/`, `../monad/real/Port_monad.v` and the files of the Rocq
text. The entries that Rocq does not accept (their argument or answer
has no code) are listed in `../tools/listgen/left_out_*.txt`; the two
check files have `Check` of each entry kept and `Fail Check` of each
entry left out, so Rocq is asked of each one when `make against-model`
compiles them.

HOW IT WAS CHECKED. By Rocq: `make against-model` compiles the 32
files and prints the 63 theorems of the files of proofs with their
statements and what they rest on; the 18 theorems of the example are
checked when it compiles. SEVEN MORE THEOREMS ARE PROVED INSIDE
`SimplifyCodesSpec.v`, the file of statements itself (`cheld_laws`,
`creached_call_keeps`, `creached_invariant`, `cafter_same_or_reached`,
`cafter_trans`, `creached_stays_laws` and `held_laws_by_class`), and
three lemmas (`all_in`, `every_app` and `held_c_parts`): the target
prints none of the ten among its theorems; the file asks Rocq what
each of the seven rests on as it compiles, and Rocq answers `Closed
under the global context` seven times; it does not ask that of the
three lemmas. By the port's gate: it makes the five
generated files again and compares their bytes. By a second reader, the
reviewer:

- an earlier version of 23 of the 27 hand-written files, before the
  codes were added, was read whole; its words: "The conditional source
  mathematics is coherent within this review. No new FALSE AT A STATE
  OF RECORD verdict is established. This does not establish an
  intended native instance, or authorize landing." Of the two
  generated lists of that version it checked every entry against the
  inputs, "structural/source-byte accounting, NOT a reproduction of the
  producer's pretty-printing algorithm".
- the version that lands was read as the changes from the version
  before it, in ten files (`SimplifyStatesSpec.v`,
  `SimplifyStatesProofs.v`, `SimplifyCodesSpec.v`,
  `SimplifyCallSites.v`, `SimplifyStateLawsSpec.v`,
  `SimplifyStateLawsMachineSpec.v`, `SimplifyStateLawsMachineProofs.v`,
  `SimplifyExprStateLawsSpec.v`, `SimplifyExprStateLawsProofs.v` and
  the example); its words: "This closes the ruled fifteen-plus-nine
  joint-premise gap for base5. It does NOT instantiate all twenty
  expression-following laws, prove a native unit premise, or give the
  toy its own Simplify text." The files that did not change were
  compared by bytes with that version; of the generated files: "Unchanged
  generated files were byte-compared, not newly certified by a whole
  inventory campaign." The example was read whole in a version before
  that one.
- NOT READ WHOLE BY THE REVIEWER: the changes that added the codes
  (`SimplifyCodesSpec.v`, `SimplifyRunsAsTextSpec.v`,
  `SimplifyRunsAsTextProofs.v`, and the codes in the other files) were
  read only in selected parts, where the statements that use them were
  read. `SimplifyCodesDecl.v` and the two check files were not read;
  the two lists, in the form that lands (over codes), were compared by
  bytes only.

NOT CHECKED BY ANYONE: that the compiler's runs start in and stay in
these states, and that the stated laws hold of the compiler.

## `try_to_reify`, from the states that listed calls reach

THE FUNCTION. `try_to_reify`
(`middle_end/flambda2/simplify/lifting/reification.ml`, lines 156 to
199; its type is in `reification.mli`, line 19) is called by
`simplify_named` (`middle_end/flambda2/simplify/simplify_named.ml`,
line 172) when the primitive of a `Let` has been simplified. It is
given the downwards accumulator, the simplified term, the bound
variable and its kind. It finds the type of the bound variable in the
typing environment of the accumulator (`TE.find`) and asks `T.reify`
what that type says of the value. Then, by the answer:

- `Simple s`, where `s` is not the bound variable: it adds to the
  environment the equation that the bound variable is an alias of `s`
  (`DE.add_equation_on_variable`), and returns the term `s` in the
  place of the term given;
- `Simple` of the bound variable itself, and `Cannot_reify`: it
  returns the term and the accumulator given;
- `Invalid`: it returns `Invalid`;
- `Lift`: where the name mode of the bound variable is normal and the
  caller allows lifting, it makes a static constant and lifts it;
  otherwise it returns the term and the accumulator given.

THAT PARAGRAPH IS A READING OF THOSE LINES by the writer of this
section. Rocq does not check it. What Rocq is given is the Rocq text of
the function (`../lifting/Reification.v`, lines 241 to 306), which the
port has from the compiler's file (`../README.md`).

THE THEOREM, `try_to_reify_binds_states`
(`SimplifyReifyBindsStatesSpec.v`; its proof is in
`SimplifyReifyBindsStatesProofs.v`). IF the Rocq text of `try_to_reify`
returns, and the premises below hold, THEN the pair that it returns has
`reified_binds`, with the readings of the state in which the call
ends. `reified_binds` is the definition that the theorem
`try_to_reify_binds` of the section "Reification, for the `Let`"
concludes with; that section says in full what it gives the `Let`. In
short: where the result is `Invalid`, the defining expression of the
`Let` has no value in the model; where it is a term, either the pair
returned is the pair given, or the term is a simple that does as the
defining expression does (where that is no primitive of the heap) and
the accumulator returned reads as an environment of the model that
follows the `Let`.

WHAT THE SECTION IS NOT, AND WHAT THE THEOREM DOES NOT SAY. It is not
a proof that the compiler's `try_to_reify` is right. The theorem is
about the Rocq text of the function, and it is under premises about
the compiler that are not proved. It does not say that the text
returns, nor which of the two holds of a term. It says nothing of a
call where `T.reify` answers `Lift`, lifting is allowed and the name
mode is normal: a premise fails there (the nest, below), and the model
does not yet say what a lifted constant is. No theorem here shows that
Simplify calls the function with the premises true.

WHY THE SAME DEFINITION IS CONCLUDED BY A SECOND THEOREM.
`try_to_reify_binds` takes each of its claims about a function of the
compiler at every state, with one reading for all states. The section
"Claims that do not hold of the compiler" has an entry for two of its
claims about `T.reify`: under a reading that meets the conditions of
that entry, the two do not hold together. This theorem takes each
claim about what a function returns only from a state that listed
calls reach and that holds the arguments of the call. The section
"Statements that take a claim only from states that listed calls
reach" says what that form gives and what it does not.

THREE WORDS OF THE STATEMENT.

- A STATE is a value of `ocaml_state` (`../monad/real/Port_monad.v`):
  everything mutable in the compiler that the port does not define,
  among it the tables from which identifiers are made. The port does
  not describe it: the declared functions read and change it.
- THE STATES THAT LISTED CALLS REACH (`record_states starts`,
  `SimplifyTextCallsSpec.v`). ONE LIST OF CALLS is fixed
  (`list_of_record`): the declared functions whose types as written
  take no function, the constants, constructors and fields of the
  declared types, and the constructors and fields of the types of the
  Rocq text, each of the forms that the generators read (the entries
  left out are named), and selected calls that the text makes of a
  declared function with functions of its own. A state
  is reached where calls of that list lead to it from a starting state
  (`starts`). A state HOLDS a value where the value was among the
  arguments of a start, or a call of the list returned it on the way;
  a pair is held where its two parts are (`SimplifyCodesSpec.v`).
- A READING is a relation between a value of the compiler (a simple, a
  type, a typing environment, a variable) and a value of the model.
  The user of the theorem supplies it. Here a reading is of a state
  (`Rs s`, `Vs s`): what an identifier reads as may differ at two
  states, and laws that are premises of the theorem say when a value
  that is held reads the same at a later state.

THE STARTING STATES ARE NAMED AND NOT DEFINED. `starts` is a parameter
of the statement. Nothing shows that a call of `try_to_reify` in a run
of the compiler is from a state that is reached and holds its
arguments: the states of the theorem are not the states of one run of
the compiler. The reviewer of these files says of the
definitions that the statement uses (it calls them "the kit"):
"restricts claims to values available in the kit's states reached from
chosen starts and a seed by its specified list of calls, not to the
states of one actual compiler run ... The actual compiler starts, table
reading and validity of that claim remain to be supplied."

WHAT THE THEOREM ASSUMES OF THE COMPILER. THIRTY-ONE NAMED PREMISES,
NONE OF THEM PROVED OF THE COMPILER. Each is a field of a record in a
Spec file, with a line that says what was read for it.

- NINE CLAIMS ABOUT WHAT A DECLARED FUNCTION RETURNS, each asked from a
  reached state that holds the arguments. Six in
  `SimplifyReifyBindsStatesSpec.v` (`reification_ok`): of `T.reify` at
  the two functions that the text gives it (`reify_ok`), `Simple.var`,
  `Simple.equal` of a simple and itself, `T.alias_type_of`,
  `Named.create_simple`, `Simplified_named.create`. Two in
  `SimplifyNameKindStatesSpec.v`: of `Name.var` and of `T.kind`. One
  in `SimplifyEquationClaimsPortSpec.v`: of
  `T.Typing_env.add_equation`.
- FOUR CLAIMS THAT A DECLARED FUNCTION RUNS AS ITS ROCQ TEXT, with
  every fuel and from every state: `DA.denv` and `DE.typing_env`
  (`SimplifyValueTextsStatesSpec.v`), `DE.add_equation_on_variable`
  and `DA.with_denv` (`SimplifyReifyBindsStatesSpec.v`).
- EIGHTEEN LAWS about the states and the readings: the fifteen fields
  of `state_laws` (`SimplifyStateLawsSpec.v`), for example that what
  a value held reads as at a state it reads as at a later state; two
  that say that the typing environment of an accumulator held is held
  (`reify_text_held`); and that a variable held reads the same later.

AND THE CONDITIONS OF THE CALL, which the caller of the theorem has to
give (`reify_binds_start`): the typing environment of the accumulator
reads, at the state of the call, as an environment of the model; the
bound variable reads as a variable of the model at the later states;
and THE NEST (`reify_binds_calls`): one condition for each declared
call that the text makes, in the order of the text, each asked from the
states that come after the call before it. Two of its levels ask more
than that a call returns: that the type found for the bound variable
reads as the type that the model's `find` gives it, and that the
equation added keeps the environment. And two conditions on the model's
values, `in_scope_in_terms` and `typing_env_fits`, as in
`try_to_reify_binds`.

HOW IT WAS CHECKED.

- BY ROCQ: `make against-model` compiles the files and prints, for each
  theorem, its whole statement and what it rests on (the section "How
  it is checked"). The premises above stand in the printed statement.
- BY A SECOND READER. The reviewer read the statement and the proof
  whole in an earlier version of these files, and after it the changes
  of each later version. The two sentences below are its words on an
  earlier version, at its date; they are not its word on the files as
  they are here. THE CHANGES AFTER THAT VERSION, in the fifteen files
  of the section, by kind (a script made the list from the files):
  lines of the head comment of five files, and of another comment of
  one of them; the opening lines of the head comment of nine files,
  and the notice before those nine; a comment under the notice of two
  files (the file of the statement and the example); another name for
  the second theorem and for its statement; and other names for five
  names of the example (`SimplifyReifyBindsJointExample.v`: the names
  that now begin `jrow`, 32 places on 26 lines). Each was made by a
  script and compared by a script. "Conditional theorem: YES, under the
  revised premises. This is still return-conditional, not a
  native-caller proof or termination theorem." And on the premises:
  "31 NAMED GROUP FIELDS =18 laws +9 call claims +4 text claims; 3
  qualified source-TRUE, 28 NOT DECIDED, PLUS the caller's
  conditions."
- THE THREE "source-TRUE": for `Simple.equal` of a simple and itself,
  `Named.create_simple` and `Simplified_named.create`, the
  implementation was read and the claim holds of it where the call
  returns, under a correspondence that the Spec file states at each.
  That is a reading, not a proof in Rocq. THE OTHER TWENTY-EIGHT ARE
  NOT SETTLED for the compiler, and neither are the conditions of the
  call.

WHAT WAS NOT CHECKED. That Simplify calls `try_to_reify` from a state
that is reached and holds its arguments: the walk of its one caller
(the section "The arm of a primitive of `simplify_named` calls
`try_to_reify`") gives it only from a start of that arm which is
itself assumed to be reached and to hold the inputs of the arm, and
no theorem of this folder is about the callers above. That the
premises hold at a call of a real run: the
head of `SimplifyReifyBindsStatesSpec.v` reports counts by a test
program that is outside this tree (on the 1021 `.fl` units of the
tests and on the 79 units of the standard library); they are
observations of runs under that program's own conversion of the
compiler's values, and they prove no premise. That the function
returns.

AN EXAMPLE THAT THE PREMISES CAN HOLD TOGETHER
(`SimplifyReifyBindsJointExample.v`, with `ReifyToyModel.v`). The
premises are also written for ANY machine that has states, computations
and a run (`SimplifyReifyBindsMachineSpec.v`; `SimplifyMachineSpec.v`
says what a machine is), and the statement over the port's monad is
proved to be that form at the port's machine
(`reify_machine_statement_iff`). The statement in that form,
`try_to_reify_binds_machine_statement`, has no theorem of its own
name: it follows from `try_to_reify_binds_states` by that
equivalence. The example builds a small machine of
its own: its state is one table of constants and one variable, and it
has 25 made-up calls, among them a reification that adds a constant to
the table. It proves that the whole premise holds at one state of that
machine. So the form of the premise over a machine is met at one
machine. THE EXAMPLE IS NOT ABOUT THE COMPILER, and the theorem is
not applied to the example: the small machine does not run the text
of Simplify.

A SECOND THEOREM, WITH NO GROUP OF NAMED CLAIMS,
`try_to_reify_keeps_states`. From a reached state that holds the
accumulator, the term, the bound variable and the kind, where the text
does not lift and returns: the state after is reached, holds what the
state of the call held and the pair returned, and comes after the
state of the call. THAT THE TEXT DOES NOT LIFT IS A PREMISE ON WHAT
THE DECLARED CALLS ANSWER after the state of the call (the nest
`reify_does_not_lift_calls`): where `T.reify` answers `Lift`, the
declared test of the name mode, where it returns, and the flag of the
caller are not both true. Where that flag is false the nest holds
whatever the calls answer (`no_flag_does_not_lift`); where it is true
the nest is not proved of the compiler. The theorem uses no group of
named claims and no reading: each call that the text makes on that
way is a call of the list.

THE FILES OF THE SECTION, fifteen.

- STATEMENTS (`*Spec.v`: definitions, and the statement of each
  theorem as a definition): `SimplifyReifyBindsStatesSpec.v`;
  `SimplifyReifyBindsMachineSpec.v`; `SimplifyEquationClaimsSpec.v`
  and `SimplifyEquationClaimsPortSpec.v` (the claim about
  `add_equation`, for any machine and for the port);
  `SimplifyNameKindMachineSpec.v` and `SimplifyNameKindStatesSpec.v`
  (the claims about `Name.var` and `T.kind`);
  `SimplifyValueTextsMachineSpec.v` and
  `SimplifyValueTextsStatesSpec.v` (the claims that `DA.denv` and
  `DE.typing_env` run as their texts).
- PROOFS (`*Proofs.v`), with 25 theorems that `make against-model`
  prints: `SimplifyReifyBindsStatesProofs.v` (17),
  `SimplifyEquationClaimsProofs.v` (1),
  `SimplifyEquationClaimsPortProofs.v` (2),
  `SimplifyNameKindStatesProofs.v` (1),
  `SimplifyValueTextsStatesProofs.v` (4). Beside the two theorems
  above they say that each premise over the port's monad is its form
  over a machine at the port's machine, and that groups of claims of
  earlier sections give the groups taken here.
- THE EXAMPLE: `SimplifyReifyBindsJointExample.v` and
  `ReifyToyModel.v`. Rocq checks their theorems when it compiles the
  files. They are in no file `*Proofs.v`, so `make against-model`
  does not print their statements; the file of the example prints,
  while it is compiled, what each of its 21 theorems rests on.

The files of the name and the kind and of the two texts of a value are
written for the theorems of other functions too.

## The arm of a primitive of `simplify_named` calls `try_to_reify`

THE CALLER. In the Rocq text of Simplify the declared `try_to_reify`
is called at one place (`../Simplify_named.v`, line 232; the
compiler's `simplify/simplify_named.ml`, line 172): in the arm of
`simplify_named0` for a `Let` whose defining expression is a
primitive. That arm asks the name mode of the pattern and whether it
is the normal one; takes the bound variable of the pattern; notes the
cost of the primitive in the accumulator; calls `simplify_primitive`;
and, where the result of that call asks for reification (it is
`Simplified` of a term that is `Ok`, with the flag `try_reify` true),
asks the kind of the result of the primitive (`P.result_kind'`) and
calls `try_to_reify` with the accumulator of that result.
`simplify_named` calls `simplify_named0` and catches a fatal error.
In the compiler the handler prints the context and raises the error
again (`simplify/simplify_named.ml`, lines 325 to 333), so a run of
the compiler's function that returns did not take the handler. In the
Rocq text the handler ends with a call of the declared
`Printexc.raise_with_backtrace` (`../Simplify_named.v`, line 417;
`../decl/Printexc.v`, line 37): a name that Rocq is given with its
type and no body. `../contracts/Printexc.v` states a contract of it
(`raise_with_backtrace_raises`), under which it never returns. The
theorem of `simplify_named` here does not take that contract as a
premise and retains the case of a fatal error that was caught.

THAT PARAGRAPH IS A READING OF THE TEXT by the writer of this
section. Rocq does not check it. What Rocq is given is the Rocq text
of the two functions (`../Simplify_named.v`), which the port has from
the compiler's file (`../README.md`). THE FUNCTIONS THAT THE ARM
CALLS ARE DECLARED: `simplify_primitive` has a Rocq text of its own
(`../Simplify_primitive.v`), but the arm does not call that text. It
calls a declaration (`../decl/Simplify_primitive.v`): a name that
Rocq is given with its type and no body. Rocq knows nothing of what
it does.

THE WALK, three theorems (`SimplifyNamedReachSpec.v`; the proofs are
in `SimplifyNamedReachProofs.v`): `primitive_arm_reaches_reify`, of
`simplify_named0`; `named_primitive_reaches_reify`, of
`simplify_named`; and `reify_called_holds_three`. FROM a state that
listed calls reach (the section "The states that a list of calls
reaches") and that holds the accumulator, the pattern, the primitive
and the debugging information, IF the arm returns, THEN one of two:

- a run of the declared test of the name mode RETURNED FALSE. No
  reading is assumed, so this is not a statement that the mode is not
  the normal one; or
- the declared `simplify_primitive` returned from a reached state
  that holds its four arguments; and, where its result asks for
  reification, the declared `try_to_reify` returned from a reached
  state, after that one, that holds its six arguments. So that state
  holds the accumulator, the bound variable and the kind (the third
  theorem).

Of `simplify_named` the theorem says the same, or that the run of
`simplify_named0` raised a fatal error that was caught.

THE WALK TAKES NO CLAIM ABOUT THE COMPILER, NO LAW AND NO READING. It
says where two calls are made, and nothing of what they return. Each
call that the arm makes on the way is a call of the one list; one of
them gives a declared function a function (`DA.map_denv`, by which
the arm notes the cost), and the list has that call among its calls
of the text.

WHAT THE WALK GIVES THE THEOREM OF THE SECTION BEFORE, AND WHAT IT
DOES NOT. `try_to_reify_binds_states` has two premises that are of the
states alone: the state of the call is reached, and it holds the
accumulator, the bound variable and the kind. The walk gives those two
at the call that this arm makes, from the same two premises of the
start of the arm. IT GIVES NOTHING OF THE REST OF WHAT THAT THEOREM
ASKS OF ITS START: not the reading of the typing environment of the
accumulator as an environment of the model, not that this environment
fits and has the variable in scope, not the reading of the bound
variable, not the nest of conditions on the calls. The accumulator of
the call is the one that the declared `simplify_primitive` answered,
and the walk knows of it only that it is held. And the call is of the
DECLARED `try_to_reify`, where the theorem is of its Rocq text.

THE JOIN, two theorems (`SimplifyNamedReifyBindsSpec.v`; the proofs
are in `SimplifyNamedReifyBindsProofs.v`): `reify_called_binds`, of
the call, and `primitive_arm_reify_binds`, of the arm of
`simplify_named0` from its start. IF the premises below hold, THEN, at
the call that the arm makes, the pair that the declared `try_to_reify`
returned has `reified_binds` (the conclusion of the section before),
with the readings of the state at which THAT CALL returned, for every
environment and variable of the model for which the caller's condition
holds. Nothing is concluded of the state or the answer of the arm, and
no joined statement is made of `simplify_named`.

THE NEW PREMISE: THE CALLER'S CONDITION,
`primitive_answer_gives_start`. It is a condition on the accumulator
that the declared `simplify_primitive` answered: for an environment
and a variable of the model, that the environment fits and has the
variable in scope; and that at EVERY reached state that comes after
the state of that answer, holds the accumulator, the bound variable
and a kind, and is the state at which the declared `P.result_kind'`
answered that kind of the primitive, the start condition of
`try_to_reify_binds_states` holds (the reading of the typing
environment of the accumulator, the reading of the bound variable, the
nest). THIS CONDITION IS NOT PROVED OF ANY ACTUAL CALLER IN
SIMPLIFY'S TEXT: no statement about `simplify_primitive` that
concludes it is in this folder. It is a condition that suffices,
chosen for this join. Nothing shows that it is necessary, or the
least that a caller could give. Of the kind it knows only that
`P.result_kind'` answered it: whoever gives the condition owes what
ties that kind to the kind read at the find.

WHAT ELSE IS ASSUMED, NONE OF IT PROVED OF THE COMPILER. The
thirty-one named premises of `try_to_reify_binds_states`, each in its
form there; and ONE MORE CLAIM OF TEXT, `text_try_to_reify` (the one
field of the group `reification_text` of the section
"`simplify_named`, at a primitive of any arity, with more"): the
declared `try_to_reify` and its Rocq text end alike, with every fuel
and from every state. So thirty-two named premises for the joined
theorems (eighteen laws, nine claims about what a declared function
returns, five claims that a declared function runs as its text), and
beside them the caller's condition. The count is of the named
premises of these theorems, not of every obligation.

WHAT THE SECTION IS NOT. It is not a proof that the compiler's
`simplify_named` is right, and it does not show that the theorem of
`try_to_reify` applies to a call of the compiler. REACH IS NOT SHOWN:
that the start of the arm is a reached state that holds its four
values is not proved, and the callers above the arm are not walked
(in the text the declared `simplify_named` is called at one place,
`../Simplify_let_expr.v`, line 508). NOT SAID: that the arm returns;
that a result of `simplify_primitive` asks for reification; anything
where a run raises or is out of fuel; anything of what the arm does
after the call.

THE WHOLE PREMISE AS ONE DEFINITION, OVER ANY MACHINE
(`SimplifyNamedReifyBindsMachineSpec.v`, with one theorem in
`SimplifyNamedReifyBindsMachineProofs.v`; and
`SimplifyNamedReifyBindsPortSpec.v`, with three in
`SimplifyNamedReifyBindsPortProofs.v`). `gjoin_premise` is the whole
premise of the joined statement, for any machine that has states,
computations and a run: the groups of the section before, the claim
of text, the call with its states and its answer named, and the
caller's condition. ONE THEOREM IS OVER EVERY MACHINE,
`gjoin_gives_unit_premise`: IF that whole premise holds, THEN the
whole premise of the theorem of the section before holds at the state
of the call (`greify_binds_premise`, by name), and the text of the
function returned, from that state, what the declared function
returned. IT IS CONDITIONAL: its hypothesis is the whole premise.
What Rocq prints of it is `Closed under the global context`: its proof
uses no axiom and no parameter. At the port's machine:
`port_join_premise_iff` (the instance of the definition is the
premise in the form of the states), `reify_called_binds_machine` (the
joined statement with that one premise, proved through the theorem
over every machine) and `reify_called_is_at`.

AN EXAMPLE THAT THE PREMISE CAN HOLD
(`SimplifyNamedReifyBindsJointExample.v`). It is at the small machine
of the example of the section before, with nothing added to that
machine or to its list of calls. In the place of the answer of
`simplify_primitive` it has A STAND-IN: the answer of one listed call
of the small machine. In the place of `try_to_reify` it has a
function of its own, `jtry_reify`, which IS AN ADAPTATION, for the
small machine, OF THE STRUCTURE OF CONTROL AND OF CALLS OF THE ROCQ
TEXT OF `try_to_reify` (`../lifting/Reification.v`, lines 241 to 306):
the calls in their order, the four cases of the answer, the test of
equality and the calls after it, without the lifting, the machine
width and the two functions that the text gives the reification; the
file has a `CR mshinwell` under its header that asks about it
(`../PROVENANCE.md`). Nine theorems, each `Closed under the global
context`: the whole premise of the join holds at one state of that
machine (`walk_join_premise`); the whole premise of the section
before, at the state of the call, is derived from it by the theorem
over every machine (`walk_unit_premise_derived`); and for another
environment of the model, and for another variable, the caller's
condition is false there (`walk_fails_other_environment`,
`walk_fails_other_variable`). THE EXAMPLE IS NOT ABOUT THE COMPILER.
No function of Simplify runs in it; nothing about `simplify_primitive`
is exercised; the claim of text holds there because one computation is
given as the declared function and as its text; and neither the
theorem of the section before nor the joined theorem is applied to the
small machine.

HOW IT WAS CHECKED.

- BY ROCQ: `make against-model` compiles the nine files and prints,
  for each of the nine theorems of the four files of proofs, its
  whole statement and what it rests on (the section "How it is
  checked"). The nine theorems of the example are checked when its
  file compiles, and the file prints what each rests on.
- BY A SECOND READER. The reviewer read the statements and the proofs
  in earlier versions of these files, and the changes of each later
  version that it was given. Its words on the first of those
  versions, which had four of the nine files (the walk and the two
  joined theorems), at its date; they are not its word on the files
  as they are here: "From an assumed reached start holding the arm's
  inputs, the walk locates a returning reification call when the
  primitive result requests it; the binding conclusion remains
  conditional on the caller's unproved semantic start condition, the
  unit's 31 fields and an additional text claim." It read the next
  version too, which brought the other five files.

THE FILES OF THE SECTION, nine.

- STATEMENTS (`*Spec.v`): `SimplifyNamedReachSpec.v`;
  `SimplifyNamedReifyBindsSpec.v`;
  `SimplifyNamedReifyBindsMachineSpec.v`;
  `SimplifyNamedReifyBindsPortSpec.v`.
- PROOFS (`*Proofs.v`), with 9 theorems that `make against-model`
  prints: `SimplifyNamedReachProofs.v` (3),
  `SimplifyNamedReifyBindsProofs.v` (2),
  `SimplifyNamedReifyBindsMachineProofs.v` (1),
  `SimplifyNamedReifyBindsPortProofs.v` (3).
- THE EXAMPLE: `SimplifyNamedReifyBindsJointExample.v`. Rocq checks
  its 9 theorems when it compiles the file. They are in no file
  `*Proofs.v`, so `make against-model` does not print their
  statements.

## `try_to_reify` keeps the term, from the states that listed calls reach

THE THEOREM, `reify_keeps_term_states` (its statement is
`try_to_reify_keeps_term_states_statement`, in
`SimplifyReifyKeepsTermStatesSpec.v`; its proof is in
`SimplifyReifyKeepsTermStatesProofs.v`). It is about the Rocq text of
`try_to_reify` (`../lifting/Reification.v`, lines 241 to 306), the
function of the section "`try_to_reify`, from the states that listed
calls reach". FROM a state that listed calls reach and that holds the
accumulator, the bound variable and the kind, UNDER A PREMISE ON WHAT
THE DECLARED CALLS OF THE TEXT ANSWER (the nest, below), IF the text
returns, THEN it returns the term given, as a result that is `Ok`, and
the accumulator given. The conclusion is an equality of that pair. It is
the conclusion of `try_to_reify_keeps` (the section "Reification, where
it keeps the term"), which is of every state and under a premise asked
from every state.

WHAT THE SECTION IS NOT, AND WHAT THE THEOREM DOES NOT SAY. It is not a
proof that the compiler's `try_to_reify` is right, and it does not say
that the term given is right: it says that this step changes neither the
term nor the accumulator. It is about the Rocq text, and not about the
declared function that `simplify_named` calls: that the declared
function runs as this text is a claim of text, and it is not made here.
It does not say that the text returns or specify which permitted
answer `T.reify` returns. Of the three cases the nest shuts out (a
constant is lifted; a term is made of the simple that `T.reify`
answers; `Invalid`) it says nothing:
not that what the text returns there is another pair. It says nothing of
the state after the call, of an exception or of a run out of fuel. No
theorem here shows that Simplify calls the function with the premises
true.

THE PREMISES, NONE OF THEM PROVED OF THE COMPILER.

- THE STATE OF THE CALL is a state that listed calls reach
  (`record_states starts`: the section "The states that a list of calls
  reaches"; `starts` is a parameter of the statement), and it holds the
  accumulator, the bound variable and the kind. The walk of the one
  caller (the section "The arm of a primitive of `simplify_named` calls
  `try_to_reify`") gives these two, of the call of the declared
  `try_to_reify`, where the arm returns and the result of
  `simplify_primitive` asks for reification; it gives them from a reached
  start of the arm that holds its accumulator, pattern, primitive and
  debugging information. This section does not establish those start
  premises for an actual caller in Simplify.
- THE NEST (`reify_keeps_term_calls`): one condition for each of the
  eight declared calls that the text makes down to `T.reify`, in the
  order of the text, each with the arguments that the text gives it.
  Each is asked of every run of that call, at every fuel, from a reached
  state that comes after the state where the call before ended and that
  holds its arguments: IF the run returns, the next condition holds of
  what it returned. Of what `T.reify` answers, at the two functions that
  the text gives it: of `Cannot_reify`, nothing; of `Lift`, that what
  the declared test of the name mode returns and the flag of the caller
  are not both true; of `Simple`, that what `Simple.equal` returns of
  that simple and of the simple of the variable (`Simple.var`) is true;
  of `Invalid`, False. The three declared calls of those cases are asked
  in the same way as the eight. SO THE NEST IS A PREMISE ON WHAT THE
  DECLARED CALLS RETURN AT EVERY LATER RUN THAT IT NAMES, AND NO RECORD
  OF ONE RUN. It is not a group of named claims. IT WAS CHECKED AT NO
  CALL, and no example of it is given: no file of this section has a
  machine and a state at which it is shown to hold.

No law of the states, no claim of text, no reading and nothing of the
model is a premise. What a reached state is, and that each call of the
walk is a call of the list, are the definitions and the theorems of the
sections before.

THE TWO OTHER THEOREMS OF THE SAME TEXT THAT "KEEP", AND HOW THIS ONE
DIFFERS.

- `try_to_reify_keeps_states` (the section "`try_to_reify`, from the
  states that listed calls reach") is about the states: under a nest (a
  premise on what the declared calls answer) that asks only that the
  text does not lift, it concludes of the state after and not which pair
  is returned; it takes no group of claims and no reading. THIS THEOREM
  CONCLUDES WHICH PAIR IS RETURNED, and says nothing of the state after.
  Its nest asks more of the answer of `T.reify`, and gives the nest of
  that theorem from the same state (`keeps_term_calls_do_not_lift`).
- `try_to_reify_keeps` (the section "Reification, where it keeps the
  term") has the same conclusion. It is of every state, and its premise
  asks each call at every fuel and from every state, and `T.reify` with
  every two functions that have its two predicates. THIS THEOREM IS OF
  THE REACHED STATES THAT HOLD THE THREE INPUTS; its nest asks each call
  only from reached states that hold the arguments of the call, and
  `T.reify` at the two functions of the text and at no other. The
  premise of that theorem gives this nest, at every record of states and
  from every state (`keeps_gives_term_calls`). No converse implication
  is proved, and neither theorem is derived here from the other.

THE OTHER THEOREMS OF THE FILE OF PROOFS. Beside the two bridges just
named: the nest and the whole premise are also written for ANY machine
that has states, computations and a run
(`SimplifyReifyKeepsTermMachineSpec.v`). At the port's machine the
instance of the nest is the nest (`port_keeps_term_calls_iff`), and the
statement whose one premise is the whole premise as a conjunction over a
machine is the statement (`keeps_term_machine_iff`); the theorem in that
form is `reify_keeps_term_machine`. IT IS OF THE PORT'S MACHINE, not of
every machine. And the nest asked after a state is asked after every
later state, where `stays` has its laws (`keeps_term_calls_later`). None
of the five bridges says what the text returns.

HOW IT WAS CHECKED.

- BY ROCQ: `make against-model` compiles the three files and prints, for
  each of the seven theorems, its whole statement and what it rests on
  (the section "How it is checked"). The nest stands in the printed
  statement.
- BY A SECOND READER. The reviewer read the statement, the bridges, the
  form over the port's machine and the proofs, whole, in an earlier
  version of these files, of 29 November 2026. The two sentences below
  are its words on that version, at its date; they are not its word on
  the files as they are here. It ran no Rocq and no build for that
  reading. THE CHANGES AFTER THAT VERSION, by kind (a script made the
  list from the files): the two files of proofs of that version are one
  file here, the bridges before the proof of the statement, and the
  commands `Require` of the second stand where it begins; six theorems
  that were stated on two lines are stated on one; five theorems have a
  shorter name, and each statement keeps its name; the notice before
  each file; and lines of comments, among them the repairs of words that
  the reviewer asked in that reading. Outside comments nothing else
  differs. "GUARDED CONDITIONAL TERM-AND-ACCUMULATOR EQUALITY
  RESTATEMENT OF THE TEXT OF try_to_reify, UNDER ITS DISPLAYED
  FUTURE-ANCHORED CALL NEST." And on the premise: "the nest is itself an
  assumed call-contract premise, even though it is not packaged as a
  separate group of named claims."

WHAT WAS NOT CHECKED. That Simplify calls `try_to_reify` from a state
that is reached and holds the three inputs: the walk of its one caller
gives it only from a start of that arm which is itself assumed. That the
nest holds at a call of a real run: no run was looked at for it. The
counts of the section "Reification, where it keeps the term" are of what
`T.reify` answered at each call of a run; they are of no level of this
nest. That the function returns.

THE FILES OF THE SECTION, three.

- STATEMENTS (`*Spec.v`): `SimplifyReifyKeepsTermMachineSpec.v` (the
  nest and the whole premise over a machine; it has no statement of a
  theorem) and `SimplifyReifyKeepsTermStatesSpec.v` (the nest at the
  declared calls, the statement, the instances at the port's machine,
  the statements of the bridges).
- PROOFS: `SimplifyReifyKeepsTermStatesProofs.v`, with the seven
  theorems that `make against-model` prints.

They stand on files of the section "`try_to_reify`, from the states that
listed calls reach": `SimplifyReifyBindsStatesSpec.v` and
`SimplifyReifyBindsMachineSpec.v` (the nest of
`try_to_reify_keeps_states`; the call of `T.reify` at the two functions
of the text) and `SimplifyReifyBindsStatesProofs.v` (that each call of
the walk keeps the states; the tactic of a step). LINES OF THE THREE
FILES ARE LINES OF THOSE FILES: `../PROVENANCE.md` and the head of each
file say which.

## Files that have one line each

From this section on, a new file has one line here: the file, the
function of Simplify that it is about, and the names of its theorems.
What a theorem says is its statement, in the `Spec` file of the name of
its file; the premises are in the statements.

THE FUNCTIONS OF THE FILES BELOW, each with the file of the compiler
that defines it (under `middle_end/flambda2/simplify/`) and the line of
its definition at the commit that added the files: `DA.add_variable`
(`env/downwards_acc.ml`, 163), `DE.add_variable`
(`env/downwards_env.ml`, 428), `simplify_block_set`
(`simplify_binary_primitive.ml`, 1109), `simplify_mutable_block_load`
(`simplify_unary_primitive.ml`, 1009), `simplify_phys_equal`
(`simplify_binary_primitive.ml`, 984).

THE BINDING OF THE VARIABLE OF A `Let`, PHYSICAL EQUALITY, A STORE TO A
FIELD AND A LOAD MARKED MUTABLE, at the states that listed calls reach:

- `BindingToyModel.v`: `DA.add_variable` and `DE.add_variable`; a
  made-up machine for the examples; no theorem.
- `BindingToyModelX2.v`: `DA.add_variable` and `DE.add_variable`; a
  made-up machine for the examples; no theorem.
- `SimplifyBindingFullyJointExample.v`: `DA.add_variable` and
  `DE.add_variable`; an example on a made-up machine; theorems
  `jf_text_follows`, `jf_nest_holds`, `jf_whole_premise_made`,
  `jf_whole_premise`, `jf_binding_run`, `jf_premise_false_elsewhere`
  (the target does not print them).
- `SimplifyBindingFullyMachineSpec.v`: `DA.add_variable` and
  `DE.add_variable`; definitions that the statements take; no statement
  of a theorem.
- `SimplifyBindingFullyStatesProofs.v`: `DA.add_variable` and
  `DE.add_variable`; theorems `port_binding_keeps_after_iff`,
  `bind_fully_machine_iff`, `keeps_terms_carried`,
  `starts_fully_states`.
- `SimplifyBindingFullyStatesSpec.v`: `DA.add_variable` and
  `DE.add_variable`; the statements of the theorems of
  `SimplifyBindingFullyStatesProofs.v`.
- `SimplifyBindingJointExample.v`: `DA.add_variable` and
  `DE.add_variable`; an example on a made-up machine; theorems
  `jb_state_laws`, `jb_type_env_follow`, `jb_text_held`,
  `jb_stays_laws`, `jb_calls_keep`, `jb_value_text_claims`,
  `jb_binding_text_claims`, `jb_name_kind_claims`,
  `jb_definitions_claims`, `jb_definition_joined`, `jb_equation_claims`,
  `jb_whole_premise`, `jb_accumulator_ties`, `jb_binding_run`,
  `jb_whole_premise_made`, `jb_variable_maker_run`,
  `jb_binding_of_the_made`, `jb_reading_of_the_new`, `jb_other_history`,
  `jb_unscoped_nest_false` (the target does not print them).
- `SimplifyBindingMachineSpec.v`: `DA.add_variable` and
  `DE.add_variable`; definitions that the statements take; no statement
  of a theorem.
- `SimplifyBindingStatesProofs.v`: `DA.add_variable` and
  `DE.add_variable`; theorems `texts_give_binding_claims`,
  `port_binding_text_claims_iff`, `text_held_laws_give_two`,
  `port_definition_joined_iff`, `definitions_give_joined`,
  `text_env_carried`, `add_variable_starts_carried`,
  `add_variable_starts_states`, `binding_machine_statement_iff`,
  `state_laws_give_type_env`, `add_variable_starts_fifteen`.
- `SimplifyBindingStatesSpec.v`: `DA.add_variable` and
  `DE.add_variable`; the statements of the theorems of
  `SimplifyBindingStatesProofs.v`.
- `SimplifyBlockSetBoundMachineSpec.v`: `simplify_block_set` and
  `DA.add_variable`; definitions that the statements take; no statement
  of a theorem.
- `SimplifyBlockSetBoundStatesProofs.v`: `simplify_block_set` and
  `DA.add_variable`; theorems `as_text_gives_landed`,
  `port_block_set_claims_iff`, `block_access_gives_claims`,
  `block_set_inputs_read_of_text`, `block_set_machine_iff`,
  `block_set_bound`, `block_set_binds_scoped`,
  `block_set_bound_machine`.
- `SimplifyBlockSetBoundStatesSpec.v`: `simplify_block_set` and
  `DA.add_variable`; the statements of the theorems of
  `SimplifyBlockSetBoundStatesProofs.v`.
- `SimplifyDefinitionsMachineProofs.v`: shared (claims: defining a
  variable, result flags); theorems `gfive_give_joined`.
- `SimplifyDefinitionsMachineSpec.v`: shared (claims: defining a
  variable, result flags); the statements of the theorems of
  `SimplifyDefinitionsMachineProofs.v`.
- `SimplifyDefinitionsStatesProofs.v`: shared (claims: defining a
  variable, result flags); theorems `var_reads_after_iff`,
  `definition_five_give_joined`, `port_definitions_claims_iff`,
  `port_result_flags_claims_iff`.
- `SimplifyDefinitionsStatesSpec.v`: shared (claims: defining a
  variable, result flags); the statements of the theorems of
  `SimplifyDefinitionsStatesProofs.v`.
- `SimplifyFullyPremisesMachineSpec.v`: shared (three premises of the
  Let form); definitions that the statements take; no statement of a
  theorem.
- `SimplifyFullyPremisesStatesProofs.v`: shared (three premises of the
  Let form); theorems `result_names_ok_iff`,
  `kept_by_add_variable_gives`, `uses_kept_by_binding_after`,
  `port_fully_premises_iff`, `fully_gives_landed`.
- `SimplifyFullyPremisesStatesSpec.v`: shared (three premises of the Let
  form); the statements of the theorems of
  `SimplifyFullyPremisesStatesProofs.v`.
- `SimplifyMutableLoadBoundMachineSpec.v`: `simplify_mutable_block_load`
  and `DA.add_variable`; definitions that the statements take; no
  statement of a theorem.
- `SimplifyMutableLoadBoundStatesProofs.v`:
  `simplify_mutable_block_load` and `DA.add_variable`; theorems
  `mutable_load_claims_iff`, `landed_give_load_claims`,
  `load_inputs_read_of_text`, `load_machine_iff`, `mutable_load_bound`,
  `mutable_load_binds_scoped`, `mutable_load_bound_machine`.
- `SimplifyMutableLoadBoundStatesSpec.v`: `simplify_mutable_block_load`
  and `DA.add_variable`; the statements of the theorems of
  `SimplifyMutableLoadBoundStatesProofs.v`.
- `SimplifyPhysBoundMachineSpec.v`: `simplify_phys_equal` and
  `DA.add_variable`; definitions that the statements take; no statement
  of a theorem.
- `SimplifyPhysBoundStatesProofs.v`: `simplify_phys_equal` and
  `DA.add_variable`; theorems `binds_text_gives_landed`,
  `type_this_bool_gives`, `port_phys_bound_claims_iff`,
  `groups_give_phys_bound_claims`, `phys_inputs_read_of_text`,
  `phys_bound_machine_iff`, `phys_equal_bound`,
  `phys_equal_binds_scoped`, `phys_bound_machine`.
- `SimplifyPhysBoundStatesSpec.v`: `simplify_phys_equal` and
  `DA.add_variable`; the statements of the theorems of
  `SimplifyPhysBoundStatesProofs.v`.
- `SimplifyPhysEqualJointExample.v`: `simplify_phys_equal`; an example
  on a made-up machine; theorems `pe_state_laws`, `pe_claims`,
  `pe_premise_holds`, `pe_maker`, `pe_answers_of_the_new`,
  `pe_new_not_held_before`, `pe_old_reads_the_same`,
  `pe_native_reading_of_the_new` (the target does not print them).
- `SimplifyPhysEqualMachineProofs.v`: `simplify_phys_equal`; theorems
  `port_phys_equal_claims_iff`, `port_phys_equal_start_iff`,
  `port_phys_equal_premise_iff`, `machine_statement_iff`,
  `phys_equal_right_machine`.
- `SimplifyPhysEqualMachineSpec.v`: `simplify_phys_equal`; the
  statements of the theorems of `SimplifyPhysEqualMachineProofs.v`.
- `SimplifyPhysEqualStatesProofs.v`: `simplify_phys_equal`; theorems
  `phys_equal_right_states`.
- `SimplifyPhysEqualStatesSpec.v`: `simplify_phys_equal`; the statements
  of the theorems of `SimplifyPhysEqualStatesProofs.v`.
- `SimplifyPhysFullyMachineSpec.v`: `simplify_phys_equal`; definitions
  that the statements take; no statement of a theorem.
- `SimplifyPhysFullyStatesProofs.v`: `simplify_phys_equal`; theorems
  `phys_fully_machine_iff`, `phys_equal_bound_fully`,
  `phys_equal_binds_fully_states`, `phys_fully_machine`.
- `SimplifyPhysFullyStatesSpec.v`: `simplify_phys_equal`; the statements
  of the theorems of `SimplifyPhysFullyStatesProofs.v`.
- `SimplifyReturnsAsTextProofs.v`: shared (form: a call returns as its
  text); theorems `bs_returns_as_text_iff`.
- `SimplifyReturnsAsTextSpec.v`: shared (form: a call returns as its
  text); the statements of the theorems of
  `SimplifyReturnsAsTextProofs.v`.

## How it is checked

    make against-model MODEL=ROOT        (in the port's folder)

`ROOT` is the root of a tree of this repository in which `make -C rocq
all` has run: the model's compiled files are read there. Nothing of the
model is compiled, and nothing is written in that tree. `ROOT` may be a
name from the port's folder: the tool makes one absolute name of it
first, reads the model by that name only, and prints it. The target makes
first what is missing or old of the port's real build (`make real`), then
compiles the files of this folder under `_build/against_model/`. For
each theorem of a file `FooProofs.v` Rocq checks that it proves the
statement of the Spec file that its line names. The target prints of
each of them its statement's name, its WHOLE STATEMENT with the
definitions of the Spec files unfolded (the contracts stand in it as
premises), and what it rests on (`Print Assumptions`). Where it asks
Rocq, the target writes each name whole, from the library
(`SimplifyPortAgainstModel.FooSpec.STATEMENT`), and imports no file of
this folder. And Rocq writes every name of what it prints in full
(`SimplifyPortAgainstModel.FlambdaPortIntArithTableSpec.Num.t`,
`SimplifyPort.decl.Simple.t`, `Corelib.Init.Datatypes.list`): the next
paragraph. The same text is
kept in `_build/against_model/THEOREMS.txt`. The target also prints the
commit of the two trees that it reads, and whether either has a change
that is not committed. It does not know whether the model's compiled
files are of the model's `.v` files. `../tools/against_model.sh` says
how, which statuses of its commands decide what, and what it does not
judge.

NOTHING OF A STATEMENT IS CUT IN THAT TEXT. Rocq's printer writes three
dots in the place of what is nested deeper than its flag `Printing
Depth` allows (50, if nothing sets it). The target sets the flag to
100000 where it asks, and it STOPS, with a message, if a line of what
Rocq printed has three dots: so that each statement is printed whole is
the result of a command, and not of a reading. It goes on only if
`grep`, asked to count those lines, ends with the status that says that
there is none AND writes the count 0.

HOW A NAME IS WRITTEN IN THAT TEXT: IN FULL. The target sets Rocq's
flag `Printing Fully Qualified` where it asks. Every name is then
written with its library, its file and its modules:
`SimplifyPort.decl.Simplified_named.create` is the declared function,
`SimplifyPort.Simplified_named.create` is the port's text of it, and
`Corelib.Init.Datatypes.list` is Rocq's type of lists.

WHY. Without the flag Rocq writes a name with the fewest words that tell
it from the other names that are loaded, and the target then loaded
every Spec file of this folder before it printed a theorem (what it
loads now: HOW LONG IT TAKES, below). So the text of a theorem
changed when a new file of the folder loaded a file that the older ones
did not. It happened once: when
`FlambdaPortIntArithOtherSideResultSpec.v` came, which loads the ported
`Simplified_named.v`, 7 of the 30 theorems that were here printed, in 27
lines in all, `decl.Simplified_named.` where they had printed
`Simplified_named.`, and no file of theirs had been touched. In a text
of before that file, `Simplified_named.X` is the declared one; in a text
of after it and before the flag, it is the ported one.

WITH THE FLAG THE TEXT OF A THEOREM IS NOT TO DEPEND ON WHICH OTHER
FILES ARE LOADED. WHAT WAS TRIED when the flag came, on the 37 theorems
of that day: (1) the 30 theorems of the five pairs of files that were
here before `FlambdaPortIntArithOtherSideResultSpec.v` print the same
text, line for line, with that file loaded and without it; (2) each of
the 37 prints, word for word, the text that it printed without the flag,
with each name written longer: the name of before is the end of the name
of after, and Rocq, asked in the same place for the name of before
(`Locate`), answers the name of after. THAT IS A TRIAL OF ONE DAY'S
FILES, and no proof about Rocq's printer.

ONE THING TO KNOW: a name is written as the file that it comes from has
it. Where a Spec file reaches a declared entry through a short name that
it gives to a module (`Module Named := SimplifyPort.decl.Flambda.Named.`
in `FlambdaPortIntArithInvalidSpec.v`), the text has
`SimplifyPortAgainstModel.FlambdaPortIntArithInvalidSpec.Named.create_simple`,
and the line of the Spec file says which module that is.

FROM WHICH COMMIT TWO TEXTS OF THE TARGET CAN BE COMPARED LINE FOR LINE:
from the commit that set the flag (the commit that brought this
paragraph). A text that the target printed before it has short names. Do
not compare it line for line with a later one: print both with the tool
of the later commit, or compare word for word as in (2).

THE TARGET IS NOT A PART OF `make`, of `make check` or of
`../tools/gate.sh`. The port's gate does not need the model. A commit
that changes this folder is checked by this target against a built model.

HOW LONG IT TAKES, AND WHAT THE TARGET LOADS. For each file FooProofs.v
the target has Rocq compile a file of sentences. UNTIL THE COMMIT THAT
BROUGHT THIS PARAGRAPH that file required every Spec file of the folder
(176 of them at that commit, two of them long lists of calls). NOW it
requires the local Spec files named by `rocq dep -sort` for that Proofs
file, and the Proofs file itself. The selected proposition definitions
are those of the listed Spec files. In the reported run the 126 check
files selected from 1 to 62 Specs each, and the 657 theorems printed the
same bytes as before. This is not a general proof about Rocq's printer.
An omitted Spec that Rocq still loads CAN otherwise go unnoticed and
leave a used definition folded. AFTER successful compilation of the
check file, the script reads recognized Spec names from Print Libraries
and rejects an unlisted name with status 2; it also rejects absence of
the own Spec name (`../tools/against_model.sh`, step 5). Earlier errors
can stop the run first. The parser expects the current library-name
format and ignores other lines: the own-name check does not validate
every line or format. No test shows that every listed Spec was needed.

THE TIMES, with the port's real build already made, each as it was
measured. BEFORE THAT COMMIT: 42 minutes 17 seconds, when the commit
before it was checked before it landed: a run of the whole target in a
new work tree of that commit, after the real build was made there. WITH
IT: 26 minutes 30 seconds, ONE RUN IN SCRATCH BEFORE THE COMMIT: the
whole target in a work tree of the commit before, with the script of
the commit that brought this paragraph, but for lines of comments,
after the real build was made there, on the same machine at another
hour and under another load. In that run the files compiled in about
21 minutes (the commit does not change that step), and the check of
the theorems took about 6 minutes.

WHAT `Print Assumptions` SHOWS of the two theorems today: eight names,
all parameters. Seven are declared entries of `decl/`: the type `Num.t`
and the four functions of the table above; `standard_int_kind` of
`Number_adjuncts.For_tagged_immediates`, which one place of the table
names in an answer; the type `Target_system.Machine_width.t`. One is of
the kit: `ocaml_state`. The model's `int_arith_identities` is closed under
the global context.

## For the writer of the next file

- THE NAMES. `FooSpec.v` and `FooProofs.v`, both in this folder. The
  library is `SimplifyPortAgainstModel`: `From SimplifyPortAgainstModel
  Require Import FooSpec.` The port's real build is `SimplifyPort`, as
  everywhere. The model's libraries have the names of the model's
  `_CoqProject`.
- A THEOREM of a Proofs file is one line, `Theorem NAME : STATEMENT.`,
  where `STATEMENT` is a definition of the Spec file. The target reads
  that line, and Rocq checks that the theorem
  `SimplifyPortAgainstModel.FooProofs.NAME` proves the statement
  `SimplifyPortAgainstModel.FooSpec.STATEMENT`. The names are whole, and
  the target imports no file of this folder where it asks: a Proofs file
  that defines the statement's name again, or that has a module of the
  name `FooSpec`, does not change what is checked and printed. A helper
  is a `Lemma`; so is a result inside a module or a functor of a Proofs
  file.
- A SPEC FILE HAS NO MODULE OF ITS OWN (`Module X.` .. `End X.`): the
  target stops at one. It unfolds the definitions of propositions of the
  Spec files by their whole names
  (`SimplifyPortAgainstModel.FooSpec.NAME`). A short name for a module
  (`Module X := Y.`) is none.
- THE HEAD of a Spec file names the model's file and statement that it
  is about, the bridge that it uses, and what the statement does not say.
- A LOCAL FUNCTION OF THE COMPILER of which a statement must speak is,
  in the port, a definition of its module with a name by the port's rule
  (`../GUIDE.md`, section 5; the table of `../README.md`; the mark
  `PORT-GAP(named)` in the ported file), and the function around it
  calls that definition. Ask the owner of the port for the definition,
  and name it in the statement. Do not write lines of a ported file
  again in this folder. Where the port's functor defines a type, name
  the function at the port's own module (as
  `Binary_int_arith_tagged_immediate`), and do not apply the port's
  functor again in a statement: the new application has another type.
- A FOLD THAT A PORTED FUNCTION WRITES WITH ITS STEP INSIDE IT (the fold
  of pairs of `simplify`): do not write the step again in a proof. A
  lemma for any fold, any step and any first accumulator takes both
  from the goal (`fold_of_one_element` of
  `FlambdaPortIntArithBothKnownProofs.v`, for the rule of the fold at
  the list of one element).
- A CASE OF THE COMPILER THAT A STATEMENT NAMES (a machine width): where
  `../decl/` declares the type without its constructors, the statement
  has an equation with a maker that the generator declares for the
  statements (`makers_for_statements`; `../decl/README.md` has the
  rule). Rocq knows the type of the maker and no more. Say in the Spec
  file that the equation is about the value that the reader gives, and
  what it does not fix.
- A PROPOSITION THAT HAS VARIABLES (a contract over a reading that the
  reader gives) is a definition in a `Section` of the Spec file. A
  STATEMENT is after the section, at the left margin, and binds what
  the section's variables were: the target asks Rocq for a goal of the
  statement, which has to be a proposition by itself.
- A NAME OF THE MODEL is written with its file (`FlambdaModel.Let`,
  `FlambdaTypingEnv.Typing_env.t`), and that file is required and not
  imported, where the model and the port have one short name for two
  things (`Simple`, `Invalid`, `Typing_env`).
- A THEOREM'S LINE is one line: choose names that keep it within 80
  columns.
- WHERE THE SHAPE OF THE RESULT DOES NOT SELECT A CASE, a premise of the
  case says what a call of the port's own function returns (the table's
  answer, in `FlambdaPortIntArithOtherSideSpec.v`). Say in the head why
  the result does not select it, and do not say that it cannot with
  other contracts.
- A CONCLUSION WITHOUT A STATE AND WITHOUT THE RESULT, under
  `if_returns`, says: if some run returns, the conclusion holds. Say in
  the head what the run is there for.
- A NAME OF A PROOFS FILE OF THE MODEL in a proof of this folder
  (`type_simple_in_term_alias`, in
  `FlambdaPortIntArithOtherSideProofs.v`). No statement names it. The
  head of the Spec file says that the lemma has no statement in a Spec
  file of the model. If the model changes that name, this target fails,
  and nothing else here shows it.
- TWO NOTATIONS `let* x := m in k`. The port's kit has one and the model's
  `OxCamlOption` has another, at another level. Rocq refuses to import
  both in one file. Import the kit; of the model, import what does not
  export that notation, and only require the rest.
- `Add` is the list's with the kit imported: write a constructor of the
  model with its module (`Model.Add`), and one of the port with its own
  (`P.Add`).
- DO NOT GIVE A SHORT NAME TO A WHOLE PORTED FILE (`Module X :=
  SimplifyPort.Simplify_binary_primitive.`): Rocq then copies the file's
  functors (17 seconds and 4.7 megabytes in the compiled file, when it was
  tried). A short name for one module of it is cheap.
- `decl/` has a file with the name of each ported file. Write a name of a
  ported file from `SimplifyPort`.
- A CLAIM ABOUT A FUNCTION OF OCaml'S STANDARD LIBRARY. Look in
  `../contracts/` first. Where a contract says that the function runs as
  a text, what the text returns is a lemma of that file, and the
  statement takes the CONTRACT as its premise. Write a claim of its own
  only for what no contract has, and say in the head what evidence it
  has.
- The target refuses a line that begins `Axiom`, `Parameter`,
  `Conjecture` or `Admitted`, and the word `admit`, also in a comment.
  That is a rule of lines and words. It does not show that a file takes
  nothing without a proof: the reader of the file does, with the list
  that `Print Assumptions` prints.
