# Draft 31: the range crosses `%untag_imm` and `%tag_imm`
B1 (session 2363c784), 8 Dec 2026; in scratch. (R) read by me, (C) by
a command of mine, (L) another member's, (N) not checked by me. S and
D are `TypesContractDraft31Spec.v` and `...Model.v`; N is
`NumbersInRange.v`. The planner ordered what the draft has; choices
272, 273 and 276 are mine. NO STATEMENT OF A LAW OF DRAFT 30 IS
CHANGED.

## 1. THE RANGE NOW CROSSES THE TWO LETS
- `let u = %untag_imm o`: by `law_range_tagged_immediate_alias_to`
  (S 5211, new: the type that `tagged_immediate_alias_to` makes has
  its numbers in range, no premise), `law_meet_shape` and
  `law_range_meet`. The lemma is `meet_shape_in_range` (S 5576):
  where the numbers of the environment and of the type of o are in
  range and `meet_shape` answers an environment, the numbers of that
  environment are in range.
- `let x = %tag_imm n`: by `law_range_tag_immediate` (S 5224, new)
  and `law_range_add_equation`. The lemma is
  `tag_immediate_equation_in_range` (S 5354).
- The two laws are LAST in `range_laws`, which has 18 laws now.

## 2. THE LAW OF `tag_immediate` IS FOR AN ALIAS TYPE ONLY
- It says: the type that `tag_immediate` makes of the alias type of a
  simple IN RANGE has its numbers in range. Simplify gives the
  function the type of a simple in a term, which is an alias type (S,
  `tag_let_step`; simplify/simplify_unary_primitive.ml 208-216).
- FOR EVERY TYPE IN RANGE IT IS FALSE OF THE WITNESS (C:
  `RangeNotEveryType.v`, beside S): the unknown type of the naked
  immediates has the predicate, and the type that `tag_immediate`
  makes of it has not. That type is none of the forms that the
  witness lists.
- So the walk of a client must give `tag_immediate` an alias type.

## 3. A CLIENT OF THE FIRST RECORD ALONE
`law_range_meet` is in the SECOND record (`second_range_laws`). A
client that holds `range_laws` alone cannot cross the Let of
`%untag_imm`: it needs `law_range_meet` beside it. So
`meet_shape_in_range` takes the three laws one by one, and not a
record. The model has `law_range_meet` at both pairs of predicates
(D 4487). The Let of `%tag_imm` needs the first record only.

## 4. `RangeAtTheShape.v` IS NOT KEPT
Its first statement is `meet_shape_in_range`, with its text, proved.
Its second asked the law of `tag_immediate` of every type in range,
which is false of the witness (section 2);
`tag_immediate_equation_in_range` has it for an alias type.

## 5. THE WITNESS IS WIDER, AND STAYS NARROW (L: B2S; C: my port)
- ONE FORM MORE that a canonical name may store (N 189):
  `tag_immediate` of the alias type, at the kind of the naked
  immediates, of a simple in range. A block or a boxed number is
  still no form.
- At a name that stores the form the predicate names no number: THE
  NUMBER IS SAID AT THE VARIABLE, where the environment has it (L:
  B2S's seal 33).
- B2S proved it on the model with the turns in three pieces (L: its
  seals 34, 35 and 36). I ported each to the tip's model by a script; one
  block of Section Equation differs (`range-wide-tip-a-1`, `-b-1`,
  `-c-1`). N: 3026 lines, 1991 in draft 30. The 22 theorems
  of draft 30 keep their statements (C).
- `meet_expanded_head_keeps_shapes` is gone: a meet with the form may
  change the environment. `meet_expanded_head_keeps_ranged` takes its
  place. In RangeJoinOneUse.v one statement changes
  (`join_one_use_ranged`); the theorem that D uses keeps its own.
- D has two proofs more (D 4299, 4307). The model's
  `tag_immediate` answers at the kind of the naked immediates only.
- FOR THE COMPILER THE TWO NEW LAWS REST ON THE READING AT
  `range_meaning` (both predicates are true of every type), and on
  nothing more. The model's witness is no evidence for the compiler.

## 6. Words (comments and this page; no statement)
- THE REASON AT `law_tagged_immediate_alias_to_plain` HAS ITS DOMAIN
  (S 2444; L: the review of draft 30, its point S1). "No join inside
  the meet is reached" holds in a plain environment with a mild other
  type. Outside it the meet adds the extensions of the other type
  first, and a meet that such an extension causes can join (R:
  types/meet_and_n_way_join.ml 272-302, 350-356, 1442-1516). The law
  says of which class the type is, and no more.
- NO NEW LAW SAYS THAT A FUNCTION RETURNS. Four laws of the drafts
  before do (S 1007, 1009, 1015, 1024: `law_create_returns`,
  `law_unknown_returns`, `law_kind_returns`,
  `law_machine_width_returns`). The page of draft 30 said "no law".
- THE JOIN OF ONE PLAIN USE IS PROVED of the model with the n-way
  join inside the meet (L: B6's seal 73, `b6/JOIN-OF-ONE-USE-2.md`,
  `b6/join-of-one-use-proved/`): for a plain fork and one plain use
  the answer is plain, and a use that stores the shape is plain where
  its other types are flat. The page of draft 30 had three computed
  joins (seal 72) and "not proved".

## 7. The build, the check (C)
- `./all.sh` from clean: 23 of 23 files, status 0.
  `Print Assumptions`: 434, 77 and 47 results, each "Closed
  under the global context"; no log has "Axioms"; no file has
  `Admitted`.
- `check31.py`: 155 law definitions, 2 new, none changed;
  `first_slice` 104 laws and `first_class_slice` 66, as in
  draft 30; `second_range_laws` 8 and the first record. 12
  side files have the bytes of draft 30; the Examples have its lines.

## 8. What is weak
- No example crosses the two Lets with the range: the two lemmas are
  the evidence that the laws are enough.
- The wide witness is of the model. Where the model answers no
  value, nothing is claimed (L: `b2/RANGE-WIDE-C-1.md`).
- What the page of draft 30 says is weak stands, but for the two
  points of section 6.

## 9. What each witness owes
| witness | owes |
|---|---|
| the model's, of the draft | paid: two proofs; the wide range file |
| B6's, on the strict tree | the two proofs; B2S's file is its range |
| the n-way first class | nothing: the two laws are of the range |
| the second class | nothing more |
