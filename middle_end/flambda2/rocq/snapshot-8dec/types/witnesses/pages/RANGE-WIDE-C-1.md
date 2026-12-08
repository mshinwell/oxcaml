# The range with the shape: piece C. The range crosses `%untag_imm`

B2S, 8 December. Marks: (C) compiled, (R) read, (L) another member's,
(N) not done. Pieces A and B: `RANGE-WIDE-A-1.md`, `RANGE-WIDE-B-1.md`.

## What is proved (C)

`b2/range-wide-c/NumbersInRange.v` (3119 lines) and `RangeJoinOneUse.v`
compile on B6's tree (the model with the turns) from clean through
the gate (`all.sh`, `all.out`). The audit has 62 of 62 "Closed under
the global context"; no log has "Axioms"; no `Admitted`.

1. THE FORM. `storable` has one disjunct more, at its end:
   `exists s : simple, ty = tag_immediate (alias_type_of (Naked_number
   Kind_naked_immediate) s) /\ simple_in_range s = true`.
   `type_numbers_in_range`, `env_numbers_in_range` and `ranged` keep
   their text.
2. THE 22 THEOREMS OF DRAFT 29 KEEP THEIR STATEMENTS, byte for byte
   (`statements.out`), and are proved with the form. Among them
   `meet_numbers_in_range`, `add_equation_numbers_in_range`, the two
   provers of the tagged immediates, and `find_numbers_in_range`.
   Their premises are those of draft 29: the aliases are consistent;
   with the flag of the binder's type, `joins_two_of_nothing`.
3. TWO CREATOR LAWS MORE, with B1's names and statements:
   `tagged_immediate_alias_to_numbers_in_range (u : variable)` and
   `tag_immediate_of_alias_numbers_in_range (s : simple)`, the second
   under `simple_in_range s = true`.
4. `meet_expanded_head_keeps_ranged`: under the premise on the join,
   `keeps_ranged (Meet.meet_expanded_head join choices fuel)`, by
   induction on the fuel. It replaces `meet_expanded_head_keeps_shapes`,
   which is false with the form.

So the lead's two statements hold of this witness: the shape that
`%untag_imm` gives for u has its numbers in range (item 3), so the
meet of a type in range with it keeps the range (item 2); the same
for an equation of the type that `%tag_imm` gives for a simple.

## The pairs of heads of values (C)

Left: `any_tagged_immediate` (A), a tagged set (S), the binder's type
(B), the form (T). Right: these, null (N), one tagged immediate in
range, which is T of a constant.
- A, S, B against A, S, B, N: draft 29's proof, the typing
  environment is kept (`meet_expanded_head_steady`).
- T against A, B, N, and A, B against T: no meet of two types is
  called; the environment is kept (`meet_alias_head_kept`).
- S against T, T against S, T against T: the meet of two types of
  which one is an alias type; the environment CHANGES, the range is
  kept, the answer is an input (`meet_tagged_heads_added`, piece B).
No pair answers a new head that is not of a form.

## What changed for a reader of the file

Against piece B (`C.diff`): 434 lines new, 70 gone. `storable`,
`shape_cases` and `right_cases` changed; `meet_expanded_head_keeps_shapes`
is gone; 11 names are new. Against B6's port of draft 29: 1301 lines
new, 208 gone; 81 statements the same; 3 changed; 8 gone; 51 new.
`make_c.py` makes the file from piece B. In RangeJoinOneUse.v
(`make_join.sh`: B1's `port_join.py` (L), then one case in
`project_nothing`): 35 of 36 statements the same.

## For the tip's copy (R; B1 compiles it)

Piece C does not touch Section Equation. `make_c.py` replaces exact
texts outside it, so it should run on the tip's copy of piece B as it
is. The line of `project_nothing` is in `make_join.sh`.

## What this does not say

- The witness stays narrow: a block or a boxed number is no form.
- Where the model answers no value (`None`) nothing is claimed. One
  such place is new (R): a name that stores the form of a constant
  that is not a naked immediate (`must_be_singleton` has no answer).
- (N) The other files of the witness on B6's tree (the Model file and
  those after it), B6's JoinOneUse.v against these files, and the
  table of the two copies: the next seal.
