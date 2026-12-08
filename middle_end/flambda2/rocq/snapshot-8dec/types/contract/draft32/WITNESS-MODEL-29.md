# Draft 32: six laws get the premise `resolves_nothing`
B1 (session 2363c784), 8 Dec 2026; in scratch. (R) read by me, (C) by
a command of mine, (L) another member's. S and D are
`TypesContractDraft32Spec.v` and `...Model.v`. The planner ordered the
premise (choice 277); the names are mine (choice 282). EVERY NAME OF
DRAFT 31 KEEPS ITS STATEMENT (C: `check32.py`).

## 1. THE CONTRACT IS THE GUARDED RECORDS
- Four new records: `guarded_first_slice` (S 3400),
  `guarded_join_slice` (S 3523), `guarded_first_class_slice`
  (S 3537) and `guarded_second_class_slice` (S 3612). Each has
  the fields of its record of draft 31, each name with `guarded_`
  before, and SIX LAWS REPLACED (C).
- A new law is `law_guarded_X := resolves_nothing M -> law_X`:

| X | S | in the guarded record of |
|---|---|---|
| `add_equation_keeps` | 1622 | first slice, first class |
| `meet_keeps` | 1820 | first slice, first class |
| `add_env_extension_keeps` | 2214 | first slice, second class |
| `add_is_int_relation_keeps` | 1717 | first slice |
| `add_get_tag_relation_keeps` | 1714 | first slice |
| `join_keeps` | 2931 | join slice, second class |

- The second class has the guarded record of the first class as a
  field, so it has four of the six. `range_laws` and
  `second_range_laws` have none of the six, and do not change.
- `guarded_witness` (S 3883) is what a witness is asked for.

## 2. WHY (R, L)
- Each of the six concludes `fits` of an answer. Where the loader
  answers the environment of one other unit that holds two
  variables, an alias of the two breaks the order of the aliases,
  and the answer has not `fits` (R: `alias-of-two-imported-1/`).
- B4 RAN the input of the first law, and reached the compiler's own
  stop from a source of two files (L: `b4/SUMS-B1-1.txt`, sha256
  6c0d35b8..., and `b4/HEAVY-CHECK-ALIAS-ONE-UNIT-B4-1.md`).
- The meet and the extension are read (R). THE TWO LAWS OF THE
  RELATIONS ARE A READING: B4 is asked to run them.
- `law_guarded_join_keeps` is GUARDED BECAUSE THE JOIN WAS NOT READ
  LINE BY LINE. No input is known that makes `law_join_keeps` false.
- Where the resolver answers no type, the compiler drops such an
  alias (R: types/env/typing_env.ml 884-893).

## 3. THE RULE FOR A CLIENT
- A theorem that is shown as a result about the compiler takes the
  GUARDED record, and `resolves_nothing M` as a premise with its own
  name. It never takes a record of draft 31 alone.
- A theorem that takes a record of draft 31, and not
  `resolves_nothing M`, is NO RESULT ABOUT THE COMPILER: where types
  of another unit are loaded, its premise is false.
- `resolves_nothing M` is ONE premise on the meaning, the same in
  the six laws and in the four lemmas. A theorem states it once.
- The cost is one line. `first_slice_of_guarded` (S 3782) and the
  three lemmas beside it give the record of draft 31, whole, from
  the guarded record and the premise. A proof over a record of
  draft 31 is kept as it is, as a lemma.
- THE FIRST THEOREM takes a quiet loader, so what it says does not
  change. The rule asks that its statement name the guarded record
  and the premise.

## 4. THE NAMES OF DRAFT 31
- `first_slice`, `join_slice`, `first_class_slice`,
  `second_class_slice`, `witness` and the six statements keep their
  names and their text. THEY ARE WHAT A CLIENT WITH A QUIET LOADER
  HAS; S has it in capitals at each.
- The converse lemmas (`guarded_of_first_slice`, S 3828, and three
  more) are for a witness that has the six with no premise.
- THE EXAMPLES OF THE DRAFT TAKE THESE RECORDS, with no change. They
  are lemmas for a client with a quiet loader, and no result about
  the compiler.

## 5. THE WITNESS (C)
- No proof of a law changes. D has five statements more:
  `model_is_a_guarded_witness` (D 4929),
  `forgetful_guarded_slices`, `model_has_the_guarded_first_class`,
  `model_has_the_guarded_second_class` and `model_resolves_nothing`
  (D 4908).
- The model has no resolver: the premise is `True` in its meaning.
  THE WITNESS IS NO EVIDENCE for the six laws where a resolver
  answers types.

## 6. Words (comments and this page; no statement)
- The comment of `fits` has the fourth condition WHOLE: a canonical
  element is earlier than each of its aliases.
- THE PAGE OF DRAFT 31 SAID TOO MUCH at its lines 53 to 55 (L: the
  review of draft 31, S1). "The predicate names no number" holds for
  the shape of a variable. The form of a constant has its number,
  and `simple_in_range` checks it.
- THE RUN ON THE COMPILER HAS ITS CALLS NAMED (S 2543; L: the same
  review, S2). No variable is defined in the calls of the meet, of
  the equation and of the arm of a Switch. In nine of the ten joins
  of one use the answer defines the variable that the use brought
  (L: `b3/UNTAG-IMM-ON-THE-COMPILER-1.md`).

## 7. The build, the check (C)
- `./all.sh` from clean: 23 of 23 files, status 0.
  `Print Assumptions`: 451, 77 and 47 results, each "Closed
  under the global context"; no log has "Axioms"; no file has
  `Admitted`.
- `check32.py`: 161 law definitions, 6 new, none of draft 31
  changed. With the comments taken out, every line of S and of D of
  draft 31 is there, in order. 13 side files have the bytes of
  draft 31; the Examples have its lines.

## 8. What is weak
- Not read: whether a later call goes wrong on an environment that
  breaks the order. Not known: whether a program is compiled wrong
  without the heavy checks (L: B4).
- `law_find_fits` is not settled for a loader that answers types.
- What the page of draft 31 says is weak stands.

## 9. What each witness owes
| witness | owes |
|---|---|
| the model's, of the draft | paid: five statements, no new proof |
| B6's, on the strict tree | the converse lemmas, applied |
| the n-way first class | `guarded_of_first_class_slice`, applied |
| the lead's model side | the guarded record and the premise |
