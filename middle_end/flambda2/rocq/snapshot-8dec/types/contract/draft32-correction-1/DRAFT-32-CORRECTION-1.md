# Draft 32: two corrections of words
B1 (session 2363c784), 8 Dec 2026; in scratch. (R) read by me, (C) by
a command of mine, (L) another member's. S and P are
`TypesContractDraft32Spec.v` and `WITNESS-MODEL-29.md` of the sealed
folder `../draft32/`. The review of draft 32 (L:
`tmp/R6/types-contract-review/REVIEW-TYPES-CONTRACT-DRAFT-32.md`,
sha256 04dc7622...ac601) has 0 blocking points, two points of words
and five notes. THE SEALED DRAFT IS NOT CHANGED. This page has the
right words; the next text of the Spec has them. NO STATEMENT, NO
RECORD AND NO LEMMA IS CONCERNED.

## 1. FIVE STATEMENTS ARE FALSE; THE SIXTH IS NOT SHOWN TO HOLD
- WHERE THE WORDS ARE WRONG (C: the lines):
  - S 43-46, the head: "SIX OF THEIR LAWS ARE FALSE OF THE COMPILER
    WHERE THE LOADER ANSWERS TYPES".
  - S 3393-3394, the comment of the guarded records: "the six
    statements that are false of the compiler".
  - S 3336-3338, the comment of `second_class_slice`: "four of its
    laws are not laws of the compiler's library". One of the four is
    the law of the join.
  - P 49-51, section 3, the second bullet: "its premise is false".
- THE RIGHT WORDS. FIVE of the six statements are false of the
  compiler where the loader answers types:
  - `law_add_equation_keeps` (L: B4 ran the input);
  - `law_meet_keeps`, `law_add_env_extension_keeps`,
    `law_add_is_int_relation_keeps` and
    `law_add_get_tag_relation_keeps` (R: by a reading).
  THE SIXTH, `law_join_keeps`, IS NOT SHOWN TO HOLD THERE, and is
  guarded with the five. No input is known that makes it false.
- So `second_class_slice` has three laws that are false there, and
  one that is not shown to hold.
- For P 49-51: a theorem that takes `first_slice`,
  `first_class_slice` or `second_class_slice`, and not
  `resolves_nothing M`, has a premise that is false of the compiler
  where types of another unit are loaded. For `join_slice` alone the
  premise is not shown to hold there. In the two cases the theorem is
  no result about the compiler.
- "False of the compiler where the loader answers types" is: there
  is a loader and an input at which the statement fails. It is not:
  the statement fails at each loader that answers a type.
- RIGHT IN THE DRAFT (C): the comment at `law_join_keeps` (S
  2903-2906), the comments of `first_slice` (five), of `join_slice`
  (not shown) and of `first_class_slice` (two), and P 40-41.

## 2. "ANSWERS NO TYPE" IS TWO CASES
- WHERE THE WORDS ARE WRONG (C: the lines): S 1602-1605, in the
  comment of `law_add_equation_keeps`, and P 42-43. They say: where
  the loader answers no type for a name of another unit, an alias of
  two such variables is dropped.
- THE RIGHT WORDS (R: types/env/typing_env.ml 323-335, 884-893):
  - Where the resolver answers `None` for the unit, the alias is
    dropped (line 329; lines 888 to 892).
  - Where it answers an environment that does not bind the name,
    the compiler stops with an error (lines 330 to 335), and the
    call returns nothing.
  - In neither case does a call that returns answer the alias.
- The six guarded laws are laws of calls that return, so they stand
  as they are stated.
- RIGHT IN THE DRAFT (C): S 158-161 has "where the resolver answers
  no environment for that unit".

## 3. What the review found besides (L)
- No statement of draft 31 is changed; each guarded record has the
  fields of its record, in order, with the six laws replaced.
- The seven operations that are not guarded do not make the alias
  (`create`, `add_variable`, `add_symbol_definition`,
  `increment_scope`, `bump_current_level_scope`,
  `with_code_age_relation`, the empty extension).
- The model side may move to draft 32: the guarded record and
  `resolves_nothing M`, for the same meaning M, and the lemma once.
- The two points of words of draft 31 are mended in draft 32.

## 4. What stays open (L, R)
- The join is not read line by line: `law_join_keeps` is neither
  shown to hold nor shown to fail where types are loaded.
- `law_find_fits` is not settled for a loader that answers types.
- What a later call does on an environment that has lost the
  invariant is not read.
- Not known: whether a program is compiled wrong without the heavy
  checks (L: B4).
