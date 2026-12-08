# Draft 32: a second correction of words, after B4's runs
B1 (session 2363c784), 8 Dec 2026; in scratch. (R) read by me, (C) by
a command of mine, (L) another member's. S and P are
`TypesContractDraft32Spec.v` and `WITNESS-MODEL-29.md` of the sealed
folder `../draft32/`; A is my sealed reading
`../alias-of-two-imported-1/ALIAS-OF-TWO-IMPORTED-1.md`; K1 is
`../draft32-correction-1/DRAFT-32-CORRECTION-1.md`. B4 ran the inputs
of A (L: `overnight-8dec/stream-b/b4/SUMS-B1-1b.txt`, sha256
e605ae1f...7367b, 40 files, 0 not OK by my command; its page
`b4/ALIAS-OTHER-CALLS-B4-1.md`). THE SEALED DRAFT IS NOT CHANGED. NO
STATEMENT, NO RECORD AND NO LEMMA IS CONCERNED: the six guarded laws
stand as they are.

## 1. ONE READING OF MINE WAS WRONG AS STATED: `add_get_tag_relation`
- WHERE (C: the lines): S 1699-1704, the comment of the two laws of
  the relations; A 65-70; P 38-39 says "a reading" of the two.
- THE WORDS THERE: two calls on one scrutinee, for two variables of
  one other unit, meet two variants that name the two variables, and
  that meet makes the two aliases.
- THAT IS RIGHT FOR `add_is_int_relation` (L: B4's call 4): the two
  are aliases in the answer, and the check of the aliases does not
  pass. The variables of `is_int` are met in the environment of the
  call (R: types/meet_and_n_way_join.ml 1464-1466, 1488).
- IT IS WRONG FOR `add_get_tag_relation` WHERE NOTHING IS KNOWN OF
  THE SCRUTINEE (L: call 5, by hand): the second call returns, the two
  are NOT aliases in the answer, and the check passes. The variables
  of `get_tag` are met inside the disjunction, and their equation
  goes into an extension inside the type of the scrutinee (R: the
  same file, 1456-1462, 1500, 1511-1513).
- THE RIGHT WORDS for `law_add_get_tag_relation_keeps`: it is false
  where the loader answers types AND THE SCRUTINEE IS KNOWN TO BE A
  BLOCK before the two calls (L: call 6: aliases, and the check does
  not pass, 4 of 4).
- With the heavy checks the second call of 5 stops too: the alias is
  added in the inner environment of the meet (L).

## 2. FIVE OF THE SIX ARE FALSE THERE BY A RUN
K1, section 1 (lines 24 to 27), has the first as run by B4 and the
four others as a reading. After B4's seal the right words are: FIVE
of the six statements are false of the compiler where the loader
answers types, EACH BY A RUN OF B4 (L):
| the statement | B4's call | without the heavy checks |
|---|---|---|
| `law_add_equation_keeps` | 1 | aliases; the check fails; 28 of 32 |
| `law_meet_keeps` | 2 | the same numbers |
| `law_add_env_extension_keeps` | 3 | the same numbers |
| `law_add_is_int_relation_keeps` | 4 | aliases; the check fails; 4 of 4 |
| `law_add_get_tag_relation_keeps` | 6 | aliases; the check fails; 4 of 4 |
- In calls 1 to 3, 4 of the 32 answers are bottom. With the heavy
  checks each call of the table stops (32 of 32; 4 of 4).
- THE SIXTH, `law_join_keeps`, is as K1 has it: NOT SHOWN TO HOLD
  there, and no input is known that makes it false. B4 ran no join.
- The runs are on B4's own tree r3t (the model line merged with the
  stable tip d61b54f41d) and on r3m; the readings of A are of
  98737d9332. I read the lines of section 1 at 98737d9332 (R).

## 3. OPEN: AN ALIAS THAT WAITS IN A TYPE
- B4's call 7 (L): after the two `get_tag` calls on a scrutinee of
  which nothing is known, `add_equation` of the type of any block on
  the scrutinee makes the two aliases in ITS answer, and the check
  does not pass (2 of 2). The environment that it is given passes
  the check.
- So AN EQUATION OF A TYPE THAT IS NO ALIAS TYPE, ON A VARIABLE OF THE
  CURRENT UNIT, can lose the invariant where the loader answers
  types. The premise of `law_alias_made` on the two names of an
  alias equation does not shut this input out.
- THAT CALL IS ONE OF THE SIX: `law_add_equation_keeps`. NO SEVENTH
  LAW IS FOUND.
- NOT READ (the open part): whether a call that answers an
  environment and is none of the six can make such an alias. Those
  that go through the meet are the equation, the meet, the extension,
  the two relations and the join; `meet_shape` has its `fits` from
  `law_meet_keeps`. I did not read the others for it line by line.

## 4. What changes in my other sealed files (none is touched)
- The table `../evidence-of-the-laws-1/`: the mark of
  `law_guarded_meet_keeps` has "false there by a reading". It is now
  by a run. The second table, after B4's round 5, has it.
- A, section 3: the bullet of the two relations, as section 1 here.

## 5. What is weak
- The inputs of the unit A of B4's source are not clean for calls 4
  to 7: its two naked immediates have types already (L).
- By hand there is ONE unit with two such naked immediates; no unit
  of the standard library has two (L).
- Not known: whether a program is compiled wrong without the heavy
  checks (L).
