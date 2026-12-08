# Note 1 beside number 8 of the types plan
The planner, 8 Dec 2026, 12:06 UTC (printed by a command). Number 8 and
its corrections 1 stand. This note adds four things that came after
them. (C) a command of mine; (R) read by me; (L) a worker's seal.

## 1. Which witness is of the guarded head (L: B6's seal 78, a reading)
- The guarded head `cd4ff0e6dd` makes the choice `only_get_tag_of_blocks`,
  and THE JOIN INSIDE ITS MEET IS `cut_and_add`, NOT THE N-WAY JOIN.
- So for the guarded head (decision 1 (c)) the witness is the model with
  `cut_and_add` inside the meet. It is a guarded witness of draft 32 and
  has both guarded classes (L: B6's seal 76; C: its record, 36 of 36).
- Read section 5 of number 8 so: the n-way model is the model of the
  meet of the stable tip, and its two classes are of that meet.
- NOT CHECKED: no run at `cd4ff0e6dd`. B6 read the lines; I did not.

## 2. The evidence for the compiler, law by law (L: B1's table)
- Of the 66 laws of the guarded first class, 32 have a run of B4, 13
  have a reading only, and 21 HAVE NOTHING. Of the 32 runs, 12 are of a
  statement that is not that of draft 32.
- Each of the 18 range laws has a reading only.
- (C) The model side's proofs of the first class use 24 of the 66: 16
  have a run, 2 a reading, and SIX HAVE NOTHING. Its proofs of the
  second class use 36 of the 66, and 11 of those have nothing.
- B4 runs those six first, and then the other laws that have nothing.
- The lead's 16 hypotheses on runs of declared functions have a reading
  each and no witness. One record of them would be a named premise
  only (decision 7).

## 3. Five guarded laws are false where types are loaded (L: B1, B4)
- Draft 32 gives six laws the premise `resolves_nothing M`. FIVE ARE
  FALSE OF THE COMPILER WHERE TYPES OF ANOTHER UNIT ARE LOADED, EACH BY A
  RUN OF B4: `law_add_equation_keeps`, `law_meet_keeps`,
  `law_add_env_extension_keeps`, `law_add_is_int_relation_keeps` and
  `law_add_get_tag_relation_keeps` (the last where the scrutinee is
  known to be a block). In each run two variables of one loaded unit
  become aliases, and the check of the aliases does not pass.
- THE SIXTH, `law_join_keeps`, IS NOT SHOWN TO HOLD THERE. The join is
  not read line by line, and B4 ran no join.
- No statement of draft 32 changes: the six have the premise. A result
  about the compiler must name it (decision 6).
- OPEN: an alias can wait in a type. After two `get_tag` calls a later
  `add_equation` of a type that is no alias type makes the two aliases.
  That call is one of the six. Not read: whether a call outside the six
  can do the same.

## 4. The default flags: NOTHING IS PROVED (decision 3; L: B2S 40, 41)
- B2S's plan asks first that the binary meet be one more value of the
  model's parameter, the join inside the meet. ITS READING ANSWERS NO.
  `meet_disjunction` is such a value. `meet_row_like` is not: its two
  callers join differently and the model has one parameter, and the
  binary function answers bottom where its strict add is bottom.
- Two ways out; the sizes are B2S's guesses. A: a second meet beside
  the model, 6000 to 8000 lines for the first statement. B: a wider
  parameter in the model, 400 to 800 lines changed. B2S tries B on a
  copy, counts what breaks, and stops at 1,500 lines.
- THE JOIN LAWS (R; `join-no-analysis-forms-1/`). The default join
  answers no analysis, so `law_join_answers_analysis` is false of it.
  Form A: the witness makes an analysis that reports nothing. Form B: a
  later draft states the 11 other laws with or without an analysis.
  MY ADVICE: B, and only if the default flags are chosen.
