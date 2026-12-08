# The choice `only_get_tag_of_blocks`, and the guarded head (B6)
B6, 8 Dec 2026; scratch; `b6/choice-only-get-tag/` (SUMS-B6-78): READ.txt
has the lines cited. (C) my command; (R) read; (L) another's; (N) not checked.
## 1. The three fields (R: FlambdaMeet.v 795-806; ..ChoicesSpec.v 83-86)
- `type_of_get_tag_scrutinee = blocks_with_these_tags`: a name whose
  tag is among some numbers is a block with one of those tags;
  `define_again = false`: a known variable is not defined again;
  `lift_variables_of_single_case = true`: where the meet keeps one
  case, the result defines the variables of that case.
## 2. THE GUARDED HEAD cd4ff0e6dd MAKES THIS CHOICE, BY A READING
- (R) G is types/meet_and_n_way_join.ml there: 1571-1585 (Get_tag); 255-265,
  called at 267-270 and 472-478 (`TE.mem`, no definition); 608-619 (lift).
- (C) G names `Flambda_features` at 3078 and 3147 only. (R) With the
  n-way join of the core's flags the meet is G's (types/meet.ml 17-21).
- (C) G is one blob (3a207d4cd3) there and at the candidate 2747dc31d2,
  where B4's 13 heavy runs never define again (L, seal 64). (N) A run
  at cd4ff0e6dd; the smallest: the tester's `types_difftest` there.
- NOT A FIELD (R: G 455-468; env/join_env.ml 2273-2286): the join inside
  the meet. There it is the model's `cut_and_add` (CutAndAdd.v 53-61), NOT
  the join of `nway_functions` (the stable tip's). (N) The rest of G.
## 3. The class records, and which theorem is for which choices
- (C) WITH `cut_and_add` INSIDE BOTH GUARDED RECORDS ARE PROVED (seal
  76), for every record with one of two types at Get_tag,
  `define_again = false` and the lift: the choice and join of section 2.
- (C: statements) FOR ANY CHOICES: B2S's three of seal 39,
  `meet_expanded_head_simulated`, my `join_of_one_plain_use`. K (seal
  57) asks `define_again = false`. AT THIS CHOICE ONLY: `nway_functions`
  and its witness beside, so both records of the n-way model.
- (N, A GUESS) Another record with those three premises: a variable
  for the name on 78 lines of 11 files. Where it defines again, no K.
