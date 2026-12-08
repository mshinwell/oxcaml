# The two laws of the aliases for the n-way model (B2S)
B2S (session a4d7ed2f), 8 Dec 2026; in scratch. (C) a command of mine;
(R) read; (L) another's sealed work; (N) not checked. Ordered by the
planner. Files: `b2/aliases-nway/` (SUMS-B2S-39). On draft 30, beside
B6's seals 74 and 75, which are not changed.
## 1. What is proved (C)
The model whose meet has its n-way join inside has `law_alias_made`
and `law_call_keeps_equal` (Spec of draft 30, lines 2174 and 2245),
WITH NO PREMISE. No statement of the Spec is changed.
- T1 (AliasesCarried.v, 456 lines). For ANY join inside the meet, any
  choices and any fuel, under one premise, the Model's functions and
  meaning have the two laws: `alias_made_where_carried`,
  `call_keeps_equal_where_carried`. THE PREMISE: every answer of the
  meet of expanded types has `aliases_carried` from the environment
  given. `aliases_carried` is B6's relation (HoldsAliasedMeet.v, line
  694): the call keeps the invariant `defined_known` and the aliases.
- T2 (AliasesCarriedNWay.v, 259 lines). With the model's n-way join
  inside (`model_join_scoped_envs`) the meet has the premise at every
  fuel, for ANY choices: `n_way_meet_aliases_carried`. So
  `n_way_alias_made` and `n_way_call_keeps_equal`: the two laws of the
  Model file's `n_way_functions` and `n_way_meaning`, for any choices.
- T3 (the same file). `nway_alias_made` and `nway_call_keeps_equal`:
  the two laws of `nway_functions` and `nway_meaning`
  (NwayFirstClass.v). `nway_model_has_the_second_class`: THE RECORD
  `second_class_slice` of those two, with no premise.
- The three files compile from clean. The audit closes 31 of 31, with
  no axiom; it checks six statements as they are written here
  (all.out, AuditAliasesNway.log).
## 2. How (C)
- The Model file proves the two laws where every answer of the meet is
  STEADY (`aliased_at_every_fuel`). The n-way join makes variables, so
  that meet is not steady. The two laws do not need a steady meet.
  B6's proofs (HoldsAliasedMeet.v, HoldsAliasedJoin.v) read the
  relation of the walk only through its part `aliases_kept`, and the
  walk of MeetEnvSteady.v is for any relation. T1 is those proofs
  with `aliases_carried` in the place of `steady_aliased`.
- T2 is an induction on the fuel. A step of the meet keeps the
  relation by B6's `meet_expanded_head_step_keeps_carried_where`
  (MeetStepCarried.v), which is for any relation. The join inside
  keeps it by B6's `join0_related` (HoldsAliasedJoin.v): the answer
  of the join is made from the environment given by definitions of
  variables and two calls of `Meet_env.add_env_extension`. Nothing is
  asked of the environments joined.
- WHY ANY CHOICES. B6's law of what is passed over needs
  `define_again choices = false`. Here that premise is not needed:
  the definition of a variable, known or not, leaves the aliases and
  the flag of bottom as they are (`define_in_types_aliases_carried`).
- T3. `nway_meaning` is the Model's meaning but for what is plain and
  what is mild; the two laws read neither. A call of the one is a
  call of the other by B6's `call_step_of_the_model`
  (NwayFirstClassNoPremise.v). The record is B6's
  `nway_model_has_the_second_class_under_two` (JoinOneUseProved.v)
  with its two premises paid.
## 3. What is whose
- (C) Mine: the 31 theorems and lemmas of the two files.
- (L) B6's, sealed, used as they are: the relation and its three laws
  (`aliases_carried_refl`, `aliases_carried_trans`,
  `add_variable_definition_carried`), the walk, `join_related`,
  `join0_related`, the step of the meet, `call_step_of_the_model` and
  the record under two premises. c.sh compiles only where each source
  of B6's two folders has the sealed bytes.
## 4. The size (C)
Said before the work: 500 to 600 lines. Done: 715 lines in the two
files, of which 99 are the comments at their heads; the audit is 98
lines. Nothing of B6's is changed.
## 5. The count of the laws (C, a script on the Spec)
`second_class_slice` has 41 fields: the record of the first class,
which has 66 laws, and 40 laws. All hold of `nway_functions` and
`nway_meaning` with no premise. B6's page PORT-DRAFT-30-1.md says
"102 of 104"; the two that it names as not proved are the two here.
(N) Why its count is 104 and mine 106.
## 6. Limits
- Draft 30 only; B6 carries it to later drafts. (C) In the Spec of
  draft 32 the two laws, `call_step` and `keeps_equal` have the text
  of draft 30.
- T3 is at the choices `only_get_tag_of_blocks`, those of
  `nway_functions`. T2 is for any choices.
- The records of the range and of the resolver are not touched here.
- (N) That the compiler's OCaml does as the model does.
