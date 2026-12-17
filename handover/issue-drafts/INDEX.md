Draft issues for oxcaml/oxcaml (nothing posted). Checked against a compiler built from main as of 541d77df16c (2026-12-16), arm64, `-O3`.

| File | Status |
|---|---|
| 01-division-zero-test-kept.md | new draft. Related: #8182 (open, different mechanism), PR #7669 (merged, different) |
| 02-builtin-external-symbol-referenced.md | new draft (low impact) |
| 03-rebox-allocates-copy.md | new draft; reduced to `box (unbox y)` on a `Heap` parameter, no call needed |
| 04-polymorphic-max-after-obj-obj.md | new draft, phrased partly as a question: consequence of the deliberate `%obj_magic` opacity (PRs #862, #3044); same cause as 08 |
| 05-int64-to-float-not-folded.md | new draft; widened: `Int32`/`Nativeint` `to_float`/`of_float` are actual C calls. Related: PR #6726 (open, folds other builtins) |
| 06-stdlib-unsigned-div-not-using-primitives.md | new draft; follow-up explicitly deferred by PR #4936 (merged), `CR-someday` in testsuite/tests/basic/division_by_constant.ml |
| 07-tagged-add-land-mask.NOT-REPRODUCIBLE.md | not reproducible: 3 instructions (add, sub, and), the minimum for two tagged operands |
| 08-obj-repr-constant-hidden-across-modules.md | new draft, phrased as a question (opacity is intended); `%identity` works |
| 09-arm64-dmb-before-word-stores.EXISTING.md | already reported: PR #7790 (open draft, continuation of closed #6538/#6443), with #8187, #8205, #8033, #8035 |
| 10-cfg-passes-off-by-default.md | new draft (tracking question); no tracking issue exists. The "five taken branches -> one" effect did not reproduce with main's `-cfg-block-layout`; it comes from the local commit 622b93d3f8b |
