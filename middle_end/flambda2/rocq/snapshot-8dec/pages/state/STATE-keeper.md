# STATE of the keeper of flambda2-compiler-fixes (12:15 UTC, 8 Dec)

STABLE TIP: flambda2-compiler-fixes = d61b54f41d (76 commits on 4280b7f2a0),
built in compiler-fixes/cse-tree (stays still, read only for others). Whole
testsuite: 2797 passed, 222 skipped, 0 failed. Nothing pushed; nothing lands
on flambda2-compiler-fixes without the owner's word.

NOT ADVISED AS THEY ARE: 1d85064f9d and 9b1698b80b compile z22-clean.ml
and z2-22.ml (tester's, found/z1, found/z2) to "Invalid code" (-O3, n-way
or match-in-match); cause the pair #8191 + candidate (i), neither alone.
The writer's guard all-guarded-on-tip cd4ff0e6dd mends it. Also #8191
ALONE is wrong on q1u.ml (root/UPSTREAM-8191-ALONE-1.md); guard mends it.
- forms-kind-compare-on-tip now 2bbaaa2d32 (3 commits on 1358ef5d1d): IP
  YES; gates of 52ae839d52, 2bbaaa2d32: ts 2797/0; objects as the tip's.
- carried-and-binary-on-tip d8ebcad634 = 7809934fbc + the binary fix and
  tests, no #8191: build ok; whole ts 2809/0; 31 of 33 (ox8104 wrong x2);
  page CANDIDATE-CARRIED-AND-BINARY-ON-TIP-1.md. IP YES.
- all-guarded-on-tip cd4ff0e6dd (writer's guard on 9b1698b80b): IP YES;
  gate in ag-wt: build ok; whole ts 2812/1 (dynlink timing), 2nd 2813/0;
  33 of 33; s0003 6/6. ag/check.txt.
- alias-order-on-tip f8aab720a4 (writer's, 2 commits on d61b54f41d,
  aliases.ml + test): IP YES; gate al-wt: ts 2798/0; 0 of 1154 differ;
  B4's heavy recipe passes (tip fails).
CANDIDATES (each a fast-forward of d61b54f41d; IP YES for every commit):
- carried-one-case-on-tip 7809934fbc: n-way meet fix + 7 tests; ts 2797/0.
  git branch -f flambda2-compiler-fixes 7809934fbc13d0dedf82ae6ca5c8b769b5d12f8a
- upstream-mends-on-tip 1d85064f9d: upstream #8191 + #8245 (ported, author
  kept, conflict resolved) + the nine commits above. Build ok; flambda+
  flambda2 268/268; whole testsuite 2806/0 failed; all-programs 26 of 29
  Page CANDIDATE-UPSTREAM-MENDS-ON-TIP-1.md (the choices side by side).
  git branch -f flambda2-compiler-fixes 1d85064f9dc6f9a05e31504e28d3cbca1f456103
- forms-on-tip 1358ef5d1d: two forms, no object changes; ts 2797/0. First:
  git branch -f flambda2-compiler-fixes 1358ef5d1d59a21b5da026d8566d9cb2e3e19b48
- upstream-mends-and-binary-on-tip 9b1698b80b: EVERYTHING ON ONE HEAD
  (upstream-mends + the writer's binary join fix and 5 tests). Build ok;
  whole testsuite 2811/0; 29 OF 29 (but see NOT ADVISED above).
  git branch -f flambda2-compiler-fixes 9b1698b80b4dddaa23952c526d59ea29136bc314
RECORDS: -neat f917669b2c; binary-meet-on-tip 98abbfab05; u8191-wt (base+#8191).
OPEN: B6's patch of the model's record (after the line's gate); rows in
the index. Tester on ag-wt: 271 of 271 programs right; corpus same bytes.
