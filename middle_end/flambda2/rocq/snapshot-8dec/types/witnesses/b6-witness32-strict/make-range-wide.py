#!/usr/bin/env python3
# make-range-wide.py : writes, in this folder, NumbersInRange.v and
# RangeJoinOneUse.v: B2S's files of the wide range witness for the
# model with a number of turns in the meet's environment
# (overnight-8dec/stream-b/b2/range-wide-c, its seal 36). In the head
# of NumbersInRange.v the two names of the files of draft 29 become
# those of draft 32, and nothing else is changed. RangeJoinOneUse.v has
# B2S's bytes.
T = 'TEAM-FOLDER/'
SRC = T + 'overnight-8dec/stream-b/b2/range-wide-c/'

def rep(s, old, new, n=1):
    assert s.count(old) == n, (s.count(old), old[:70])
    return s.replace(old, new)

s = open(SRC + 'NumbersInRange.v').read()
s = rep(s, 'scratch, beside TypesContractDraft29Model.v.',
        'scratch, beside TypesContractDraft32Model.v.')
s = rep(s, 'range of TypesContractDraft29Spec.v ([range_laws]).',
        'range of TypesContractDraft32Spec.v ([range_laws]).')
open('NumbersInRange.v', 'w').write(s)
open('RangeJoinOneUse.v', 'w').write(open(SRC + 'RangeJoinOneUse.v').read())
