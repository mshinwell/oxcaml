#!/bin/bash
# RangeJoinOneUse.v of piece C, from B6's copy (the bytes of draft 30):
# B1's port_join.py (its seal range-wide-tip-a-1), with the theorem of
# piece C for the last term, and then one case more in the proof of
# [project_nothing], for the form of the wide witness.
cd $(dirname $0)
python3 port_join.py RangeJoinOneUse.b6.v RangeJoinOneUse.v \
'              (meet_expanded_head_keeps_ranged with_binder join choices fuel
                 Hjoins)
' || exit 1
python3 - <<'PY'
p = 'RangeJoinOneUse.v'
s = open(p).read()
old = '''  - destruct Hstorable
      as [Hnone | [-> | [(imms & -> & _) | [(imms & -> & _) | (_ & ->)]]]];
      [ | reflexivity | reflexivity | reflexivity | reflexivity ].
'''
new = '''  - destruct Hstorable
      as [Hnone
         | [->
           | [(imms & -> & _)
             | [(imms & -> & _) | [(_ & ->) | (s & -> & _)]]]]];
      [ | reflexivity | reflexivity | reflexivity | reflexivity
      | destruct s as [x | sym | c]; reflexivity ].
'''
assert s.count(old) == 1
open(p, 'w').write(s.replace(old, new))
PY
