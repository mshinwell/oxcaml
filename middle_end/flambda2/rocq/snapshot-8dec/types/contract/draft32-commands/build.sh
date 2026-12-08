#!/bin/bash
# build.sh : put the parts of the Model file together.
cd TEAM-FOLDER/tmp/NL/work/types-contract-draft-32
python3 - <<'PY'
import os
def r(f): return open(f).read()
def opt(f): return r(f) if os.path.exists(f) else ''
out=r('part_head.txt')+r('part_calls.txt')+r('part_lists.txt')+r('part_section.txt')+r('part_laws.txt')+r('part_addvar.txt')+r('part_hyp.txt')+opt('part_relations.txt')+r('part_join.txt')+r('part_more.txt')+opt('part_plain.txt')+opt('part_equal.txt')+opt('part_range.txt')+'End Model.\n'+opt('part_forgetful.txt')
open('TypesContractDraft32Model.v','w').write(out)
PY
