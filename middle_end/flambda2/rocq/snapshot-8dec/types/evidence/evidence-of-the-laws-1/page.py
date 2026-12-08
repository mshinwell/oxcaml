# page.py : writes EVIDENCE-OF-THE-LAWS-1.md from the table. Each count
# and each list of laws is read from EVIDENCE-OF-THE-LAWS-1.tsv.
import csv,re,textwrap,hashlib
rows=list(csv.reader(open('EVIDENCE-OF-THE-LAWS-1.tsv'),delimiter='\t',quoting=csv.QUOTE_NONE))
h=rows[0]; rows=rows[1:]
def col(r,k): return r[h.index(k)]
EV='EVIDENCE_FOR_THE_COMPILER'
def laws(pred,rec=None):
    return ['`%s`'%col(r,'law') for r in rows if pred(r) and (rec is None or col(r,'record')==rec)]
def fill(items,indent='  '):
    return textwrap.fill(', '.join(items)+'.',width=78,initial_indent=indent,
                         subsequent_indent=indent,break_on_hyphens=False)
REC='guarded_first_class_slice'
def n(rec,ev): return len([r for r in rows if col(r,'record')==rec and col(r,EV)==ev])
run=lambda r: col(r,EV)=='RUN'
same=lambda r: 'which is the statement of draft 32' in col(r,'the_run')
other=lambda r: run(r) and not same(r) and 'WHICH IS NOT THE STATEMENT OF DRAFT 32' in col(r,'the_run')
pageonly=lambda r: run(r) and 'LAWS-AS-TESTS' not in col(r,'the_run')
own=lambda r: run(r) and "B4's own statement" in col(r,'the_run')
tree=lambda r: 'NOT THE STABLE TIP' in col(r,'the_run')
fails=[r for r in rows if re.search(r'FAIL (?!0\b)\d',col(r,'the_run'))]
assert not fails
ranges=sum(int(re.match(r'(\d+) ranges',col(r,'ranges_of_the_reading_checked')).group(1))
           for r in rows if col(r,'ranges_of_the_reading_checked')!='-')
rm=re.search(r'the comment of range_meaning, Spec lines (\d+)-(\d+)',
             [col(r,'the_reading') for r in rows if col(r,'record')=='range_laws'][0])
v=dict(
 rows=len(rows),cols=len(h),
 f=len([r for r in rows if col(r,'record')==REC]),
 rl=len([r for r in rows if col(r,'record')=='range_laws']),
 run=n(REC,'RUN'),rd=n(REC,'READING'),none=n(REC,'NONE'),
 none_list=fill(laws(lambda r: col(r,EV)=='NONE',REC)),
 reading_list=fill(laws(lambda r: col(r,EV)=='READING',REC)),
 brun=n('beside the record','RUN'),brd=n('beside the record','READING'),bnone=n('beside the record','NONE'),
 rrun=n('range_laws','RUN'),rrd=n('range_laws','READING'),rnone=n('range_laws','NONE'),
 n_other=len(laws(other)),other_list=fill(laws(other)),
 n_page=len(laws(pageonly)),page_list=fill(laws(pageonly)),
 n_own=len(laws(own)),own_list=fill(laws(own)),
 n_tree=len(laws(tree)),tree_list=fill(laws(tree)),
 guarded=' and\n  '.join(laws(lambda r: col(r,'mark_of_the_guard')!='-')),
 ranges=ranges,rm1=rm.group(1),rm2=rm.group(2),
 tsv=hashlib.sha256(open('EVIDENCE-OF-THE-LAWS-1.tsv','rb').read()).hexdigest()[:8],
)
assert v['run']==len(laws(same,REC))+v['n_other']+v['n_own']+v['n_page']
assert v['bnone']==1 and v['rrd']==v['rl'] and not any(col(r,'law')=='law_find_fits' for r in rows)
assert all(col(r,'how_the_row_was_filled').startswith('(C)') for r in rows)
open('EVIDENCE-OF-THE-LAWS-1.md','w').write(open('page.in').read() % v)
print('ok')
