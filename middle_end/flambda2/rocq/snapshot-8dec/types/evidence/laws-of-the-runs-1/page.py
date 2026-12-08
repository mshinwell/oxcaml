# page.py : writes LAWS-OF-THE-RUNS-1.md from page.in. The counts are
# read from the table, COUNTS.txt and the Spec of draft 32.
import re
T='TEAM-FOLDER/'
S=T+'tmp/PLAN/rearr/types-contract/draft32/TypesContractDraft32Spec.v'
rows=open('LAWS-OF-THE-RUNS-1.tsv').read().rstrip('\n').split('\n')
c=open('COUNTS.txt').read()
q=[i+1 for i,l in enumerate(open(S).read().split('\n')) if l.startswith('Definition law_call_keeps_quiet')]
assert len(q)==1
v=dict(rows=len(rows)-1,cols=len(rows[0].split('\t')),
  params=int(re.search(r'lines with the word Parameter: (\d+)',c).group(1)),
  defs=int(re.search(r'lines that begin a Definition: (\d+)',c).group(1)),q=q[0])
assert v['rows']==16 and v['defs']==0
g=lambda k: int(re.search(r'^'+k+r': (\d+) rows',c,re.M).group(1))
assert (g('THE STATE'),g('THE RESOLVER'),g('THE ALIASES'))==(8,4,4)
open('LAWS-OF-THE-RUNS-1.md','w').write(open('page.in').read() % v)
print('ok')
