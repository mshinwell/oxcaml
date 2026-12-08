# check31.py : checks of draft 31 against sealed draft 30. Run it in
# the folder of draft 31. It prints one line for each check and stops
# at the first that fails.
import difflib,hashlib,re
T='TEAM-FOLDER/'
D30=T+'tmp/PLAN/rearr/types-contract/draft30/'
def sha(f): return hashlib.sha256(open(f,'rb').read()).hexdigest()
def strip(f):
    s=open(f).read(); out=[]; depth=0; i=0
    while i<len(s):
        if s.startswith('(*',i): depth+=1; i+=2
        elif s.startswith('*)',i) and depth>0: depth-=1; i+=2
        else:
            if depth==0: out.append(s[i])
            i+=1
    return [l.rstrip() for l in ''.join(out).splitlines() if l.strip()]
def laws(lines):
    # each definition of a law, as one string
    s='\n'.join(lines); out={}
    for m in re.finditer(r'^Definition (law_[A-Za-z0-9_]+)(.*?)\.\n(?=\S)',
                         s+'\nEnd', re.S|re.M):
        out[m.group(1)]=m.group(2)
    return out
def changed(a,b):
    # the lines of a that are not kept, and the lines of b that are new
    d=list(difflib.unified_diff(a,b,lineterm='',n=0))
    return ([l[1:] for l in d if l.startswith('-') and not l.startswith('---')],
            [l[1:] for l in d if l.startswith('+') and not l.startswith('+++')])
def renamed(f): return [l.replace('Draft30','Draft31') for l in strip(f)]
def statements(f):
    # the statements of the theorems and lemmas of a file, by name: the
    # text from the keyword to the line "Proof.", with its spaces made one
    out={}; lines=strip(f); i=0
    while i<len(lines):
        m=re.match(r'(Theorem|Lemma)\s+([A-Za-z0-9_\']+)',lines[i])
        if not m: i+=1; continue
        j=i; body=[]
        while j<len(lines) and not lines[j].startswith('Proof.'):
            body.append(lines[j]); j+=1
        out[m.group(2)]=(m.group(1),' '.join(' '.join(body).split())); i=j
    return out
old=laws(strip(D30+'TypesContractDraft30Spec.v'))
new=laws(strip('TypesContractDraft31Spec.v'))
differ=sorted(k for k,v in old.items() if new.get(k)!=v)
print('%d laws of draft 30; %d laws of draft 31' % (len(old),len(new)))
print('laws of draft 30 whose statement differs in draft 31:', differ)
assert differ==[]
print('new laws:', sorted(set(new)-set(old)))
side=['ChecksPassAccounted','ChecksPassOneUse','HoldsAliasedJoin',
  'HoldsAliasedMeet','HoldsAliased','MeetEnvSteady','MeetSteadyInterface1',
  'MeetStepOnce','MeetStepSteady','PassedOverJoin','PassedOverMeet',
  'PassedOver']
for f in side: assert sha(f+'.v')==sha(D30+f+'.v'), f
print('%d side files: the bytes of draft 30' % len(side))
for f in ['NumbersInRange.v','RangeJoinOneUse.v']:
    a=statements(D30+f); b=statements(f)
    th=[n for n in a if a[n][0]=='Theorem']
    same=[n for n in th if n in b and a[n]==b[n]]
    print('%s: %d theorems in draft 30, %d of them here with the same '
          'statement; theorems here: %d' % (f,len(th),len(same),
          len([n for n in b if b[n][0]=='Theorem'])))
    print('  theorems of draft 30 that are changed or gone:',
          [n for n in th if n not in same])
    print('  theorems that draft 30 does not have:',
          [n for n in b if b[n][0]=='Theorem' and n not in a])
import os
assert not os.path.exists(D30+'RangeNotEveryType.v')
assert not os.path.exists('RangeAtTheShape.v')
print('RangeNotEveryType.v: a file that draft 30 does not have; '
      'RangeAtTheShape.v of draft 30 is not here')
for f in ['RangeExamples.v','RangeExamplesWitness.v','AuditRangeExamples.v',
          'TypesContractDraft31Examples.v']:
    g=f.replace('Draft31','Draft30')
    assert renamed(D30+g)==strip(f), f
    print(f+': with the comments taken out, the lines of draft 30')
for f,g in [('TypesContractDraft31Spec.v','TypesContractDraft30Spec.v'),
            ('TypesContractDraft31Model.v','TypesContractDraft30Model.v'),
            ]:
    a=renamed(D30+g); b=strip(f)
    lost,gained=changed(a,b)
    print('%s, with the comments taken out: %d lines, %d in draft 30'
          % (f,len(b),len(a)))
    print('  lines of draft 30 that are not there:')
    for l in lost: print('     '+l)
    print('  lines that draft 30 does not have:')
    for l in gained: print('     '+l)
