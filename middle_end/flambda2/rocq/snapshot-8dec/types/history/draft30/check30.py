# check30.py : checks of draft 30 against draft 29. Run it in the
# folder of draft 30. It prints one line for each check and stops at
# the first that fails.
import difflib,hashlib,re
T='TEAM-FOLDER/'
D29=T+'tmp/PLAN/rearr/types-contract/draft29/'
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
def renamed(f): return [l.replace('Draft29','Draft30') for l in strip(f)]
old=laws(strip(D29+'TypesContractDraft29Spec.v'))
new=laws(strip('TypesContractDraft30Spec.v'))
differ=sorted(k for k,v in old.items() if new.get(k)!=v)
print('%d laws of draft 29; %d laws of draft 30' % (len(old),len(new)))
print('laws of draft 29 whose statement differs in draft 30:', differ)
assert differ==[]
assert 'SEAL-TO-COME' not in open('TypesContractDraft30Spec.v').read()
print('new laws:', sorted(set(new)-set(old)))
side=['ChecksPassAccounted','ChecksPassOneUse','HoldsAliasedJoin',
  'HoldsAliasedMeet','HoldsAliased','MeetEnvSteady','MeetSteadyInterface1',
  'MeetStepOnce','MeetStepSteady','PassedOverJoin','PassedOverMeet',
  'PassedOver','RangeJoinOneUse']
for f in side: assert sha(f+'.v')==sha(D29+f+'.v'), f
print('%d side files: the bytes of draft 29' % len(side))
for f,g in [('NumbersInRange.v','NumbersInRange.v'),
            ('RangeExamples.v','RangeExamples.v'),
            ('RangeExamplesWitness.v','RangeExamplesWitness.v'),
            ('AuditRangeExamples.v','AuditRangeExamples.v')]:
    assert renamed(D29+g)==strip(f), f
    print(f+': with the comments taken out, the lines of draft 29')
a=renamed(D29+'TypesContractDraft29Examples.v')
b=strip('TypesContractDraft30Examples.v')
assert b[:len(a)]==a, 'the Examples'
print('TypesContractDraft30Examples.v, with the comments taken out: the %d '
      'lines of draft 29, and %d lines after them' % (len(a),len(b)-len(a)))
for f,g in [('TypesContractDraft30Spec.v','TypesContractDraft29Spec.v'),
            ('TypesContractDraft30Model.v','TypesContractDraft29Model.v'),
            ]:
    a=renamed(D29+g); b=strip(f)
    lost,gained=changed(a,b)
    print('%s, with the comments taken out: %d lines, %d in draft 29'
          % (f,len(b),len(a)))
    print('  lines of draft 29 that are not there:')
    for l in lost: print('     '+l)
    print('  lines that draft 29 does not have:')
    for l in gained: print('     '+l)
