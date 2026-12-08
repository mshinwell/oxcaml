# check32.py : checks of draft 32 against sealed draft 31. Run it in
# the folder of draft 32. It prints one line for each check and stops
# at the first that fails.
import difflib,hashlib,re
T='TEAM-FOLDER/'
D31=T+'tmp/PLAN/rearr/types-contract/draft31/'
SIX=['add_equation_keeps','add_get_tag_relation_keeps',
     'add_is_int_relation_keeps','meet_keeps','add_env_extension_keeps',
     'join_keeps']
PAIRS=['first_slice','join_slice','first_class_slice','second_class_slice']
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
def records(lines):
    # each record, by name: its head, and its fields as (name, type)
    s='\n'.join(lines); out={}
    for m in re.finditer(r'^Record ([A-Za-z0-9_]+)([^\n]*(?:\n[^\n{]*)?)\{\n'
                         r'(.*?)\n\}\.', s, re.S|re.M):
        fields=[]
        for f in m.group(3).split(';'):
            n,t=f.split(':',1)
            fields.append((n.strip(),' '.join(t.split())))
        out[m.group(1)]=(' '.join(m.group(2).split()),fields)
    return out
def changed(a,b):
    # the lines of a that are not kept, and the lines of b that are new
    d=list(difflib.unified_diff(a,b,lineterm='',n=0))
    return ([l[1:] for l in d if l.startswith('-') and not l.startswith('---')],
            [l[1:] for l in d if l.startswith('+') and not l.startswith('+++')])
def renamed(f): return [l.replace('Draft31','Draft32') for l in strip(f)]
def heads(lines):
    return [m.group(1)+' '+m.group(2) for l in lines for m in
            [re.match(r'(Definition|Record|Lemma|Theorem)\s+([A-Za-z0-9_\']+)',l)]
            if m]
a=renamed(D31+'TypesContractDraft31Spec.v'); b=strip('TypesContractDraft32Spec.v')
old=laws(a); new=laws(b)
differ=sorted(k for k,v in old.items() if new.get(k)!=v)
print('%d laws of draft 31; %d laws of draft 32' % (len(old),len(new)))
print('laws of draft 31 whose statement differs in draft 32:', differ)
assert differ==[]
print('new laws:', sorted(set(new)-set(old)))
assert sorted(set(new)-set(old))==sorted('law_guarded_'+x for x in SIX)
for x in SIX:
    want=' : Prop :=\n  resolves_nothing M -> law_%s' % x
    assert new['law_guarded_'+x]==want, x
print('each new law is [resolves_nothing M -> law_X], X one of the six')
lost,gained=changed(a,b)
print('TypesContractDraft32Spec.v, with the comments taken out: %d lines, '
      '%d in draft 31' % (len(b),len(a)))
print('  lines of draft 31 that are not there:', lost)
assert lost==[]
print('  lines that draft 31 does not have: %d; they begin' % len(gained))
for h in heads(gained): print('     '+h)
ro=records(a); rn=records(b)
assert all(rn[k]==v for k,v in ro.items())
print('%d records of draft 31, each the same in draft 32; new records: %s'
      % (len(ro),sorted(set(rn)-set(ro))))
assert sorted(set(rn)-set(ro))==sorted('guarded_'+p for p in PAIRS)
def guard(t):
    for x in SIX: t=re.sub(r'\blaw_%s\b' % x,'law_guarded_'+x,t)
    return re.sub(r'\bfirst_class_slice\b','guarded_first_class_slice',t)
for p in PAIRS:
    head,fields=ro[p]
    want=(head,[('guarded_'+n,guard(t)) for n,t in fields])
    assert rn['guarded_'+p]==want, p
    n=len([1 for (_,t),(_,u) in zip(fields,want[1]) if t!=u])
    print('guarded_%s: the %d fields of %s, each name with guarded_ before;'
          ' %d fields have another type' % (p,len(fields),p,n))
    for (_,t),(_,u) in zip(fields,want[1]):
        if t!=u: print('     %s  ->  %s' % (t,u))
side=['ChecksPassAccounted','ChecksPassOneUse','HoldsAliasedJoin',
  'HoldsAliasedMeet','HoldsAliased','MeetEnvSteady','MeetSteadyInterface1',
  'MeetStepOnce','MeetStepSteady','PassedOverJoin','PassedOverMeet',
  'PassedOver','RangeJoinOneUse']
for f in side: assert sha(f+'.v')==sha(D31+f+'.v'), f
print('%d side files: the bytes of draft 31' % len(side))
for f in ['NumbersInRange.v','RangeNotEveryType.v']:
    s=open(D31+f).read()
    s=s.replace('Draft31','Draft32').replace('of draft 31 of','of draft 32 of')
    assert s==open(f).read(), f
    print(f+': the bytes of draft 31, but for the names of the draft')
for f in ['RangeExamples.v','RangeExamplesWitness.v','AuditRangeExamples.v',
          'TypesContractDraft32Examples.v']:
    g=f.replace('Draft32','Draft31')
    assert renamed(D31+g)==strip(f), f
    print(f+': with the comments taken out, the lines of draft 31')
a=renamed(D31+'TypesContractDraft31Model.v'); b=strip('TypesContractDraft32Model.v')
lost,gained=changed(a,b)
print('TypesContractDraft32Model.v, with the comments taken out: %d lines, '
      '%d in draft 31' % (len(b),len(a)))
print('  lines of draft 31 that are not there:', lost)
assert lost==[]
print('  lines that draft 31 does not have:')
for l in gained: print('     '+l)
