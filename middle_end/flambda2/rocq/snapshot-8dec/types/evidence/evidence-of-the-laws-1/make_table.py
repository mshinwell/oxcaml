# make_table.py : writes EVIDENCE-OF-THE-LAWS-1.tsv and its counts
# (COUNTS.txt). One row for each field of guarded_first_class_slice of
# the Spec of draft 32, for the two laws that a class with an arm takes
# beside the record, and for each field of range_laws. Every cell is
# made from a file that the row or the page names; nothing is typed in
# from a page but the words that describe a tree of B4 (TREES below),
# and the script checks those words against B4's pages.
import csv,hashlib,os,re,sys
T='TEAM-FOLDER/'
C=T+'tmp/PLAN/rearr/types-contract/'
D32=C+'draft32/'
S=D32+'TypesContractDraft32Spec.v'
B4=T+'overnight-8dec/stream-b/b4/'
TREE=T+'tmp/NL/work/tree-98737d9332/middle_end/flambda2/'
def sha(f): return hashlib.sha256(open(f,'rb').read()).hexdigest()
def rel(f): return f[len(T):] if f.startswith(T) else f
lines=open(S).read().split('\n')
assert sha(S).startswith('b92262dc0ea4f90e'), 'the Spec of draft 32'

# ----- The records and the laws of the Spec. -------------------------------
def record(name):
    start=[i for i,l in enumerate(lines) if l.startswith('Record '+name+' ')]
    assert len(start)==1, name
    i=start[0]; body=[]
    while not lines[i].rstrip().endswith('{'): i+=1
    i+=1
    while lines[i].strip()!='}.': body.append(lines[i]); i+=1
    fields=[]
    for f in ' '.join(body).split(';'):
        n,t=f.split(':',1); fields.append((n.strip(),' '.join(t.split())))
    return start[0]+1,fields
defline={}
for i,l in enumerate(lines):
    m=re.match(r'Definition (law_[A-Za-z0-9_]+)\b',l)
    if m: assert m.group(1) not in defline; defline[m.group(1)]=i+1
def comment_before(n):
    # the comment that ends just before line n (1-based), as (first
    # line, last line), or None
    j=n-2
    while j>=0 and lines[j].strip()=='': j-=1
    if j<0 or not lines[j].rstrip().endswith('*)'): return None
    k=j
    while not lines[k].startswith('(*'): k-=1
    return (k+1,j+1)
def comment_of(law):
    # the comment of a law. A law with none of its own, defined just
    # after another law (no comment and no other definition between),
    # has the comment of that law. Else: no comment.
    n=defline[law]; c=comment_before(n)
    if c: return c,None
    j=n-2
    while j>=0 and not re.match(r'(Definition|Lemma|Theorem|Record|Inductive|Fixpoint|Section|End|\(\*)',lines[j]): j-=1
    m=re.match(r'Definition (law_[A-Za-z0-9_]+)\b',lines[j])
    if not m: return None,None
    c,_=comment_of(m.group(1))
    return c,m.group(1)
_stripped={}
def stripped(spec_lines):
    k=id(spec_lines)
    if k not in _stripped:
        s='\n'.join(spec_lines); out=[]; depth=0; i=0
        while i<len(s):
            if s.startswith('(*',i): depth+=1; i+=2
            elif s.startswith('*)',i) and depth>0: depth-=1; i+=2
            else:
                if depth==0: out.append(s[i])
                i+=1
        _stripped[k]=''.join(out)+'\n'
    return _stripped[k]
def statement(spec_lines,law):
    # the definition of a law in a Spec, comments out, spaces made one
    m=re.search(r'^Definition '+law+r'\b(.*?)\.\n',stripped(spec_lines),
                re.S|re.M)
    return ' '.join(m.group(1).split()) if m else None

# ----- The places that a comment names. ------------------------------------
FILE=r'(?:[a-z_0-9]+/)+[A-Za-z0-9_]+\.mli?'
RANGE=r'\d+(?: to \d+|-\d+)?'
TOKEN=re.compile(r'('+FILE+r')|(?:lines? )?('+RANGE+r'(?:(?:, and |, | and )'
                 +RANGE+r')*)(?=[\s,;:.)])')
def flat(a,b):
    t=' '.join(' '.join(lines[a-1:b]).split())
    return re.sub(r'(?<=[A-Za-z0-9_-])/ (?=[A-Za-z0-9_.-]+[/.])','/',t)
nlines={}
def length(f):
    if f not in nlines:
        nlines[f]=len(open(TREE+f).read().split('\n')) if os.path.exists(TREE+f) else None
    return nlines[f]
def places(a,b):
    # the files of the compiler that the comment names, each with its
    # ranges; and a count: ranges that are inside the file in the copy
    # of the compiler, ranges that are not, files that the copy has not
    text=flat(a,b); out=[]; cur=None
    for m in TOKEN.finditer(text):
        if m.group(1): cur=[m.group(1),[]]; out.append(cur)
        elif cur is not None and ('line' in m.group(0)):
            for r in re.split(r', and |, | and ',m.group(2)):
                x=re.split(r' to |-',r); cur[1].append((int(x[0]),int(x[-1])))
    ok=bad=outside=0; cells=[]
    for f,rs in out:
        n=length(f)
        if n is None: outside+=1
        for a1,b1 in rs:
            if n is None: continue
            if 1<=a1<=b1<=n: ok+=1
            else: bad+=1
        cells.append(f+(' '+', '.join('%d-%d'%r if r[0]!=r[1] else '%d'%r[0]
                                      for r in rs) if rs else ''))
    notes=sorted(set(re.findall(r'tmp/PLAN/rearr/types-contract/[a-z0-9-]+/[A-Z0-9-]+\.md',text)))
    pages=sorted(set(re.findall(r'overnight-8dec/stream-b/b[34]/[A-Za-z0-9-]+\.md',text)))
    library=[c for c in cells if not c.startswith('simplify/')]
    client=[c for c in cells if c.startswith('simplify/')]
    return (library,client),ok,bad,outside,notes,pages

# ----- B4's tables of runs. -------------------------------------------------
TREES={ # (file, the tree) -> its words, and words that B4's page must have
 ('LAWS-AS-TESTS-3.tsv','r3t'):("B4's own tree r3t: the model line merged with the STABLE TIP d61b54f41d (local, never pushed)",'LAWS-AS-TESTS-3.md',['"r3t"','STABLE TIP d61b54f41d','local, never pushed']),
 ('LAWS-AS-TESTS-2.tsv','tip'):("the tree \"tip\" of rounds 1 and 2: the build of phase0, whose compiled sources are those of the tip 7b28bc2157; NOT THE STABLE TIP d61b54f41d",'LAWS-AS-TESTS-1.md',['"tip"','7b28bc2157','phase0']),
 ('LAWS-AS-TESTS-2.tsv','all'):("the three trees of round 2 (merged 80418caa52, fixes ddd28cc5d1, tip 7b28bc2157); NOT THE STABLE TIP d61b54f41d",'LAWS-AS-TESTS-2.md',['80418caa52','ddd28cc5d1','7b28bc2157']),
 ('LAWS-AS-TESTS-2.tsv','merged'):("the tree \"merged\" of round 2: compiler-fixes/types-merged-tree at 80418caa52, with no model; NOT THE STABLE TIP d61b54f41d",'LAWS-AS-TESTS-2.md',['"merged"','80418caa52','NO MODEL']),
}
for (f,t),(w,page,words) in TREES.items():
    txt=' '.join(open(B4+page).read().split())
    for x in words: assert x in txt, (page,x)
SUMS={'LAWS-AS-TESTS-3.tsv':'SUMS-3.txt','LAWS-AS-TESTS-2.tsv':'SUMS-2.txt'}
tables={}
for f,sums in SUMS.items():
    assert sha(B4+f)+'  '+f in open(B4+sums).read().split('\n'), f
    rows=list(csv.reader(open(B4+f),delimiter='\t',quoting=csv.QUOTE_NONE))
    h=rows[0]
    col={k:h.index(k) for k in ['tree','law','can it be run','test file',
         'how it is checked','of them: hold','of them: FAIL',
         'of them: not decided']}
    col['inputs']=[i for i,c in enumerate(h) if c.startswith('inputs (claimed')][0]
    tables[f]=(rows[1:],col)
PLAIN={'any_tagged_immediate','these_tagged_immediates','these_naked_immediates',
       'unknown_with_subkind','add_symbol_definition','machine_width'}
# A row of B4 that names a domain in words, and no law: I attach it to
# the law of the values of its call. The head of its test file says
# which draft the domain is of.
ATTACHED=[('domain (i): add_equation','law_add_equation'),
          ('domain (iii): add_equation','law_add_equation'),
          ('domain (ii): meet','law_meet'),('domain (iii): meet','law_meet')]
assert 'ON THE DOMAIN of draft 15' in ' '.join(open(B4+'src/r2m_domain.ml').read().split())
def draft_of_test(testfile):
    p=B4+'src/'+testfile
    if not os.path.exists(p): return None
    if testfile=='r2m_domain.ml': return [('15','')]
    m=re.findall(r'TypesContractDraft(\d+)(Join)?Spec',open(p).read())
    return sorted(set(m))
specs={}
def spec_of(n,join):
    k=(n,join)
    if k not in specs:
        d=C+'draft%s/'%n; f=d+'TypesContractDraft%s%sSpec.v'%(n,'Join' if join else '')
        specs[k]=open(f).read().split('\n') if os.path.exists(f) else None
    return specs[k]
def runs(law):
    # the rows of B4 that name the law: round 3 on r3t, else round 2
    short=law[len('law_'):]
    for f,trees in [('LAWS-AS-TESTS-3.tsv',['r3t']),('LAWS-AS-TESTS-2.tsv',['tip','all','merged'])]:
        rows,col=tables[f]; out=[]
        for r in rows:
            cell=r[col['law']]
            named=re.findall(r'law_[a-z_0-9]+',cell)
            plain=(cell=='plain: '+short and short in PLAIN)
            core=cell[len('valued: '):] if cell.startswith('valued: ') else cell
            attached=any(core.startswith(w) and l==law for w,l in ATTACHED) \
                     and 'APART' not in cell
            if not (plain or attached or (named and named[0]==law and
                              not cell.startswith('beside'))): continue
            if r[col['tree']] not in trees: continue
            tf=r[col['test file']]; same=[]
            for n,j in (draft_of_test(tf) or []):
                sp=spec_of(n,j)
                old=statement(sp,law) if sp else None
                if old is None: same.append('draft %s%s has no law of this name'%(n,' (the file of the join)' if j else ''))
                elif old==statement(lines,law): same.append('the statement of draft %s, which is the statement of draft 32'%n)
                else: same.append('the statement of draft %s, WHICH IS NOT THE STATEMENT OF DRAFT 32'%n)
            if plain: same=["B4's own statement for the function (it had no law then), NOT THE LAW'S STATEMENT"]
            if not same: same=['the test file names no draft']
            if attached: same.append('ATTACHED TO THE LAW BY B1 FROM THE WORDS OF THE ROW: it names the domain of draft 15, and no law')
            out.append('%s on %s; test %s [%s]; row "%s" (%s): inputs %s, hold %s, FAIL %s, not decided %s. WHAT WAS CHECKED: %s'
               % (f,TREES[(f,r[col['tree']])][0],tf,'; '.join(same),cell,
                  r[col['can it be run']],r[col['inputs']],r[col['of them: hold']],
                  r[col['of them: FAIL']],r[col['of them: not decided']],
                  r[col['how it is checked']]))
        if out: return f,out
    return None,[]

# ----- My two tables of the laws and the resolver. ---------------------------
resolver={}
for f in ['resolver-laws-1/RESOLVER-LAWS-1.tsv','resolver-laws-2/RESOLVER-LAWS-2.tsv']:
    rows=list(csv.reader(open(C+f),delimiter='\t',quoting=csv.QUOTE_NONE)); h=rows[0]
    for r in rows[1:]:
        resolver.setdefault(r[h.index('law')],[]).append('%s row %s: %s'
            % (f,r[h.index('row')],r[h.index('does_the_law_depend_on_what_the_resolver_answers')]))

# ----- The rows. --------------------------------------------------------------
GUARD={'law_guarded_add_equation_keeps':'GUARDED. Without the premise the statement is FALSE THERE BY A RUN (B4, the alias of two variables of one other unit)',
       'law_guarded_meet_keeps':'GUARDED. Without the premise the statement is FALSE THERE BY A READING',
       'law_guarded_add_env_extension_keeps':'GUARDED. Without the premise the statement is FALSE THERE BY A READING',
       'law_guarded_add_is_int_relation_keeps':'GUARDED. Without the premise the statement is FALSE THERE BY A READING',
       'law_guarded_add_get_tag_relation_keeps':'GUARDED. Without the premise the statement is FALSE THERE BY A READING',
       'law_guarded_join_keeps':'GUARDED. Without the premise the statement is NOT SHOWN TO HOLD THERE'}
rm_start=[i for i,l in enumerate(lines) if l.startswith('Record range_meaning ')][0]+1
rm_comment=comment_before(rm_start)
rm_text=flat(*rm_comment)
assert 'For the compiler, by a reading (not proved)' in rm_text
(rm_cells,rm_client),rm_ok,rm_bad,rm_out,_,_=places(*rm_comment)
# My table of the laws in a marked environment, and the sealed notes
# that name a law.
marked={}
mrows=list(csv.reader(open(C+'marked-env-laws-1/MARKED-ENV-LAWS-1.tsv'),delimiter='\t',quoting=csv.QUOTE_NONE))
mh=mrows[0]
for r in mrows[1:]:
    marked[r[mh.index('law')]]='marked-env-laws-1/MARKED-ENV-LAWS-1.tsv row %s: where the answer is marked: %s; where the argument is marked: %s' % (
        r[mh.index('row')],
        r[mh.index('true_of_the_compiler_where_the_answer_is_marked')].split('.')[0].split(':')[0],
        r[mh.index('true_of_the_compiler_where_the_argument_is_marked')].split('.')[0].split(':')[0])
import glob
NOTES=[p for p in sorted(glob.glob(C+'*/*.md')+glob.glob(C+'*/*.tsv'))
       if not re.match(r'(draft|work|resolver-laws|marked-env-laws|range-|cited-lines|src|steady)',rel(p)[len('tmp/PLAN/rearr/types-contract/'):])]
note_text={p:open(p).read() for p in NOTES}
def naming(law):
    return [rel(p)[len('tmp/PLAN/rearr/types-contract/'):] for p in NOTES
            if re.search(r'\b'+law+r'\b',note_text[p])]
out=[]; header=['row','record','field','law','line_of_the_law','the_law_is',
  'mark_of_the_guard','EVIDENCE_FOR_THE_COMPILER','the_run','the_reading',
  'ranges_of_the_reading_checked','the_reading_on_the_resolver',
  'the_reading_on_a_marked_environment','other_sealed_notes_that_name_the_law',
  'how_the_row_was_filled']
def row(rec,field,law):
    base=law; is_=''; mark='-'
    if law.startswith('law_guarded_'):
        base='law_'+law[len('law_guarded_'):]
        assert statement(lines,law)==': Prop := resolves_nothing M -> '+base, law
        is_='resolves_nothing M -> %s (line %d)'%(base,defline[base]); mark=GUARD[law]
    com,shared=comment_of(base)
    if com: a,b=com; (cells,client),ok,bad,outside,notes,pages=places(a,b)
    else: (cells,client),ok,bad,outside,notes,pages=([],[]),0,0,0,[],[]
    assert bad==0, (law,bad)
    f,rs=runs(base)
    reading=[]
    if cells: reading.append('the comment of the law, Spec lines %d-%d%s, names: %s'
                 % (a,b,' (the comment of %s, which it shares)'%shared if shared else '','; '.join(cells)))
    for n in notes:
        assert os.path.exists(T+n), n
        reading.append('the sealed note %s (sha256 %s)'%(n,sha(T+n)))
    run=list(rs)
    for p in pages:
        assert os.path.exists(T+p), p
        run.append("a run that the comment of the law names: %s (sha256 %s)"%(p,sha(T+p)))
    if law.startswith('law_range_'):
        reading.append('FOR EACH LAW OF THE RANGE: the comment of range_meaning, Spec lines %d-%d ("For the compiler, by a reading (not proved)": no constant of the compiler is out of range), names: %s'
                       % (rm_comment[0],rm_comment[1],'; '.join(rm_cells)))
        ok+=rm_ok; outside+=rm_out
    ev='RUN' if run else ('READING' if reading else 'NONE')
    if client:
        reading.append('NOT COUNTED AS A READING OF THE LIBRARY: the comment of the law (Spec lines %d-%d) names where Simplify calls: %s' % (a,b,'; '.join(client)))
    if f: run.append('THE FILE: overnight-8dec/stream-b/b4/%s (sha256 %s), sealed by b4/%s'%(f,sha(B4+f),SUMS[f]))
    out.append([str(len(out)+1),rec,field,law,str(defline[law]),is_ or '-',mark,ev,
        ' || '.join(run) or '-',' || '.join(reading) or '-',
        '%d ranges are inside their files in the copy of the compiler at 98737d9332; %d files are outside the copy (not checked)'%(ok,outside) if (ok or outside) else '-',
        ' || '.join(resolver.get(base,[])) or '-',
        marked.get(base,'-'),'; '.join(naming(base)) or '-',
        '(C) by make_table.py, from the files that the row names'])
gl,gfields=record('guarded_first_class_slice')
for n,t in gfields: row('guarded_first_class_slice',n,t.split()[0])
for law in ['law_range_meet','law_this_naked_immediate']:
    row('beside the record',' - ',law)
rl,rfields=record('range_laws')
for n,t in rfields: row('range_laws',n,t.split()[0])
with open('EVIDENCE-OF-THE-LAWS-1.tsv','w') as fo:
    w=csv.writer(fo,delimiter='\t',quoting=csv.QUOTE_NONE,escapechar=None,lineterminator='\n')
    for r in [header]+out:
        assert not any('\t' in c or '\n' in c for c in r)
        fo.write('\t'.join(r)+'\n')
# ----- The counts. -----------------------------------------------------------
c=[]
c.append('the Record guarded_first_class_slice is at line %d of the Spec; fields: %d'%(gl,len(gfields)))
c.append('the Record range_laws is at line %d; fields: %d'%(rl,len(rfields)))
c.append('rows: %d'%len(out))
for rec in ['guarded_first_class_slice','beside the record','range_laws']:
    rr=[r for r in out if r[1]==rec]
    c.append('%s: %d rows; RUN %d, READING %d, NONE %d' % (rec,len(rr),
        len([r for r in rr if r[7]=='RUN']),len([r for r in rr if r[7]=='READING']),
        len([r for r in rr if r[7]=='NONE'])))
    c.append('  NONE: '+(', '.join(r[3] for r in rr if r[7]=='NONE') or 'no law'))
    c.append('  READING only: '+(', '.join(r[3] for r in rr if r[7]=='READING') or 'no law'))
    c.append('  RUN, with a FAIL that is not 0: '+(', '.join(r[3] for r in rr if re.search(r'FAIL (?!0\b)\d',r[8])) or 'no law'))
    c.append('  RUN of a statement that is not that of draft 32, in each row of the run: '+(', '.join(r[3] for r in rr if r[7]=='RUN' and 'statement of draft 32' not in r[8].replace('NOT THE STATEMENT OF DRAFT 32','')) or 'no law'))
    c.append('  RUN on a tree that is not with the stable tip: '+(', '.join(r[3] for r in rr if 'NOT THE STABLE TIP' in r[8]) or 'no law'))
c.append('guarded laws in the record: '+', '.join(r[3] for r in out if r[6]!='-'))
c.append('law_find_fits is a field of the record: %s'%('yes' if any(r[3]=='law_find_fits' for r in out) else 'no'))
open('COUNTS.txt','w').write('\n'.join(c)+'\n')
print('\n'.join(c))
