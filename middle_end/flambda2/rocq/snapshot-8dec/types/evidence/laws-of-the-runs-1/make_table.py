# make_table.py : writes LAWS-OF-THE-RUNS-1.tsv. The rows are B1's
# verdicts (R), typed here from its sealed notes. The script checks
# (C): each Hypothesis is at the line named of the lead's sealed file;
# each declared function is a Parameter at the line named of the file
# of the tree; each note cited is there, and its sum is printed.
import hashlib,os,re
T='TEAM-FOLDER/'
L=T+'simplify-port/lead/d19/'
C=T+'tmp/PLAN/rearr/types-contract/'
TREE=T+'tmp/TL/night/pure-first/r4/trunk-4/_build/real/types/Flambda2_types_state.v'
def sha(f): return hashlib.sha256(open(f,'rb').read()).hexdigest()
FILES={'step':L+'t3-step-1/hand/Real_step_simple.v',
       'return':L+'t3-return-1/hand/Return_walk.v',
       'frame':L+'t3-frame-1/hand/Frame.v'}
NOTES={'slo1':'state-laws-owed-1/STATE-LAWS-OWED-1.tsv',
       'slo2':'state-laws-owed-2/STATE-LAWS-OWED-2.md',
       'fccs':'first-class-calls-state-1/FIRST-CLASS-CALLS-STATE-1.tsv',
       'rr1':'resolver-read-1/RESOLVER-READ-1.md',
       'arn1':'aliases-read-note-1/ALIASES-READ-NOTE-1.md',
       'f3i':'frame-three-items-1/FRAME-THREE-ITEMS-1.md'}
tree=open(TREE).read().split('\n')
def param(name,line):
    assert re.match(r'\s*Parameter '+name+r'\b',tree[line-1]), (name,line,tree[line-1])
    return 'types/Flambda2_types_state.v %d (a Parameter)'%line
def hyp(where):
    out=[]
    for k,name,line in where:
        l=open(FILES[k]).read().split('\n')[line-1]
        assert re.match(r'\s*Hypothesis '+name+r'\b',l), (k,name,line,l)
        out.append('%s %d'%(os.path.relpath(FILES[k],T+'simplify-port/'),line))
    return '; '.join(out)
def note(*ks): return '; '.join(NOTES[k] for k in ks)
ROWS=[
# (the lead's rows, name, where, function, tree line, group, the field in words, verdict, the reading, what it rests on beside, weak)
('1, 13','answer_reads',[('step','answer_reads',266),('return','answer_reads',259)],'type_simple_in_term_exn',417,'THE ALIASES',
 'where the run returns a simple, at the mode Normal, for a simple that reads, in an environment that has the invariant and whose aliases read: the simple answered reads in the tables after',
 'AS STATED, ON A CONDITION OF THE VARIABLE aliases_read',
 'state-laws-owed-1 row 5, column the_answer: the simple answered is the simple given, the canonical element that the aliases hold, or the earliest alias of it at the mode asked; aliases-read-note-1 section 5, step 1; resolver-read-1 section 5, item 2 (where the binding time resolver fails the simple given is answered)',
 'THE CONDITION: aliases_read must say that each name and each constant that the aliases hold reads, AND that each coercion that the aliases hold is the identity (aliases-read-note-1 section 2 has the predicate so, by the lead\'s word). With a coercion that is not the identity the simple answered carries one and does not read. Beside: simple_reads_kept and the order of the tables (the field of type_simple_in_term_exn)',
 'slo1 arn1 rr1'),
('3','add_definition_keeps_aliases_read',[('step','add_definition_keeps_aliases_read',287)],'add_definition',321,'THE ALIASES',
 'the environment answered has the aliases of the environment given',
 'AS STATED',
 'aliases-read-note-1 section 4: the new cached level has the aliases of the old one; state-laws-owed-2 section 1: one of the seven calls that answer the aliases that they were given',
 'aliases_read_kept, where the tables grow (the run keeps the state, so they do not)',
 'arn1 slo2'),
('4','add_equation_keeps_aliases_read',[('step','add_equation_keeps_aliases_read',314)],'add_equation',351,'THE ALIASES',
 'in the case of the step (the type is what type_simple_in_term_exn answered; the name is the variable that add_definition just defined in an environment that has the invariant and does not know it): the aliases answered hold what the aliases given hold, the variable, and the canonical element of the simple',
 'AS STATED: THE STATEMENT NOW HAS THE PREMISE THAT MY NOTE ASKED',
 'aliases-read-note-1 section 5, steps 1 to 8: the variable is the one demoted; the place where a constant made from a type of one value goes into the aliases is not reached',
 'two facts of the invariant that the note did not read (N): the aliases hold only names that the environment knows, and binding times earlier than the next. The strategy Dfs and the n-way meet only',
 'arn1'),
('5','add_definition_keeps_resolver_quiet',[('step','add_definition_keeps_resolver_quiet',353)],'add_definition',321,'THE RESOLVER',
 'the environment answered has the resolver of the environment given','AS STATED, under the lead\'s ruling on resolver_quiet',
 'resolver-read-1 section 3: one record of the file is not a copy, that of create; every other environment is a copy that keeps the two resolvers',
 'the ruling: resolver_quiet of an environment is "its resolver is the resolver of the loader of the run"','rr1'),
('6','add_equation_keeps_resolver_quiet',[('step','add_equation_keeps_resolver_quiet',366)],'add_equation',351,'THE RESOLVER',
 'the environment answered has the resolver of the environment given','AS STATED, under the lead\'s ruling on resolver_quiet',
 'resolver-read-1 section 3; the meet creates no environment','as the row above','rr1'),
('19','meet_keeps_resolver_quiet',[('return','meet_keeps_resolver_quiet',332)],'meet',510,'THE RESOLVER',
 'the environment that an answer Ok has holds the resolver of the environment given','AS STATED, under the lead\'s ruling on resolver_quiet',
 'resolver-read-1 section 3: the meet and the join create none','as the row above; the meet was not read line by line: the reading is of the file of the environment and a search (R10)','rr1'),
('7, 15','type_simple_in_term_keeps_order',[('step','type_simple_in_term_keeps_order',379),('return','type_simple_in_term_keeps_order',281)],'type_simple_in_term_exn',417,'THE STATE',
 'under resolver_quiet a run that returns keeps the state in order: the table of simples may grow where a coercion is not the identity; no other table is written',
 'AS STATED (the two forms); A STRONGER LAW HOLDS IN THE NARROW FORM',
 'state-laws-owed-1 row 5; first-class-calls-state-1 row 1: with the identity coercion in the simple and in the aliases NO TABLE IS WRITTEN',
 'for a name of another unit that the environment does not bind the resolver is called (resolver-read-1, place P1): the state after is by the laws (Q2) and (Q3) of the lead\'s note on the loader, which I did not read against the loader',
 'slo1 fccs rr1'),
('9','add_definition_keeps_order',[('step','add_definition_keeps_order',392)],'add_definition',321,'THE STATE',
 'a run that returns leaves the state as it was','AS STATED; A STRONGER LAW HOLDS: keeps the state',
 'state-laws-owed-1 row 12; first-class-calls-state-1 row 2: it reads the table of variables, the current unit and a flag, and writes no table',
 'nothing','slo1 fccs'),
('10','add_equation_keeps_order',[('step','add_equation_keeps_order',399)],'add_equation',351,'THE STATE',
 'under resolver_quiet a run that returns keeps the state in order',
 'AS STATED, BY A SEARCH; A NARROWER STATEMENT HAS A READING LINE BY LINE',
 'for every name and type: state-laws-owed-1 row 13 (the makers of names in the files of the meet, by a search; the meet was not read line by line). For the three types of the first class (an alias of a simple; a type with a head; bottom) on the variable just defined: first-class-calls-state-1 rows 3 to 5: the table of constants may grow by one, and nothing else',
 'THE NARROWER STATEMENT: the name is the variable that the step just defined, and the type is the alias type of a simple, a type that a creator of the class made, or the bottom type. It can reach the resolver (first-class-calls-state-1, fact 4): (Q2) and (Q3). The finer rows are of the strategy Dfs and the n-way meet',
 'slo1 fccs'),
('17','unknown_with_subkind_keeps_order',[('return','unknown_with_subkind_keeps_order',304)],'unknown_with_subkind',640,'THE STATE',
 'with no allocation mode, at a kind of the arity of the return: a run that returns leaves the state as it was',
 'AS STATED; A STRONGER LAW HOLDS: keeps the state',
 'first-class-calls-state-1 row 11: at the kind any_value no table is written and no flag is read; state-laws-owed-1 row 16 for the other kinds (its reason is corrected by the first, section 2)',
 'that the Variable any_value_arity of the lead stands for the arity of the return (L)','fccs slo1'),
('18','meet_keeps_order',[('return','meet_keeps_order',323)],'meet',510,'THE STATE',
 'under resolver_quiet, for the type of a simple with the type of the return: a run that returns keeps the state in order',
 'AS STATED (it is the narrow form)',
 'first-class-calls-state-1 row 12: the table of constants may grow by one, where the canonical element is a tagged immediate constant; nothing else; state-laws-owed-1 row 17 for the meet in general, by a search',
 'it can reach the resolver: (Q2) and (Q3). The strategy Dfs and the n-way meet','fccs slo1'),
# the frame's five
('h20','create_keeps_order',[('frame','create_keeps_order',300)],'create',286,'THE STATE (the frame)',
 'a run that returns leaves the state as it was','AS STATED; A STRONGER LAW HOLDS: keeps the state',
 'state-laws-owed-1 row 1; first-class-calls-state-1 row 14: a record of its two arguments; the resolver is not called','nothing','slo1 fccs'),
('h21','create_aliases_read',[('frame','create_aliases_read',306)],'create',286,'THE ALIASES (the frame)',
 'the aliases of the environment answered are empty','AS STATED, IF aliases_read HOLDS OF EMPTY ALIASES',
 'frame-three-items-1 section 3; state-laws-owed-2 section 1: three empty maps','the definition of aliases_read','f3i slo2'),
('h22','add_symbol_definition_keeps_order',[('frame','add_symbol_definition_keeps_order',318)],'add_symbol_definition',331,'THE STATE (the frame)',
 'a run that returns leaves the state as it was','AS STATED; A STRONGER LAW HOLDS: keeps the state',
 'state-laws-owed-1 row 2; first-class-calls-state-1 row 15: it reads the table of symbols and the current unit','nothing','slo1 fccs'),
('h23','notify_test_observer_keeps_order',[('frame','notify_test_observer_keeps_order',325)],'notify_test_observer',503,'THE STATE (the frame)',
 'where no test observer is set, a run that returns leaves the state as it was','AS STATED, ON A CLAUSE OF core_flags',
 'state-laws-owed-1 row 3; first-class-calls-state-1 row 17: it reads one global reference and does nothing where it holds no observer',
 'THE CLAUSE: "no test observer is set" must be a part of what core_flags stands for (the reference is of the state)','slo1 fccs'),
('h25','create_resolver_quiet',[('frame','create_resolver_quiet',337)],'create',286,'THE RESOLVER (the frame)',
 'the environment that create answers holds the resolver that it was given','AS STATED, under the lead\'s ruling on resolver_quiet',
 'resolver-read-1 section 3: the record of create has the resolver given, and the second resolver is made from the first there',
 'the ruling; loader_answers_none of the loader (the lead\'s premise on the state). I did not read the loader','rr1'),
]
h=['the_leads_row','the_Hypothesis','where_it_is (the lead\'s sealed files)','the_declared_function','group','THE FIELD OF THE RECORD, IN WORDS','VERDICT','my_sealed_reading','what_it_rests_on_beside','the_notes (under tmp/PLAN/rearr/types-contract/)','mark']
out=['\t'.join(h)]
for (rw,name,where,fn,ln,grp,field,verdict,reading,beside,notes) in ROWS:
    ns=notes.split()
    for k in ns: assert os.path.exists(C+NOTES[k]), k
    out.append('\t'.join([rw,name,hyp(where),'Typing_env.%s: %s'%(fn,param(fn,ln)) if fn not in ('meet','unknown_with_subkind') else '%s: %s'%(fn,param(fn,ln)),
                         grp,field,verdict,reading,beside,note(*ns),'(R)']))
assert all('\t' not in c for r in ROWS for c in r if isinstance(c,str))
open('LAWS-OF-THE-RUNS-1.tsv','w').write('\n'.join(out)+'\n')
c=[]
c.append('rows: %d (the eleven of the lead in %d rows: two names are in two folders; and the five of the frame)'%(len(ROWS),len([r for r in ROWS if not r[0].startswith('h')])))
c.append('the file of the tree: %s, sha256 %s; lines with the word Parameter: %d; lines that begin a Definition: %d'
  % (os.path.relpath(TREE,T),sha(TREE),len([l for l in tree if 'Parameter' in l]),len([l for l in tree if re.match(r'\s*Definition ',l)])))
for k,f in FILES.items(): c.append('the lead\'s sealed file of the %s: %s, sha256 %s'%(k,os.path.relpath(f,T),sha(f)))
for k,f in NOTES.items(): c.append('note %s: %s, sha256 %s'%(k,f,sha(C+f)))
for g in ['THE STATE','THE RESOLVER','THE ALIASES']:
    c.append('%s: %d rows'%(g,len([r for r in ROWS if r[5].startswith(g)])))
c.append('verdicts: '+'; '.join(sorted(set(r[7] for r in ROWS))))
open('COUNTS.txt','w').write('\n'.join(c)+'\n'); print('\n'.join(c))
