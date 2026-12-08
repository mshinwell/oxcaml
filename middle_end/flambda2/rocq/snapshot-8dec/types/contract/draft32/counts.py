# counts.py SPEC : the laws of a Spec. Prints the count of fields of
# each record, the count of distinct laws that the records have, and
# the laws that are in no record.
import re,sys
s=open(sys.argv[1]).read()
laws=re.findall(r'^Definition (law_[A-Za-z0-9_]+)',s,re.M)
assert len(laws)==len(set(laws))
inrec=set()
records=re.findall(r'^Record ([a-z_]+) [^\n]*\n(.*?)\n\}\.',s,re.S|re.M)
for name,body in records:
    fields=re.findall(r'^  ([a-z_0-9]+) *:\s*([A-Za-z_0-9]+)',body,re.M)
    if not fields or not any(t.startswith('law_') for _,t in fields): continue
    ls=[t for _,t in fields if t.startswith('law_')]
    print(name,'laws',len(ls),'records',len(fields)-len(ls))
    inrec|=set(ls)
assert inrec<=set(laws), inrec-set(laws)
print('law definitions',len(laws))
print('distinct laws in records',len(inrec))
print('in no record',sorted(set(laws)-inrec))
