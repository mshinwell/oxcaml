# The Examples for draft 32, from the sealed Examples of draft 31: the
# names of the files of the draft. No example is changed.
s=open('Examples.orig.v').read()
def rep(old,new,count=1):
    global s
    assert s.count(old)==count,(old[:60],s.count(old))
    s=s.replace(old,new)
rep('TypesContractDraft31','TypesContractDraft32',3)
rep('(* A DRAFT, in scratch, number 31: ten examples for the witness of',
    '(* A DRAFT, in scratch, number 32: ten examples for the witness of')
assert '31' not in s.split('*)')[0]
open('TypesContractDraft32Examples.v','w').write(s)
print('ok')
