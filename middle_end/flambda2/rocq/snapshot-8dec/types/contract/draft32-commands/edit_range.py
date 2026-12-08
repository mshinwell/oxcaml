# RangeExamples.v, RangeExamplesWitness.v, AuditRangeExamples.v,
# NumbersInRange.v and RangeNotEveryType.v for draft 32, from the
# sealed files of draft 31: the names of the files of the draft.
# RangeJoinOneUse.v has the bytes of draft 31.
def edit(src, dst, pairs):
    s=open(src).read()
    for old,new,count in pairs:
        assert s.count(old)==count, (src, old[:80], s.count(old))
        s=s.replace(old,new)
    assert 'Draft31' not in s and 'draft 31' not in s, src
    open(dst,'w').write(s)
edit('RangeExamples.orig.v','RangeExamples.v',[
('''   draft 31 of the types contract. Nothing here is in the tree.''',
 '''   draft 32 of the types contract. Nothing here is in the tree.''',1),
('TypesContractDraft31Spec','TypesContractDraft32Spec',2),
])
edit('RangeExamplesWitness.orig.v','RangeExamplesWitness.v',[
('''   RUNS. A file in scratch, beside draft 31 of the types contract.''',
 '''   RUNS. A file in scratch, beside draft 32 of the types contract.''',1),
('''   of draft 31 has the two (TypesContractDraft31Model.v,''',
 '''   of draft 32 has the two (TypesContractDraft32Model.v,''',1),
('TypesContractDraft31Spec TypesContractDraft31Model RangeExamples.',
 'TypesContractDraft32Spec TypesContractDraft32Model RangeExamples.',1),
])
edit('AuditRangeExamples.orig.v','AuditRangeExamples.v',[
('TypesContractDraft31','TypesContractDraft32',2),
])
edit('NumbersInRange.orig.v','NumbersInRange.v',[
('TypesContractDraft31','TypesContractDraft32',2),
])
edit('RangeNotEveryType.orig.v','RangeNotEveryType.v',[
('''(* A check, in scratch, beside NumbersInRange.v of draft 31 of the''',
 '''(* A check, in scratch, beside NumbersInRange.v of draft 32 of the''',1),
('TypesContractDraft31Spec.v','TypesContractDraft32Spec.v',1),
])
print('ok')
