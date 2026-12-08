# port_join.py IN.v OUT.v LAST : RangeJoinOneUse.v for the wide range
# witness, from the file of sealed draft 30. The sections ask
# [keeps_ranged] of the meet of expanded types, where they asked
# [keeps_shapes]; the two lemmas of an equation come from
# NumbersInRange.v. LAST is the term that the last theorem gives for
# [keeps_ranged] of the model's meet.
import sys
s=open(sys.argv[1]).read()
last=sys.argv[3]
def rep(old,new,count=1):
    global s
    assert s.count(old)==count,(old[:70],s.count(old))
    s=s.replace(old,new)
rep('''(* The meet of expanded types, which keeps the shapes
   (NumbersInRange.v). *)
Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_shapes with_binder mh.

(* [add_equation_answer] of NumbersInRange.v, for an environment of the
   meet that is not a new one: the same proof. *)
''','''(* The meet of expanded types, which keeps the range
   (NumbersInRange.v). *)
Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_ranged with_binder mh.

(* [add_equation_answer] of NumbersInRange.v, for an environment of the
   meet that is not a new one ([add_equation0_added] of that file). *)
''')
i=s.index('''  Meet_env.add_equation0 true env n t mh = Some r ->
  ranged_or_bottom with_binder r.
Proof.
''')
j=s.index('Qed.\n',i)
old=s[i:j]
assert 'alias_between_canonicals_ranged' in old and 'equation_on_canonical_ranged' in old
s=s[:i]+'''  Meet_env.add_equation0 true env n t mh = Some r ->
  ranged_or_bottom with_binder r.
Proof.
  intros Hranged Htype Hstep.
  exact (added_ranged with_binder _ r
           (add_equation0_added with_binder mh Hmh env n t r Hranged Htype
              Hstep)).
'''+s[j:]
rep('''Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_shapes with_binder mh.

Lemma existentials_in_order_nil''','''Variable mh : meet_expanded_head.
Hypothesis Hmh : keeps_ranged with_binder mh.

Lemma existentials_in_order_nil''')
rep('''   environment of the meet, at any meet of expanded types that keeps
   the shapes, for any parameters, fuel, choices and join of types,
''','''   environment of the meet, at any meet of expanded types that keeps
   the range, for any parameters, fuel, choices and join of types,
''')
rep('''  keeps_shapes with_binder mh ->
  ranged with_binder fork ->
''','''  keeps_ranged with_binder mh ->
  ranged with_binder fork ->
''')
rep('''              (meet_expanded_head_keeps_shapes with_binder join choices fuel
                 Hjoins)
''',last)
assert 'keeps_shapes with_binder mh' not in s
assert max(len(l) for l in s.splitlines())<=80
open(sys.argv[2],'w').write(s)
print('ok',len(s.splitlines()),'lines')
