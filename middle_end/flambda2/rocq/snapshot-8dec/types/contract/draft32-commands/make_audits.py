import re
P='TypesContractDraft32'
old='../../../PLAN/rearr/types-contract/draft31/AuditTypesContractDraft31'
def names(fn):
    return re.findall(r'^\s*(?:Lemma|Theorem)\s+([A-Za-z0-9_\']+)', open(fn).read(), re.M)
spec=['Contract.'+n for n in names(P+'Spec.v')]
model=names(P+'Model.v')
kept=['meet_expanded_head_sets_meet','meet_expanded_head_keeps_shapes',
  'join_of_nothing_joins_two','expand_head_in_range',
  'prove_naked_immediates_in_range']
src=open('NumbersInRange.v').read()
numbers=re.findall(r'^Theorem\s+([A-Za-z0-9_\']+)',src,re.M)
numbers+=[n for n in kept if re.search(r'^Lemma\s+'+n+r'\b',src,re.M)]
print('NumbersInRange.v: %d theorems, %d lemmas of the %d of draft 30'
      % (len(numbers)-len([n for n in kept if n in numbers]),
         len([n for n in kept if n in numbers]),len(kept)))
side=[('ChecksPassOneUse',['join_of_one_use_has_no_definition','join_of_one_use_passes_the_test']),
      ('ChecksPassAccounted',['join_answer_accounted_with','join_answer_accounted']),
      ('MeetStepSteady',['meet_expanded_head_step_keeps','meet_expanded_head_step_steady']),
      ('MeetEnvSteady',['steady_refl','steady_trans','increment_scope_steady','cut_variables_known',
        'add_definition_steady','meet_env_functions_steady','meet_expanded_head_steady_of_step',
        'invariant_defined_known','add_equation_steady','add_env_extension_steady',
        'add_is_int_relation_steady','add_get_tag_relation_steady','meet_steady_of_types',
        'add_variable_definition_defined_known']),
      ('HoldsAliased',['holds_aliased_forces','add_variable_definition_holds_aliased',
        'add_symbol_definition_holds_aliased','increment_scope_holds_aliased',
        'bump_current_level_scope_holds_aliased','with_code_age_relation_holds_aliased']),
      ('HoldsAliasedMeet',['meet_expanded_head_steady_aliased','add_equation_alias_made',
        'add_equation_keeps_aliased','add_get_tag_relation_keeps_aliased',
        'add_is_int_relation_keeps_aliased','meet_keeps_aliased',
        'add_env_extension_keeps_aliased']),
      ('HoldsAliasedJoin',['join_keeps_aliased']),
      ('PassedOver',['passed_over_not_typed','passed_over_not_canonical',
        'passed_kept_passed_over','add_variable_definition_passed_kept',
        'add_symbol_definition_passed_kept','increment_scope_passed_kept',
        'bump_current_level_scope_passed_kept',
        'with_code_age_relation_passed_kept','let_of_simple_made']),
      ('MeetStepOnce',['meet_expanded_head_step_keeps_once']),
      ('PassedOverMeet',['meet_expanded_head_steady_passed',
        'add_equation_keeps_passed_over','add_env_extension_keeps_passed_over',
        'add_is_int_relation_keeps_passed_over',
        'add_get_tag_relation_keeps_passed_over','meet_keeps_passed_over']),
      ('PassedOverJoin',['join_keeps_passed_over']),
      ('NumbersInRange',numbers),
      ('RangeNotEveryType',['unknown_naked_immediate_in_range',
        'tag_immediate_of_unknown_not_in_range']),
      ('RangeJoinOneUse',['keyed_lookup_value',
        'keyed_compact_values',
        'compact_values',
        'fold_from_none',
        'fold_keeps',
        'project_nothing',
        'add_equation0_ranged',
        'add_equations0_ranged',
        'add_env_extension_ranged',
        'add_variable_definition_ranged',
        'add_variable_definitions_ranged',
        'traverse_values',
        'delayed_nothing',
        'loop_nothing',
        'new_equations_nil',
        'new_definitions_nil',
        'add_equation_in_target_env_steady',
        'candidate_of_one',
        'canonical_of_one',
        'add_equals_steady',
        'concrete_steady',
        'canonicals_of_one',
        'canonical_of_alias_in_range',
        'import_or_delay_steady',
        'find_imported_var_of_one',
        'import_var_body_steady',
        'import_var_steady',
        'types_of_name_of_one',
        'join_aliases_into_bindings_steady',
        'existentials_in_order_nil',
        'last_phase_ranged',
        'join0_ranged',
        'join_one_use_ranged',
        'model_join_one_use_numbers_in_range'])]
assert names('RangeJoinOneUse.v')==side[-1][1], 'the list of RangeJoinOneUse.v'
checks=[l for l in open(old+'.v').read().splitlines()
        if l.startswith('Check ') or l.startswith('Print Contract.')
           or l.startswith('Print NumbersInRange.')]
# A check of a name of NumbersInRange.v that the file does not have is
# dropped, and printed.
def there(l):
    m=re.match(r'(?:Check|Print) NumbersInRange\.([A-Za-z0-9_\']+)\.',l)
    return (not m) or re.search(r'^(?:Lemma|Theorem|Definition)\s+'+m.group(1)+r'\b',src,re.M)
print('checks of draft 31 that are dropped:',[l for l in checks if not there(l)])
checks=[l for l in checks if there(l)]
new_checks=['Print Contract.law_guarded_add_equation_keeps.',
  'Print Contract.law_guarded_add_get_tag_relation_keeps.',
  'Print Contract.law_guarded_add_is_int_relation_keeps.',
  'Print Contract.law_guarded_meet_keeps.',
  'Print Contract.law_guarded_add_env_extension_keeps.',
  'Print Contract.law_guarded_join_keeps.',
  'Print Contract.guarded_witness.',
  'Check Contract.first_slice_of_guarded.',
  'Check Contract.join_slice_of_guarded.',
  'Check Contract.first_class_slice_of_guarded.',
  'Check Contract.second_class_slice_of_guarded.',
  'Check Contract.guarded_of_first_slice.',
  'Check Contract.guarded_of_join_slice.',
  'Check Contract.guarded_of_first_class_slice.',
  'Check Contract.guarded_of_second_class_slice.',
  'Check Contract.guarded_first_class_of_first_slice.',
  'Check Contract.guarded_second_class_of_slices.',
  'Check Contract.witness_is_guarded.',
  'Check Contract.witness_of_guarded.',
  'Check forgetful_guarded_slices.',
  'Check model_resolves_nothing.',
  'Check model_is_a_guarded_witness.',
  'Check model_has_the_guarded_first_class.',
  'Check model_has_the_guarded_second_class.']
assert not [c for c in new_checks if c in checks], 'a new Check is an old one'
checks+=new_checks
out='From OxCamlFlambda2Types Require Import %sSpec\n  %sModel.\n'%(P,P)
out+='From OxCamlFlambda2Types Require ChecksPassOneUse ChecksPassAccounted\n  MeetSteadyInterface1 MeetEnvSteady MeetStepSteady HoldsAliased\n  HoldsAliasedMeet HoldsAliasedJoin PassedOver MeetStepOnce PassedOverMeet\n  PassedOverJoin NumbersInRange RangeJoinOneUse RangeNotEveryType.\n'
for n in spec+model: out+='Print Assumptions %s.\n'%n
for m,ns in side:
    for n in ns: out+='Print Assumptions %s.%s.\n'%(m,n)
out+='\n'.join(checks)+'\n'
open('Audit'+P+'.v','w').write(out)
print(len(spec),len(model),sum(len(ns) for _,ns in side),len(checks))
# examples: names with their module prefixes
src=open(P+'Examples.v').read()
stack=[];ex=[]
for line in src.splitlines():
    m=re.match(r'^\s*Module\s+(?:Type\s+)?([A-Za-z0-9_]+)\s*\.',line)
    if m: stack.append(m.group(1)); continue
    m=re.match(r'^\s*End\s+([A-Za-z0-9_]+)\s*\.',line)
    if m and stack and stack[-1]==m.group(1): stack.pop(); continue
    m=re.match(r'^\s*(?:Lemma|Theorem)\s+([A-Za-z0-9_\']+)',line)
    if m: ex.append('.'.join(stack+[m.group(1)]))
oldex=open(old+'Examples.v').read().splitlines()
exchecks=[l for l in oldex if l.startswith('Check ')]
exchecks+=[]
out='From OxCamlFlambda2Types Require Import %sSpec\n  %sModel %sExamples.\n'%(P,P,P)
for n in ex: out+='Print Assumptions %s.\n'%n
out+='\n'.join(exchecks)+('\n' if exchecks else '')
open('Audit'+P+'Examples.v','w').write(out)
oldnames=[l for l in oldex if l.startswith('Print Assumptions')]
print(len(ex),len(oldnames),len(exchecks))
