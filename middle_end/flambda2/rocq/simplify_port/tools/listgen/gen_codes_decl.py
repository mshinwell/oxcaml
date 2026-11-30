#!/usr/bin/env python3
#******************************************************************************
#*                                  OxCaml                                    *
#* -------------------------------------------------------------------------- *
#*                               MIT License                                  *
#*                                                                            *
#* Copyright (c) 2026 Jane Street Group LLC                                   *
#* opensource-contacts@janestreet.com                                         *
#*                                                                            *
#* Permission is hereby granted, free of charge, to any person obtaining a    *
#* copy of this software and associated documentation files (the "Software"), *
#* to deal in the Software without restriction, including without limitation  *
#* the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
#* and/or sell copies of the Software, and to permit persons to whom the      *
#* Software is furnished to do so, subject to the following conditions:       *
#*                                                                            *
#* The above copyright notice and this permission notice shall be included    *
#* in all copies or substantial portions of the Software.                     *
#*                                                                            *
#* THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
#* IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
#* FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
#* THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
#* LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
#* FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
#* DEALINGS IN THE SOFTWARE.                                                  *
#******************************************************************************

# gen_codes_decl.py DECL_DIR LISTED OUT: the codes of the declared types
# for SimplifyCodesSpec.v: the names of the opaque types of no parameter
# (opaque0) and of one (opaque1), the type of each (El_o0, El_o1), and
# the search of the code of a type from its text (decl_code), used by
# the hint of the class Coded. A declared type of two parameters or more
# gets no code here (it is listed in the file's head).
import re, sys, os, glob
decl, listed, out = sys.argv[1:4]
textvalues = sys.argv[4] if len(sys.argv) > 4 else None
real = os.path.dirname(os.path.normpath(decl))
ents = []
for l in open(listed):
    m = re.match(r'(?:NOTLISTED )?(OPAQUE|INDUCTIVE|RECORD) SimplifyPort\.decl\.(\S+)(?: : (.*))?$', l.strip())
    if m: ents.append((m.group(1), m.group(2), m.group(3) or 'Type'))
npar = {}
ptype = {}
mutual = []
for f in glob.glob(os.path.join(decl, '*.v')):
    base = os.path.basename(f)[:-2]; stack = []
    for line in open(f):
        m = re.match(r'\s*Module\s+Type\s+(\w+)\s*\.\s*$', line)
        if m: stack.append('#' + m.group(1)); continue
        m = re.match(r'\s*Module\s+(\w+)\s*\.\s*$', line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r'\s*End\s+(\w+)\s*\.\s*$', line)
        if m and stack and stack[-1].lstrip('#') == m.group(1): stack.pop(); continue
        m = re.match(r"\s*(Inductive|Record)\s+([\w']+)\s*((?:\([^)]*\)\s*)*)", line)
        if m and not any(x.startswith('#') for x in stack):
            n = sum(len(b.split(':')[0].split()) for b in re.findall(r'\(([^)]*)\)', m.group(3)))
            npar['.'.join([base] + stack + [m.group(2)])] = n
        m = re.match(r"\s*with\s+([\w']+)\s*:\s*Type\s*:=", line)
        if m and not any(x.startswith('#') for x in stack):
            mutual.append('.'.join([base] + stack + [m.group(1)]))
            npar['.'.join([base] + stack + [m.group(1)])] = 0
        m = re.match(r"\s*Parameter\s+([\w']+)\s*:\s*([^.]*)\.", line)
        if m and not any(x.startswith('#') for x in stack):
            ptype['.'.join([base] + stack + [m.group(1)])] = m.group(2)
def arity(kind, path, ty):
    # an opaque type without its type written (one not listed) takes
    # the type of its Parameter in decl/
    if kind == 'OPAQUE':
        return ptype.get(path, ty).count('->') if ty == 'Type' else ty.count('->')
    return npar.get(path, 0)
def oname(path): return 'o_' + path.replace('.', '__').replace("'", '_')
# THE TYPES OF SIMPLIFY'S ROCQ TEXT (of the files of the text that the
# values of the text name, by their abbreviations P<n> in that file, and
# of the files of the call sites named below): an
# Inductive or a Record of the text, or of the body of a functor that a
# module of the text applies, gets its own code; a Definition is an
# alias and gets none (it is unfolded); one of two parameters or more
# gets none and is listed in the head.
def scan_text(mod):
    # every Inductive, Record and Variant of a file of the text (and the
    # later types of a mutual one), with its number of parameters; one
    # of the body of a functor at each module of the file that applies
    # the functor; none of a Module Type or a Section
    fn = os.path.join(real, *mod.split('.')) + '.v'
    if not os.path.exists(fn): return []
    st = []; found = []; inst = {}; text = open(fn).read()
    for m in re.finditer(r'^Module\s+(\w+)\s*:=\s*(\w+)\s*\(', text, re.M):
        inst[m.group(1)] = m.group(2)
    for line in text.split('\n'):
        m = re.match(r'\s*Module\s+Type\s+(\w+)', line)
        if m: st.append('#' + m.group(1)); continue
        m = re.match(r'\s*Section\s+(\w+)', line)
        if m: st.append('#' + m.group(1)); continue
        m = re.match(r'\s*Module\s+(\w+)\s*((?:\([^)]*\)\s*)*)(:[^.=]*)?\.\s*$', line)
        if m:
            st.append(('!' if m.group(2).strip() else '') + m.group(1)); continue
        m = re.match(r'\s*Module\s+(\w+)\s*\((?!.*:=)', line)
        if m: st.append('!' + m.group(1)); continue
        m = re.match(r'\s*End\s+(\w+)\s*\.', line)
        if m and st and st[-1].lstrip('#!') == m.group(1): st.pop(); continue
        m = re.match(r"\s*(?:(?:Inductive|Record|Variant)\s+|with\s+)([\w']+)\s*((?:[({][^)}]*[)}]\s*)*):\s*Type\b", line)
        if m and not any(x.startswith('#') for x in st):
            n = sum(len(b.split(':')[0].split()) for b in re.findall(r'[({]([^)}]*)[)}]', m.group(2)))
            found.append((list(st), m.group(1), n))
            continue
        # a type that the text declares (a Parameter of Type, or of
        # Type -> Type)
        m = re.match(r"\s*Parameter\s+([\w']+)\s*:\s*(Type(?:\s*->\s*Type)*)\s*\.", line)
        if m and not any(x.startswith('#') for x in st):
            found.append((list(st), m.group(1), m.group(2).count('->')))
    out = []
    for path, name, n in found:
        fun = [k for k, x in enumerate(path) if x.startswith('!')]
        if not fun:
            out.append(('.'.join(path + [name]), n)); continue
        k = fun[0]
        if k != 0 or len(fun) > 1: continue
        for x, F in inst.items():
            if F == path[0][1:]:
                out.append(('.'.join([x] + path[1:] + [name]), n))
    return out
tents = []; tbig = []
if textvalues:
    mods = []
    for l in open(textvalues):
        m = re.match(r'Module (P\d+) := SimplifyPort\.(\S+)\.$', l.strip())
        if m: mods.append(m.group(2))
    # and the files of the text that the call sites of the list name
    # (SimplifyCallSites.v), beside those of the values of the text
    for extra in ['Simplify', 'Simplify_unary_primitive', 'flow.Flow_analysis',
                  'flow.Control_flow_graph', 'inlining.Call_site_inlining_decision',
                  'unboxing.Unboxing_types', 'Simplify_switch_expr',
                  'Join_points', 'Rebuilt_expr', 'Simplified_expr',
                  'Continuation_extra_params_and_args', 'Simplify_apply_expr',
                  'Simplify_binary_primitive']:
        if extra not in mods: mods.append(extra)
    seen = set()
    for mod in mods:
        for inner, n in scan_text(mod):
            if mod + '.' + inner in seen: continue
            seen.add(mod + '.' + inner)
            (tents if n <= 1 else tbig).append((mod + '.' + inner, n))
def tname(path): return 'o_T_' + path.replace('.', '__').replace("'", '_')
# The second and later types of a mutual Inductive of decl/ (with ...),
# which the listed types do not name: each its own code.
known = set(p for k, p, ty in ents)
ents += [('INDUCTIVE', p, 'Type') for p in mutual if p not in known]
a0 = [p for k, p, ty in ents if arity(k, p, ty) == 0]
a1 = [p for k, p, ty in ents if arity(k, p, ty) == 1]
big = [p for k, p, ty in ents if arity(k, p, ty) >= 2]
def textfile(p):
    # the file of a path of the text: the shortest prefix with a file
    parts = p.split('.')
    for k in range(1, len(parts)):
        if os.path.exists(os.path.join(real, *parts[:k]) + '.v'):
            return '.'.join(parts[:k])
    raise SystemExit('no file for ' + p)
dfiles = sorted(set(p.split('.')[0] for p in a0 + a1))
tfiles = sorted(set(textfile(p) for p, n in tents))
abbr = {}
for k, m in enumerate(dfiles): abbr['decl.' + m] = 'D%d' % k
for k, m in enumerate(tfiles): abbr[m] = 'T%d' % k
deep = []  # (name, module path) of the abbreviations of deep modules
def short(full):
    # full: a path below SimplifyPort; its file abbreviated, and its
    # module too where the path would still be longer than 56
    for m in sorted(abbr, key=len, reverse=True):
        if full.startswith(m + '.'):
            r = abbr[m] + full[len(m):]
            if len(r) > 56 and r.count('.') >= 2:
                pre, last = r.rsplit('.', 1)
                names = dict((p, n) for n, p in deep)
                if pre not in names:
                    names[pre] = 'X%d' % len(deep); deep.append((names[pre], pre))
                r = names[pre] + '.' + last
            return r
    raise SystemExit('no abbreviation for ' + full)
def cname(prefix, full):
    c = prefix + full.split('.', 1)[1].replace('.', '__').replace("'", '_') \
        if full.startswith('decl.') else \
        prefix + 'T_' + full.replace('.', '__').replace("'", '_')
    if len(c) > 70:
        c = prefix + short(full).replace('.', '__').replace("'", '_')
    return c
# The type of no parameter that Port_monad.v declares and the text
# passes: the fuel (its own opaque code).
MONAD0 = ['fuel']
A0 = [(cname('o_', 'decl.' + p), short('decl.' + p)) for p in a0] + \
     [(cname('o_', p), short(p)) for p, n in tents if n == 0] + \
     [('o_M_' + p, 'Port_monad.' + p) for p in MONAD0]
# The types of one parameter that Port_monad.v declares (a reference,
# an array, a lazy value: mutable or delayed, each its own opaque code).
MONAD1 = ['ref', 'array', 'lazy_t']
A1 = [(cname('o_', 'decl.' + p), short('decl.' + p)) for p in a1] + \
     [(cname('o_', p), short(p)) for p, n in tents if n == 1] + \
     [('o_M_' + p, 'Port_monad.' + p) for p in MONAD1]
def line2(a, b, ind):
    # [a b] on one line, or [a] and then [b] below it
    return (a + ' ' + b + '\n') if len(a) + 1 + len(b) <= 80 else \
        (a + '\n' + ind + b + '\n')
o = open(out, 'w')
import textwrap
# THE HEAD OF EVERY FILE OF against_model/: the MIT licence of
# middle_end/flambda2/rocq/, 26 lines, and a blank line.
MIT = '''\
(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)
'''
o.write(MIT + '\n')
head = ('THE CODES OF THE DECLARED TYPES AND OF THE TYPES OF THE TEXT '
        '(generated by gen_codes_decl.py; the declared types listed and not '
        'listed, the later types of a mutual Inductive of decl/, and the '
        'types of the text). Of the declared '
        'types, %d of no parameter and %d of one; of two or more: %s. Of the '
        'types of the text (each Inductive, Record and Variant of Type, and '
        'each Parameter of Type, that the script reads in the files of the '
        'text that the values of the text and the call sites name, outside a '
        'Module Type and a Section, and of the body of a functor that is not '
        'nested, at each module of the file that applies it), %d of no '
        'parameter and %d of one; of two or more, no code: %s. '
        'Of Port_monad.v, the type fuel, and the types of one parameter '
        'ref, array and lazy_t, each its own code. '
        'The name of a code is o_ and the path of its type (o_T_ for the '
        'text), with its file abbreviated where the name would be longer '
        'than 70 characters.'
        % (len(a0), len(a1), ', '.join(big) or 'none',
           sum(1 for p, n in tents if n == 0),
           sum(1 for p, n in tents if n == 1),
           ', '.join(p for p, n in tbig) or 'none'))
o.write('(* ' + textwrap.fill(head, 77, subsequent_indent='   ')[0:] + '\n\n'
        '   This file follows no file of the compiler. *)\n\n')
o.write('From Stdlib Require Import ZArith String List.\n'
        'From SimplifyPort Require Import Port_monad.\n')
for m in dfiles:
    o.write('Require SimplifyPort.decl.%s.\n' % m)
for m in tfiles:
    o.write('Require SimplifyPort.%s.\n' % m)
o.write('From SimplifyPortAgainstModel Require Import SimplifyCodesSpec.\n\n')
o.write('#[local] Set Elimination Schemes.\n\n')
for m in dfiles:
    o.write('Module %s := SimplifyPort.decl.%s.\n' % (abbr['decl.' + m], m))
for m in tfiles:
    o.write('Module %s := SimplifyPort.%s.\n' % (abbr[m], m))
for n, p in deep:
    o.write('Module %s := %s.\n' % (n, p))
o.write('\n')
o.write('Inductive opaque0 : Type :=\n' + ''.join('| %s\n' % c for c, t in A0) + '.\n\n')
o.write('Inductive opaque1 : Type :=\n' + ''.join('| %s\n' % c for c, t in A1) + '.\n\n')
o.write('Definition El_o0 (o : opaque0) : Type :=\n  match o with\n' +
        ''.join(line2('  | %s =>' % c, t, '    ') for c, t in A0) + '  end.\n\n')
o.write('Definition El_o1 (o : opaque1) : Type -> Type :=\n  match o with\n' +
        ''.join(line2('  | %s =>' % c, '@' + t, '    ') for c, t in A1) + '  end.\n\n')
o.write('''Definition dcode : Type := code opaque0 opaque1.
Definition dEl : dcode -> Type := El El_o0 El_o1.

(* The code of a type, written where a code is asked, as at the use of a
   lemma over codes (a polymorphic declared function's), whose types are
   then those of the use by conversion. *)
Abbreviation dcode_of T := (@code_of opaque0 El_o0 opaque1 El_o1 T _).

(* THE CODE OF A TYPE, FROM ITS TEXT: one line for each declared type,
   and the structural types; an alias of a type is unfolded and looked
   at again; a type with none (a function) has no code. *)
Ltac unfold_head A :=
  let A' := eval red in A in
  lazymatch A' with
  | A => fail "no code"
  | _ => A'
  end.

Ltac decl_leaf A :=
  lazymatch A with
''')
for c, t in A0:
    o.write('  | %s =>\n' % t + line2('    constr:(@c_opaque opaque0 opaque1', c + ')', '      '))
for c, t in A1:
    o.write('  | %s ?X =>\n    let a := decl_code X in\n' % t + line2('    constr:(@c_opaque1 opaque0 opaque1', c + ' a)', '      '))
o.write('''  | _ => let A' := unfold_head A in decl_code A'
  end
with decl_code A := code_struct opaque0 opaque1 decl_leaf A.

#[global] Hint Extern 0 (Coded _ _ _ _ ?A) =>
  let c := decl_code A in
  exact (@Build_Coded opaque0 El_o0 opaque1 El_o1 A c (fun x : A => x))
  : typeclass_instances.
''')
o.close()
print(len(a0), len(a1), big, len(tents), tbig)
