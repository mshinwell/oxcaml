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

# listed_types.py DECL_DIR OUT: the declared types that the generated
# part of the list of record names (the types written in the input or
# the answer of each first-order declared call and each declared
# constant that gen_calls.py takes, and each declared inductive and
# record that it takes apart), each with its kind (OPAQUE: a
# Parameter; ALIAS: a Definition of a type, with its target; INDUCTIVE
# or RECORD), resolved to its path under SimplifyPort.decl. A script
# over the sources: it reads names, not Rocq's elaboration.
import re, os, sys, glob
decl, out = sys.argv[1], sys.argv[2]
KW = set('M forall fun Type Prop Set list option prod unit bool Z nat string int exn ref array tuple3 tuple4 tuple5 tuple6 fmt_args result exception'.split())
defs = {}      # path -> (kind, detail)
uses = []      # (file, stack, typestring)
aliases = {}   # file -> {Alias: Target}
ftypes = {}    # (file, stack-tuple) -> set of local type names
def split_top(s, sep):
    parts, d, cur, i = [], 0, '', 0
    while i < len(s):
        ch = s[i]
        if ch in '({[': d += 1
        if ch in ')}]': d -= 1
        if d == 0 and s.startswith(sep, i): parts.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    parts.append(cur); return [p.strip() for p in parts]
files = sorted(glob.glob(os.path.join(decl, '*.v')))
for f in files:
    base = os.path.basename(f)[:-2]; stack = []; aliases[base] = {}
    lines = open(f).read().split('\n'); li = 0
    while li < len(lines):
        line = lines[li]; li += 1
        m = re.match(r'\s*Module\s+Type\s+(\w+)\s*\.\s*$', line)
        if m: stack.append('#' + m.group(1)); continue
        m = re.match(r'\s*Module\s+(\w+)\s*:=\s*([\w.]+)\s*\.\s*$', line)
        if m: aliases[base]['.'.join([x for x in stack] + [m.group(1)])] = m.group(2); continue
        m = re.match(r'\s*Module\s+(\w+)\s*\.\s*$', line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r'\s*End\s+(\w+)\s*\.\s*$', line)
        if m and stack and stack[-1].lstrip('#') == m.group(1): stack.pop(); continue
        if any(x.startswith('#') for x in stack): continue
        path = lambda n: '.'.join([base] + stack + [n])
        m = re.match(r"\s*Parameter\s+([\w']+)\s*:\s*(.*)\.\s*$", line)
        if m:
            name, ty = m.group(1), m.group(2)
            if re.fullmatch(r'(forall\s*\{?[^,]*\}?,\s*)?(Type\s*->\s*)*Type', ty.strip()) or re.fullmatch(r'Type(\s*->\s*Type)*', ty.strip()):
                defs[path(name)] = ('OPAQUE', ty.strip()); ftypes.setdefault((base, tuple(stack)), set()).add(name); continue
            # as gen_calls.py: a first-order call (answer in M, no
            # argument with an arrow or M) or a constant (no argument)
            mb = re.match(r'forall\s+((?:[({][^)}]*[)}]\s*)+),\s*(.*)$', ty)
            rest = mb.group(2) if mb else ty
            parts = split_top(rest, '->'); ret, args = parts[-1], parts[:-1]
            if re.match(r'M\b', ret):
                if any(('->' in a) or re.search(r'\bM\b', a) for a in args) or '->' in ret: continue
            elif args or re.match(r'(Type|Set|Prop)\b', ret) or '->' in rest: continue
            uses.append((base, tuple(stack), rest)); continue
        m = re.match(r"\s*Definition\s+([\w']+)\s*((?:\([^)]*\)\s*)*):\s*Type\s*:=\s*(.*)\.\s*$", line)
        if m:
            defs[path(m.group(1))] = ('ALIAS', m.group(3).strip()); ftypes.setdefault((base, tuple(stack)), set()).add(m.group(1)); continue
        m = re.match(r"\s*(Inductive|Record)\s+([\w']+)\b", line)
        if m:
            defs[path(m.group(2))] = (m.group(1).upper(), ''); ftypes.setdefault((base, tuple(stack)), set()).add(m.group(2))
            # the arguments of its constructors are named by the list (made and taken apart)
            body = line
            while not body.rstrip().endswith('.') and li < len(lines): body += ' ' + lines[li]; li += 1
            uses.append((base, tuple(stack), body.split(':=', 1)[-1]))
            continue
filenames = set(os.path.basename(f)[:-2] for f in files)
def resolve(base, stack, q):
    parts = q.split('.')
    if len(parts) == 1:
        for k in range(len(stack), -1, -1):
            if parts[0] in ftypes.get((base, tuple(stack[:k])), ()): return '.'.join([base] + list(stack[:k]) + parts)
        return None
    for k in range(len(stack), -1, -1):
        cand = '.'.join(list(stack[:k]) + [parts[0]])
        if cand in aliases[base]:
            tgt = aliases[base][cand]
            return resolve_global(tgt.split('.') + parts[1:], base, stack)
        if '.'.join([base] + list(stack[:k]) + parts) in defs: return '.'.join([base] + list(stack[:k]) + parts)
    return resolve_global(parts, base, stack)
def resolve_global(parts, base, stack):
    if parts[0] in filenames:
        p = '.'.join(parts)
        if p in defs: return p
        # an alias module inside the target file
        f = parts[0]
        for i in range(len(parts) - 1, 1, -1):
            a = '.'.join(parts[1:i])
            if a in aliases.get(f, {}):
                return resolve_global(aliases[f][a].split('.') + parts[i:], f, [])
        return p if p in defs else None
    return None
listed = set(); unresolved = set()
def note(base, stack, ty):
    for tok in re.findall(r"[A-Za-z_][\w'.]*", ty):
        tok = tok.rstrip('.')
        if tok in KW or tok[0].islower() and '.' not in tok and tok not in ('t',) and not any(tok in s for (b, st), s in ftypes.items() if b == base): continue
        r = resolve(base, list(stack), tok)
        if r: listed.add(r)
        elif '.' in tok or tok[0].isupper(): unresolved.add(tok)
for base, stack, ty in uses: note(base, stack, ty)
# aliases: their targets are listed too
changed = True
while changed:
    changed = False
    for p in list(listed):
        k, d = defs.get(p, ('', ''))
        if k == 'ALIAS':
            base = p.split('.')[0]; st = p.split('.')[1:-1]
            for tok in re.findall(r"[A-Za-z_][\w'.]*", d):
                r = resolve(base, st, tok)
                if r and r not in listed: listed.add(r); changed = True
o = open(out, 'w')
o.write('''LISTED-TYPES: THE TYPES THAT THE LIST OF RECORD NAMES, FOR A SCRIPT
(made by tools/listgen/listed_types.py from the decl/ of the real build;
a script over the sources, by names; see its head). One line each:
  STRUCT <rocq type>                  a structural code
  <KIND> SimplifyPort.decl.<path> [-> <target as written>]
KIND is OPAQUE (a Parameter: its own code), ALIAS (a Definition of a
type; the code of its target), INDUCTIVE or RECORD (its own code).
Only the declared types that an input or an answer of a generated
entry names are listed (and the targets of aliases). The types of
Simplify's Rocq text are not listed here: gen_codes_decl.py reads them
from the files of the text.
''')
for s in ['unit', 'bool', 'Z', 'nat', 'string', 'int (= Z)', 'prod', 'list', 'option', 'tuple3', 'tuple4', 'tuple5', 'tuple6', 'exn', 'exn_payload', 'ref', 'array']:
    o.write('STRUCT %s\n' % s)
for p in sorted(listed):
    k, d = defs[p]
    o.write('%s SimplifyPort.decl.%s%s\n' % (k, p, (' -> ' + d) if k == 'ALIAS' else (' : ' + d if k == 'OPAQUE' and d != 'Type' else '')))
o.write('\nNOT LISTED: the declared types that no generated entry names (they may\nbe named by a hand-written site of SimplifyCallSites.v, or not at all):\n')
for p in sorted(p for p in defs if p not in listed):
    o.write('NOTLISTED %s SimplifyPort.decl.%s\n' % (defs[p][0], p))
o.close()
print(len(listed), 'listed of', len(defs), 'declared types;', len(unresolved), 'tokens unresolved')
open(out + '.unresolved', 'w').write('\n'.join(sorted(unresolved)) + '\n')
