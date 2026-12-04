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

# gen_text_values.py REAL_DIR OUT.v HEAD.txt : writes OUT.v, the values
# of the types of Simplify's Rocq text, a part of the list of record
# (against_model/SimplifyTextValuesSpec.v): HEAD.txt, then for each type
# of the forms that the script reads (an Inductive or a Record of Type,
# in one sentence, outside a Module Type, a Section and a nested functor)
# that a file of REAL_DIR (and of its env/, flow/, inlining/, lifting/
# and unboxing/) defines, each constructor made and taken apart and each
# record made and projected, as calls that answer at once (left out: a
# record with parameters, a mutual inductive, and what takes a
# function); the types of a functor at each instance that a module at
# the top of the file makes; one predicate for each file that has an
# entry. REAL_DIR is a real build of the folder (make
# list-of-record). It follows no file of the compiler.
import sys, re, os, glob
real, out = sys.argv[1], sys.argv[2]
def strip_comments(s):
    o, d, i = [], 0, 0
    while i < len(s):
        if s.startswith('(*', i): d += 1; i += 2; continue
        if d and s.startswith('*)', i): d -= 1; i += 2; continue
        if d == 0:
            if s[i] == '"':
                j = s.index('"', i + 1); o.append(s[i:j + 1]); i = j + 1; continue
            o.append(s[i])
        elif s[i] == '\n': o.append('\n')
        i += 1
    return ''.join(o)
def split_top(s, sep):
    parts, d, cur, i = [], 0, '', 0
    while i < len(s):
        ch = s[i]
        if ch in '({[': d += 1
        if ch in ')}]': d -= 1
        if d == 0 and s.startswith(sep, i):
            parts.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    parts.append(cur)
    return [p.strip() for p in parts]
def is_fun(ty): return ('->' in ty) or re.search(r'\bM\b', ty)
def projs(n):
    def proj(i, k, p):
        if k == 1: return p
        if i == k - 1: return '(S %s)' % p
        return proj(i, k - 1, '(F %s)' % p)
    return [proj(i, n, 'p') for i in range(n)]
def params(s):
    ips = []
    for b in re.findall(r'[({]([^)}]*)[)}]', s):
        bm = re.match(r'\s*([^:]*):(.*)$', b)
        if bm:
            for x in bm.group(1).split(): ips.append((x, bm.group(2).strip()))
    return ips
def bind_block(bnames, e):
    if not bnames: return e
    groups = []
    for x, ty in bnames:
        if groups and groups[-1][1] == ty: groups[-1][0].append(x)
        else: groups.append(([x], ty))
    bl = ' '.join('(%s : %s)' % (' '.join(xs), ty) for xs, ty in groups)
    return '(exists ' + bl + ',\n     ' + e.replace('\n', '\n ') + ')'
stats = {}
def bump(k): stats[k] = stats.get(k, 0) + 1
def ind_entries(pre, iname, ips, body):
    out = []
    tyq = pre + iname + ''.join(' ' + x for x, _ in ips)
    ctors = []
    for c in split_top(body, '|'):
        if not c: continue
        mc = re.match(r"([A-Za-z_][A-Za-z0-9_']*)\s*(.*)$", c, re.S)
        cname, rest = mc.group(1), mc.group(2).strip()
        if rest.startswith(':'):
            args = split_top(rest[1:], '->')[:-1]
        else:
            args = [t for _, t in params(rest)]
        ctors.append((cname, args))
    for cname, args in ctors:
        if any(is_fun(a) for a in args): bump('ctor_fun'); continue
        n = len(args)
        cq = '@' + pre + cname + ''.join(' ' + x for x, _ in ips)
        if n == 0:
            mk = 'c = mk_call _ _ (fun _ : unit => ret (%s))' % cq
        else:
            mk = ('c = mk_call _ _\n      (fun p =>\n         ret (' + cq
                  + ''.join('\n           ' + x for x in projs(n)) + '))')
        out.append(bind_block(ips, mk)); bump('ctors')
        if n >= 1:
            xs = ['x%d' % (i + 1) for i in range(n)]
            tup = xs[0] if n == 1 else '(' + ', '.join(xs) + ')'
            other = '\n              | _ => None' if len(ctors) > 1 else ''
            inv = ('c = mk_call _ _\n      (fun r : %s =>\n         ret (match r with\n'
                   '              | %s%s => Some %s%s\n              end))'
                   % (tyq, pre + cname, ''.join(' ' + x for x in xs), tup, other))
            out.append(bind_block(ips, inv)); bump('inverses')
    return out
def rec_entries(pre, rname, ips, mk_name, fields):
    out = []
    if ips: bump('record_params'); return out
    if fields and not any(is_fun(ty) for _, ty in fields):
        n = len(fields)
        mk = ('c = mk_call _ _\n      (fun p =>\n         ret (' + pre + mk_name
              + ''.join('\n           ' + x for x in projs(n)) + '))')
        out.append(mk); bump('records')
    for fname, ty in fields:
        if is_fun(ty): continue
        out.append('c = mk_call _ _ (fun r : %s => ret (%s r))'
                   % (pre + rname, pre + fname)); bump('projections')
    return out
def sentences(text):
    # Rocq sentences: up to a '.' followed by white space, at depth 0.
    res, d, cur, i = [], 0, '', 0
    while i < len(text):
        ch = text[i]
        if ch == '"':
            j = text.index('"', i + 1); cur += text[i:j + 1]; i = j + 1; continue
        if ch in '({[': d += 1
        if ch in ')}]': d -= 1
        cur += ch
        if ch == '.' and d == 0 and (i + 1 == len(text) or text[i + 1].isspace()):
            res.append(cur.strip()); cur = ''
        i += 1
    return res
skip = {'Port_monad.v', 'Kit_laws.v', 'Kit_refuses.v', 'Kit_exception_cases.v'}
files = []
for f in sorted(glob.glob(os.path.join(real, '*.v'))):
    if os.path.basename(f) not in skip: files.append((f, 'SimplifyPort.' + os.path.basename(f)[:-2]))
for sub in ['env', 'flow', 'inlining', 'lifting', 'unboxing']:
    for f in sorted(glob.glob(os.path.join(real, sub, '*.v'))):
        files.append((f, 'SimplifyPort.%s.%s' % (sub, os.path.basename(f)[:-2])))
aliases = []
def alias(pre):
    p = pre.rstrip('.')
    if p not in aliases: aliases.append(p)
    return 'T%d.' % aliases.index(p)
groups = []
for f, md in files:
    text = strip_comments(open(f).read())
    stack, functors, ents = [], {}, []
    cur_functor = None
    for s in sentences(text):
        s1 = ' '.join(s.split())
        m = re.match(r"Module Type ([A-Za-z_][A-Za-z0-9_']*)\s*\.$", s1)
        if m: stack.append('#' + m.group(1)); continue
        m = re.match(r"Module ([A-Za-z_][A-Za-z0-9_']*)\s*\.$", s1)
        if m: stack.append(m.group(1)); continue
        m = re.match(r"Module ([A-Za-z_][A-Za-z0-9_']*)\s*\(.*\)\s*(<?:[^=]*)?\.$", s1)
        if m and ':=' not in s1:
            stack.append('!' + m.group(1)); functors[m.group(1)] = []; continue
        m = re.match(r"Module ([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([A-Za-z_][A-Za-z0-9_']*)\s*\(?\s*[A-Za-z_][A-Za-z0-9_'.]*\s*\)?\s*\.$", s1)
        if m and m.group(2) in functors and not stack:
            for rel, kind, a in functors[m.group(2)]:
                pre = alias(md + '.' + m.group(1) + '.' + ''.join(x + '.' for x in rel))
                ents.extend(ind_entries(pre, *a) if kind == 'i' else rec_entries(pre, *a))
                bump('at_instance')
            continue
        m = re.match(r"Section ([A-Za-z_][A-Za-z0-9_']*)\s*\.$", s1)
        if m: stack.append('%' + m.group(1)); continue
        m = re.match(r"End ([A-Za-z_][A-Za-z0-9_']*)\s*\.$", s1)
        if m:
            if stack and stack[-1].lstrip('#!%') == m.group(1): stack.pop()
            continue
        mi = re.match(r"Inductive ([A-Za-z_][A-Za-z0-9_']*)\s*((?:[({][^)}]*[)}]\s*)*):\s*Type\s*:=\s*(.*)\.$", s, re.S)
        mr = re.match(r"Record ([A-Za-z_][A-Za-z0-9_']*)\s*((?:[({][^)}]*[)}]\s*)*):\s*Type\s*:=\s*([A-Za-z_][A-Za-z0-9_']*)?\s*\{(.*)\}\s*\.$", s, re.S)
        if not (mi or mr): continue
        if any(x.startswith('#') or x.startswith('%') for x in stack):
            bump('in_signature_or_section'); continue
        fun_at = [i for i, x in enumerate(stack) if x.startswith('!')]
        if mi:
            body = mi.group(3).strip()
            if re.search(r'\bwith\b', body): bump('mutual'); continue
            a = (mi.group(1), params(mi.group(2)), body.lstrip('|').strip() and body); kind = 'i'
            a = (mi.group(1), params(mi.group(2)), body)
        else:
            fields = []
            for fd in split_top(mr.group(4), ';'):
                fm = re.match(r"\s*([A-Za-z_][A-Za-z0-9_']*)\s*:(.*)$", fd, re.S)
                if fm: fields.append((fm.group(1), ' '.join(fm.group(2).split())))
            a = (mr.group(1), params(mr.group(2)), mr.group(3) or ('Build_' + mr.group(1)), fields); kind = 'r'
        if fun_at:
            if len(fun_at) > 1 or fun_at[0] != 0: bump('nested_functor'); continue
            functors[stack[0][1:]].append((stack[1:], kind, a)); bump('in_functor'); continue
        pre = alias(md + '.' + ''.join(x + '.' for x in stack))
        ents.extend(ind_entries(pre, *a) if kind == 'i' else rec_entries(pre, *a))
    if ents: groups.append((md, ents))
def wrap(text):
    res = []
    for line in text.split('\n'):
        ind = len(line) - len(line.lstrip()) + 4
        while len(line) > 78:
            cut = line.rfind(' ', 0, 78)
            if cut <= ind: break
            res.append(line[:cut]); line = ' ' * ind + line[cut + 1:]
        res.append(line)
    return '\n'.join(res)
with open(out, 'w') as o:
    o.write(open(sys.argv[3]).read())
    o.write('From SimplifyPort Require Import Port_monad.\n')
    o.write('From SimplifyPortAgainstModel Require Import SimplifyCodesSpec\n  SimplifyCodesDecl SimplifyReachedSpec SimplifyDeclCallsSpec.\n')
    for md, _ in groups: o.write('Require %s.\n' % md)
    o.write('\n(* Short names of the modules of the text. *)\n')
    fmods = [md for _, md in files]
    for j, md in enumerate(fmods):
        if any(p == md or p.startswith(md + '.') for p in aliases):
            o.write('Module P%d := %s.\n' % (j, md))
    for j, p in enumerate(aliases):
        md = max((m_ for m_ in fmods if p == m_ or p.startswith(m_ + '.')), key=len)
        q = 'P%d' % fmods.index(md) + p[len(md):]
        line = 'Module T%d := %s.' % (j, q)
        if len(line) > 80: line = 'Module T%d :=\n  %s.' % (j, q)
        o.write(line + '\n')
    o.write('\n')
    names = []
    for md, ents in groups:
        n = 'tvalues_' + md.split('.', 1)[1].replace('.', '_')
        names.append(n)
        o.write('(* The values of the types of\n   %s. *)\n' % md)
        o.write(wrap('Definition %s (c : call) : Prop :=\n  %s.\n' % (n, '\n  \\/ '.join(ents))) + '\n\n')
    o.write('(* THE VALUES OF THE TEXT: of the types of Simplify\'s Rocq text of\n   the forms that the generator reads (the head). *)\n')
    o.write('Definition text_values (c : call) : Prop :=\n  %s.\n' % '\n  \\/ '.join(x + ' c' for x in names))
sys.stderr.write('%s %d groups\n' % (stats, len(groups)))
