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

# gen_calls.py DECL_DIR OUT.v HEAD.txt : writes OUT.v, the declared part
# of the list of record (against_model/SimplifyDeclCallsSpec.v): HEAD.txt,
# then, for each file of DECL_DIR/*.v and for Port_monad.v of the
# directory above it, a predicate of calls and one of values where the
# file has entries of the forms that the script reads, and their unions
# [decl_calls] and [decl_values]. DECL_DIR is the decl/ of a real
# build of the folder (make list-of-record). It follows no file of the
# compiler.
import sys, re, os, glob
decl, out = sys.argv[1], sys.argv[2]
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
def binders(ty):
    m = re.match(r'forall\s+((?:[({][^)}]*[)}]\s*)+),\s*(.*)$', ty)
    if not m: return [], ty
    bs = re.findall(r'[({]([^)}]*)[)}]', m.group(1))
    return bs, m.group(2)

def bind_block(bnames, e):
    if not bnames: return e
    groups = []
    for x, ty in bnames:
        if groups and groups[-1][1] == ty: groups[-1][0].append(x)
        else: groups.append(([x], ty))
    bl = ' '.join('(%s : %s)' % (' '.join(xs), ty) for xs, ty in groups)
    return '(exists ' + bl + ',\n     ' + e.replace('\n', '\n ') + ')'
def projs(n):
    def proj(i, k, p):
        if k == 1: return p
        if i == k - 1: return '(S %s)' % p
        return proj(i, k - 1, '(F %s)' % p)
    return [proj(i, n, 'p') for i in range(n)]
def is_fun(ty): return ('->' in ty) or re.search(r'\bM\b', ty)
def const_entry(fi, stack, name, bs):
    bn = []
    for b in bs:
        bm = re.match(r'\s*([^:]*):(.*)$', b)
        for x in bm.group(1).split(): bn.append((x, bm.group(2).strip()))
    q = 'D%d.' % fi + '.'.join(stack + [name])
    head = '@' + q + ''.join(' ' + x for x, _ in bn) if bn else q
    stats['constants'] = stats.get('constants', 0) + 1
    return bind_block(bn, 'c = mk_call _ _ (fun _ : unit => ret (%s))' % head)
def value_entries(fi, stack, iname, ips, ctors):
    out = []
    pre = 'D%d.' % fi + ''.join(x + '.' for x in stack)
    tyq = pre + iname + ''.join(' ' + x for x, _ in ips)
    for cname, args in ctors:
        if any(is_fun(a) for a in args):
            stats['ctor_fun'] = stats.get('ctor_fun', 0) + 1; continue
        n = len(args)
        cq = '@' + pre + cname + ''.join(' ' + x for x, _ in ips)
        if n == 0:
            mk = 'c = mk_call _ _ (fun _ : unit => ret (%s))' % cq
        else:
            mk = ('c = mk_call _ _\n      (fun p =>\n         ret (' + cq
                  + ''.join('\n           ' + x for x in projs(n)) + '))')
        out.append(bind_block(ips, mk)); stats['ctors'] = stats.get('ctors', 0) + 1
        if n >= 1:
            xs = ['x%d' % (i + 1) for i in range(n)]
            tup = xs[0] if n == 1 else '(' + ', '.join(xs) + ')'
            other = '\n              | _ => None' if len(ctors) > 1 else ''
            inv = ('c = mk_call _ _\n      (fun r : %s =>\n         ret (match r with\n'
                   '              | %s%s => Some %s%s\n              end))'
                   % (tyq, pre + cname, ''.join(' ' + x for x in xs), tup, other))
            out.append(bind_block(ips, inv)); stats['inverses'] = stats.get('inverses', 0) + 1
    return out
def record_entries(fi, stack, rname, fields):
    out = []
    pre = 'D%d.' % fi + ''.join(x + '.' for x in stack)
    if fields and not any(is_fun(ty) for _, ty in fields):
        n = len(fields)
        mk = ('c = mk_call _ _\n      (fun p =>\n         ret (' + pre + 'Build_' + rname
              + ''.join('\n           ' + x for x in projs(n)) + '))')
        out.append(mk); stats['records'] = stats.get('records', 0) + 1
    for fname, ty in fields:
        if is_fun(ty): continue
        out.append('c = mk_call _ _ (fun r : %s => ret (%s r))' % (pre + rname, pre + fname))
        stats['projections'] = stats.get('projections', 0) + 1
    return out
stats = {'calls': 0, 'higher': 0, 'other': 0}
files = sorted(glob.glob(os.path.join(decl, '*.v')))
mods = ['SimplifyPort.decl.' + os.path.basename(f)[:-2] for f in files]
pm = os.path.join(os.path.dirname(os.path.normpath(decl)), 'Port_monad.v')
files.append(pm); mods.append('SimplifyPort.Port_monad')
defs, names, vnames = [], [], []
for f in files:
    base = os.path.basename(f)[:-2]
    stack = []; entries = []; ventries = []
    lines = open(f).read().split('\n')
    li = 0
    while li < len(lines):
        line = lines[li]; li += 1
        # AN INDUCTIVE: its constructors, made and taken apart, as calls.
        mi = re.match(r'\s*Inductive\s+([A-Za-z_][A-Za-z0-9_\']*)\s*((?:\([^)]*\)\s*)*):\s*Type\s*:=\s*$', line)
        if mi and not any(x.startswith('#') for x in stack):
            iname = mi.group(1)
            ips = []
            for b in re.findall(r'\(([^)]*)\)', mi.group(2)):
                bm = re.match(r'\s*([^:]*):(.*)$', b)
                for x in bm.group(1).split(): ips.append((x, bm.group(2).strip()))
            ctors = []
            while li < len(lines):
                cl = lines[li]
                mc = re.match(r'\s*\|\s*([A-Za-z_][A-Za-z0-9_\']*)\s*:\s*(.*?)\s*(\.)?\s*$', cl)
                if not mc: break
                li += 1
                cparts = split_top(mc.group(2), '->')
                ctors.append((mc.group(1), cparts[:-1]))
                if mc.group(3): break
            ventries.extend(value_entries(files.index(f), stack, iname, ips, ctors))
            continue
        # A RECORD on one line: its constructor and its projections.
        mr = re.match(r'\s*Record\s+([A-Za-z_][A-Za-z0-9_\']*)\s*:\s*Type\s*:=\s*\{(.*)\}\s*\.\s*$', line)
        if mr and not any(x.startswith('#') for x in stack):
            rname = mr.group(1)
            fields = []
            for fd in split_top(mr.group(2), ';'):
                fm = re.match(r'\s*([A-Za-z_][A-Za-z0-9_\']*)\s*:(.*)$', fd)
                if fm: fields.append((fm.group(1), fm.group(2).strip()))
            ventries.extend(record_entries(files.index(f), stack, rname, fields))
            continue
        m = re.match(r'\s*Module\s+Type\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\.\s*$', line)
        if m: stack.append('#' + m.group(1)); continue
        m = re.match(r'\s*Module\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\.\s*$', line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r'\s*End\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\.\s*$', line)
        if m and stack and stack[-1].lstrip('#') == m.group(1): stack.pop(); continue
        m = re.match(r'\s*Parameter\s+([A-Za-z_][A-Za-z0-9_\']*)\s*:\s*(.*)\.\s*$', line)
        if not m: continue
        name, ty = m.group(1), m.group(2)
        if any(x.startswith('#') for x in stack):
            stats['signature'] = stats.get('signature', 0) + 1; continue
        bs, rest = binders(ty)
        parts = split_top(rest, '->')
        ret = parts[-1]; args = parts[:-1]
        if not re.match(r'M\b', ret):
            stats['other'] += 1
            if not args and not re.match(r'(Type|Set|Prop)\b', ret) and '->' not in rest:
                ventries.append(const_entry(files.index(f), stack, name, bs))
            continue
        if any(('->' in a) or re.search(r'\bM\b', a) for a in args) or '->' in ret:
            stats['higher'] += 1; continue
        q = 'D%d.' % files.index(f) + '.'.join(stack + [name])
        n = len(args)
        bnames = []
        for b in bs:
            bm = re.match(r'\s*([^:]*):(.*)$', b)
            for x in bm.group(1).split(): bnames.append((x, bm.group(2).strip()))
        head = '@' + q + ''.join(' ' + x for x, _ in bnames) if bnames else q
        if n == 0:
            fun = '(fun _ : unit => %s)' % head
        else:
            def proj(i, k, p):  # argument i (0-based) of a tuple of k, nested left
                if k == 1: return p
                if i == k - 1: return '(S %s)' % p
                return proj(i, k - 1, '(F %s)' % p)
            fun = '(fun p => %s%s)' % (head, ''.join(' ' + proj(i, n, 'p') for i in range(n)))
        e = 'c = mk_call _ _ ' + fun
        if len(e) > 74:
            argsx = [proj(i, n, 'p') for i in range(n)] if n else []
            if n == 0:
                e = 'c = mk_call _ _\n      (fun _ : unit =>\n         %s)' % head
            else:
                e = ('c = mk_call _ _\n      (fun p =>\n         ' + head
                     + ''.join('\n           ' + x for x in argsx) + ')')
        if bnames:
            groups = []
            for x, ty in bnames:
                if groups and groups[-1][1] == ty: groups[-1][0].append(x)
                else: groups.append(([x], ty))
            bl = ' '.join('(%s : %s)' % (' '.join(xs), ty) for xs, ty in groups)
            e = '(exists ' + bl + ',\n     ' + e.replace('\n', '\n ') + ')'
        entries.append(e); stats['calls'] += 1
    if ventries:
        vn = 'values_' + base
        defs.append('(* The values of %s: constants, constructors made and taken\n   apart, records made and projected. *)\n' % mods[files.index(f)])
        defs.append('Definition %s (c : call) : Prop :=\n  %s.\n' % (vn, '\n  \\/ '.join(ventries)))
        vnames.append(vn)
    if entries:
        dn = 'calls_' + base
        defs.append('(* The calls of %s. *)\n' % mods[files.index(f)])
        defs.append('Definition %s (c : call) : Prop :=\n  %s.\n' % (dn, '\n  \\/ '.join(entries)))
        names.append(dn)
def wrap(text):
    res = []
    for line in text.split('\n'):
        while len(line) > 78:
            ind = len(line) - len(line.lstrip()) + 4
            cut = line.rfind(' ', 0, 78)
            if cut <= ind: break
            res.append(line[:cut]); line = ' ' * ind + line[cut + 1:]
        res.append(line)
    return '\n'.join(res)
defs = [wrap(d) for d in defs]
# Short names of the submodules whose names do not fit a line.
longmods = []
for d in defs:
    for l in d.split('\n'):
        if len(l) > 80:
            for tok in l.split():
                tok = tok.lstrip('@(')
                if len(tok) > 60 and '.' in tok:
                    pm_ = tok.rsplit('.', 1)[0]
                    if pm_ not in longmods: longmods.append(pm_)
def shorten(d):
    for j, m_ in enumerate(longmods):
        d = d.replace(m_ + '.', 'L%d.' % j)
    return d
defs = [wrap(shorten(d)) for d in defs]
with open(out, 'w') as o:
    o.write(open(sys.argv[3]).read())
    for md in mods:
        o.write('Require %s.\n' % md)
    o.write('\n(* The parts of a tuple, short. *)\n')
    o.write('Definition F {A B : Type} (p : A * B) : A := fst p.\n')
    o.write('Definition S {A B : Type} (p : A * B) : B := snd p.\n')
    o.write('\n(* Short names of the declared modules. *)\n')
    for i, md in enumerate(mods):
        o.write('Module D%d := %s.\n' % (i, md))
    for j, m_ in enumerate(longmods):
        o.write('Module L%d := %s.\n' % (j, m_))
    o.write('\n')
    o.write('\n'.join(defs))
    o.write('\n(* THE LIST: the declared calls, first order as written, of the forms\n   that the head names; those left out are named there. *)\n')
    o.write('Definition decl_calls (c : call) : Prop :=\n  %s.\n' % '\n  \\/ '.join(n + ' c' for n in names))
    o.write('\n(* THE VALUES: the declared constants, and the constructors and records\n   of the declared types, of the forms that the head names, made and\n   taken apart, as calls that answer at once. *)\n')
    o.write('Definition decl_values (c : call) : Prop :=\n  %s.\n' % '\n  \\/ '.join(n + ' c' for n in vnames))
print(stats, len(names))
