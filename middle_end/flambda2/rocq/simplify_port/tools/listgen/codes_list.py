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

# codes_list.py split IN.v OUT.json: a list as gen_calls.py or
# gen_text_values.py writes it (entries over types), read into its head,
# its definitions of entries, and its other text; each entry put over
# codes: "exists (A : Type)" binds a code, and each use of the bound name
# is the type of that code, (dEl A).
# codes_list.py probe OUT.json PROBE.v HEAD.v: the file PROBE.v, HEAD.v
# (decl-probehead.v or text-probehead.v) then one goal for each entry,
# that prints KEEP n where Rocq elaborates the entry and DROP n where not.
# codes_list.py write OUT.json PROBE.out NEW.v CHECK.v CHECKHEAD.v: the
# list with the entries kept, and the check file: CHECKHEAD.v, then Check
# of each kept entry, Fail Check of each dropped one.
# codes_list.py leftout OUT.json PROBE.out LEFT_OUT.txt: the tracked list
# of the entries left out (left_out_decl.txt, left_out_text.txt), from
# what Rocq printed when it compiled PROBE.v.
# HOW THE LISTS OF THE ENTRIES LEFT OUT ARE MADE AGAIN WITH ROCQ (not a
# step of make list-of-record, nor of the gate): split, probe with the
# probe head, compile PROBE.v (rocq compile, the flags of
# tools/against_model.sh) against a build of against_model/ that has the
# files that the probe head requires, then leftout.
# codes_list.py decisions OUT.json LEFT_OUT.txt PROBE.out: the answers of
# the probe without Rocq, from the tracked list of the entries left out
# (each entry, then a line %%): DROP n for an entry of that list, KEEP n
# for every other; it stops if an entry of the list is not one entry of
# OUT.json exactly once. The check file that write makes from them asks
# Rocq of each answer when it is compiled ("Check", "Fail Check").
import re, sys, json

def match_paren(s, i):
    # s[i] == '(' ; index of its match
    d = 0
    for j in range(i, len(s)):
        if s[j] == '(': d += 1
        elif s[j] == ')':
            d -= 1
            if d == 0: return j
    raise ValueError('unbalanced')

def to_codes(entry):
    m = re.match(r'\(exists \(([^:]*):\s*Type\),', entry, re.S)
    if not m: return entry
    names = m.group(1).split()
    body = entry[m.end():]
    for n in names:
        body = re.sub(r'(?<![\w.])%s(?![\w.])' % re.escape(n), '(dEl %s)' % n, body)
    return wrap(entry[:m.start(1)] + m.group(1) + ': dcode),' + body)

def wrap(text):
    # a line longer than 80 is broken at its last space before column
    # 78, the rest indented four more (Rocq reads them the same)
    out = []
    for line in text.split('\n'):
        while len(line) > 80:
            ind = len(line) - len(line.lstrip())
            k = line.rfind(' ', ind + 1, 78)
            if k <= ind: break
            out.append(line[:k])
            line = ' ' * (ind + 4) + line[k + 1:]
        out.append(line)
    return '\n'.join(out)

def split_entries(rhs):
    # rhs: the text after ":=", up to the final "."; disjuncts at depth 0
    parts = []; d = 0; cur = ''
    i = 0
    while i < len(rhs):
        ch = rhs[i]
        if ch == '(': d += 1
        elif ch == ')': d -= 1
        if d == 0 and rhs.startswith('\\/', i):
            parts.append(cur); cur = ''; i += 2; continue
        cur += ch; i += 1
    parts.append(cur)
    return [p.strip() for p in parts]

def split(inp, out):
    s = open(inp).read()
    items = []  # ('text', t) or ('def', name, header, [entries])
    pos = 0
    for m in re.finditer(r'^Definition ((?:calls|values|tvalues)_\w+) \(c : call\) : Prop :=\n', s, re.M):
        start = m.start()
        end = s.index('.\n', m.end())
        # the definition ends at the first ".\n" at depth 0
        d = 0; j = m.end()
        while True:
            ch = s[j]
            if ch == '(': d += 1
            elif ch == ')': d -= 1
            elif ch == '.' and d == 0 and s[j + 1] == '\n' and not s[j - 1].isalnum(): break
            elif ch == '.' and d == 0 and s[j + 1] == '\n' and s[j-1] == ')': break
            j += 1
        items.append(['text', s[pos:start]])
        rhs = s[m.end():j]
        ents = [to_codes(e) for e in split_entries(rhs)]
        items.append(['def', m.group(1), ents])
        pos = j + 2
    items.append(['text', s[pos:]])
    json.dump(items, open(out, 'w'))
    n = sum(len(it[2]) for it in items if it[0] == 'def')
    print('definitions', sum(1 for it in items if it[0] == 'def'), 'entries', n)

def probe(js, out, head):
    items = json.load(open(js))
    o = open(out, 'w')
    o.write(open(head).read())
    k = 0
    for it in items:
        if it[0] != 'def': continue
        for e in it[2]:
            o.write('Goal True.\n  tryif (let _ := constr:(fun c : call =>\n%s) in idtac)\n'
                    '  then idtac "KEEP %d" else idtac "DROP %d".\n  exact I.\nQed.\n' % (e, k, k))
            k += 1
    print('probes', k)

def write(js, probeout, newv, checkv, checkhead):
    items = json.load(open(js))
    res = {}
    for l in open(probeout):
        m = re.match(r'(KEEP|DROP) (\d+)$', l.strip())
        if m: res[int(m.group(2))] = m.group(1)
    o = open(newv, 'w'); c = open(checkv, 'w'); c.write(open(checkhead).read())
    k = 0; kept = dropped = 0
    for it in items:
        if it[0] == 'text': o.write(it[1]); continue
        keep = []
        for e in it[2]:
            r = res[k]; k += 1
            if r == 'KEEP':
                keep.append(e); kept += 1
                c.write('Check (fun c : call =>\n%s\n  ).\n' % e)
            else:
                dropped += 1
                c.write('Fail Check (fun c : call =>\n%s\n  ).\n' % e)
        body = '\n  \\/ '.join(keep) if keep else 'False'
        o.write('Definition %s (c : call) : Prop :=\n  %s.\n' % (it[1], body))
    print('kept', kept, 'dropped', dropped)

def decisions(js, leftout, out):
    items = json.load(open(js))
    text = ''.join(l for l in open(leftout) if not l.startswith('#'))
    left = [e.strip('\n') for e in text.split('\n%%\n') if e.strip()]
    ents = [e for it in items if it[0] == 'def' for e in it[2]]
    for e in left:
        if ents.count(e) != 1:
            raise SystemExit('left out but found %d times: %s' % (ents.count(e), e[:60]))
    o = open(out, 'w')
    for k, e in enumerate(ents):
        o.write('%s %d\n' % ('DROP' if e in left else 'KEEP', k))
    print('entries', len(ents), 'left out', len(left))

LEFT_OUT_HEAD = '''# THE ENTRIES LEFT OUT of the %s list: those whose input or answer has no
# code. Each entry as tools/listgen/codes_list.py split writes it, and a line
# %%%% after it. Made by codes_list.py leftout, from the answers of a probe
# (codes_list.py probe, compiled by Rocq).
'''

def leftout(js, probeout, out):
    items = json.load(open(js))
    res = {}
    for l in open(probeout):
        m = re.match(r'(KEEP|DROP) (\d+)$', l.strip())
        if m: res[int(m.group(2))] = m.group(1)
    ents = [e for it in items if it[0] == 'def' for e in it[2]]
    if sorted(res) != list(range(len(ents))):
        raise SystemExit('the probe answered %d of %d entries' % (len(res), len(ents)))
    kind = 'declared' if 'calls_' in ''.join(it[1] for it in items if it[0] == 'def') else 'text'
    left = [e for k, e in enumerate(ents) if res[k] == 'DROP']
    open(out, 'w').write(LEFT_OUT_HEAD % kind + ''.join(e + '\n%%\n' for e in left))
    print('entries', len(ents), 'left out', len(left))

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'split': split(*sys.argv[2:4])
    elif cmd == 'probe': probe(*sys.argv[2:5])
    elif cmd == 'write': write(*sys.argv[2:7])
    elif cmd == 'decisions': decisions(*sys.argv[2:5])
    elif cmd == 'leftout': leftout(*sys.argv[2:5])
