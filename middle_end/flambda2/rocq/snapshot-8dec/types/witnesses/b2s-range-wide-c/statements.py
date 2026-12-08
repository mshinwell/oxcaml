#!/usr/bin/env python3
# usage: statements.py OLD.v NEW.v
# The statements of the theorems, lemmas and definitions of two files,
# compared by name. A statement is the text from the keyword to the
# line "Proof." (a theorem or a lemma) or to the next empty line (a
# definition), with its spaces made one.
import re, sys
def stmts(path):
    out = {}
    lines = open(path).read().split('\n')
    i = 0
    while i < len(lines):
        m = re.match(r'(Theorem|Lemma|Definition)\s+(\w+)', lines[i])
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        j = i
        body = []
        while j < len(lines):
            l = lines[j]
            if kind != 'Definition' and l.startswith('Proof.'):
                break
            if kind == 'Definition' and l.strip() == '':
                break
            body.append(l)
            j += 1
        out[name] = (kind, ' '.join(' '.join(body).split()))
        i = j
    return out
a = stmts(sys.argv[1]); b = stmts(sys.argv[2])
th = [n for n in a if a[n][0] == 'Theorem']
print('theorems of OLD: %d; in NEW with the same statement: %d'
      % (len(th), len([n for n in th if n in b and a[n] == b[n]])))
print('names of OLD: %d; of NEW: %d' % (len(a), len(b)))
print('same statement: %d' % len([n for n in a if n in b and a[n] == b[n]]))
print('CHANGED: ' + ' '.join(n for n in a if n in b and a[n] != b[n]))
print('GONE: ' + ' '.join(n for n in a if n not in b))
print('NEW: ' + ' '.join(n for n in b if n not in a))
