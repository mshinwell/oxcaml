# strip.py FILE : the file with its comments taken out (nested), and
# its blank lines.
import sys
s=open(sys.argv[1]).read()
out=[];depth=0;i=0
while i<len(s):
    if s.startswith('(*',i): depth+=1;i+=2
    elif s.startswith('*)',i) and depth>0: depth-=1;i+=2
    else:
        if depth==0: out.append(s[i])
        i+=1
print('\n'.join(l.rstrip() for l in ''.join(out).splitlines() if l.strip()))
