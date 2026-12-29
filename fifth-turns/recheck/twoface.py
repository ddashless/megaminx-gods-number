# first levels of the two-face group (faces 0 and 1), counted from gens.txt: python3 twoface.py fifth|face depth
import sys
g=[bytes(map(int,l.split())) for l in open('gens.txt')][:2]
mv=[i for i in range(120) if any(h[i]!=i for h in g)]
T=[]
for h in g:
    t=bytes(range(120));ps=[]
    for p in range(4): t=bytes(h[v] for v in t);ps.append(t+bytes(range(120,256)))
    T+=ps if sys.argv[1]=='face' else [ps[0],ps[3]]
s=bytes(mv);prev=set();cur={s};out=[1]
for d in range(int(sys.argv[2])):
    n={x.translate(t) for x in cur for t in T}-cur-prev;prev,cur=cur,n;out.append(len(n))
print(sys.argv[1],out)
