NB=[[1,2,3,4,5]]+[None]*11
U=lambda i:1+i%5
L=lambda i:6+i%5
for i in range(5):
    NB[U(i)]=[0,U(i-1),L(i),L(i+1),U(i+1)];NB[L(i)]=[11,L(i+1),U(i),U(i-1),L(i-1)]
NB[11]=[L(4-i) for i in range(5)]
ADJ=[set(x) for x in NB]
OPP=[next(g for g in range(12) if g!=f and g not in ADJ[f] and not(ADJ[f]&ADJ[g])) for f in range(12)]
SYM=[]
for a in range(12):
    for k in range(5):
        for d in(1,4):
            p=[None]*12;p[0]=a
            for i in range(5): p[NB[0][i]]=NB[a][(k+i*d)%5]
            for f in range(12):
                if p[f] is None: p[f]=OPP[p[OPP[f]]]
            SYM.append(tuple(p))
def ap(p,m): return sum(1<<p[f] for f in range(12) if m>>f&1)
