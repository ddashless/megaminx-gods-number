import math,sys
exec(open('chain.py').read().split("if __name__")[0])
E=[(a,b) for a in range(12) for b in ADJ[a] if a<b]
C=[(a,b,c) for a,b in E for c in ADJ[a]&ADJ[b] if c>b]
def conn(m):
    r=m&-m
    while 1:
        o=r
        for a in range(12):
            if r>>a&1:
                for b in ADJ[a]:
                    if m>>b&1:r|=1<<b
        if r==o:return r==m
def bip(m):
    col={}
    for s in range(12):
        if m>>s&1 and s not in col:
            col[s]=0;q=[s]
            while q:
                a=q.pop()
                for b in ADJ[a]:
                    if m>>b&1:
                        if b not in col: col[b]=1-col[a];q.append(b)
                        elif col[b]==col[a]: return False
    return True
def cnt(R):
    return sum(1 for e in E if any(R>>x&1 for x in e)),sum(1 for c in C if any(R>>x&1 for x in c))
def lgG(R):
    e,c=cnt(R);return (math.lgamma(e+1)+math.lgamma(c+1))/math.log(10)-2*math.log10(2)+(c-1)*math.log10(3)+(0 if bip(R) else (e-1)*math.log10(2))
def ball(R,q):
    # log10 growth of positions per move, generating function over commuting face sets, by recursion on counts of words modulo commutation
    F=[f for f in range(12) if R>>f&1]
    ind=[0]*4 # independent sets by size
    import itertools
    for k in range(4):
        for s in itertools.combinations(F,k):
            if all(b not in ADJ[a] for a,b in itertools.combinations(s,2)): ind[k]+=1
    # growth series 1/sum(-1)^k ind_k (g/(1+g))^k with g(x)=4x or 2x+2x^2
    g=(lambda x:4*x) if not q else (lambda x:2*x+2*x*x)
    lo,hi=0,1
    def P(x):
        t=g(x)/(1+g(x));return sum((-1)**k*ind[k]*t**k for k in range(4))
    x=0
    while P(x)>0: x+=1e-4
    return -math.log10(x)
def pairs(lim):
    out=[]
    for R in range(1,4096):
        if not conn(R) or canon(R)!=R: continue
        st=[p for p in SYM if ap(p,R)==R];lR=lgG(R)
        R2=(R-1)&R
        while R2:
            if bin(R2).count('1')>1 and conn(R2) and min(ap(p,R2) for p in st)==R2:
                s=lR-lgG(R2)
                if 0.01<s<lim: out.append((R,R2,s,sum(1 for p in st if ap(p,R2)==R2)))
            R2=(R2-1)&R
    return out
