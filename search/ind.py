# Independent check of the Megaminx model, written from 3D coordinates and permutation groups only (no code shared with stage.h).
import math,itertools,sys
g=(1+5**.5)/2
F=[]
for a in(1,-1):
    for b in(1,-1): F+= [(0,a*g,b),(a*g,b,0),(b,0,a*g)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def rot(v,k,t):
    n=math.sqrt(dot(k,k));k=tuple(x/n for x in k);c=cr(k,v);d=dot(k,v)
    return tuple(v[i]*math.cos(t)+c[i]*math.sin(t)+k[i]*d*(1-math.cos(t)) for i in range(3))
adj=lambda a,b:a!=b and dot(F[a],F[b])>1
near=lambda v:min(range(12),key=lambda f:sum((x-y)**2 for x,y in zip(v,F[f])))
E=[(a,b) for a in range(12) for b in range(12) if adj(a,b)]           # edge stickers: (on face, other face)
C=[(a,frozenset((b,c))) for a in range(12) for b,c in itertools.combinations(range(12),2) if adj(a,b) and adj(a,c) and adj(b,c)]
assert len(E)==60 and len(C)==60
S=[('e',)+s for s in E]+[('c',)+s for s in C];ix={s:i for i,s in enumerate(S)}
def gen(f):
    q=[near(rot(F[x],F[f],2*math.pi/5)) for x in range(12)]
    p=[]
    for s in S:
        faces={s[1],s[2]} if s[0]=='e' else {s[1]}|s[2]
        if f not in faces: p.append(ix[s])
        elif s[0]=='e': p.append(ix[('e',q[s[1]],q[s[2]])])
        else: p.append(ix[('c',q[s[1]],frozenset(q[x] for x in s[2]))])
    return p
GEN=[gen(f) for f in range(12)]
def order(fs):
    from sympy.combinatorics import Permutation,PermutationGroup
    return PermutationGroup([Permutation(GEN[f]) for f in fs]).order()
if __name__=='__main__':
    # find an isometry-labelled chain: faces 0..11 of stage.h -> here, by matching the adjacency graph
    exec(open('sym.py').read())
    def ext(m):
        k=len(m)
        if k==12: return m
        for f in range(12):
            if f not in m and all((j in ADJ[k])==adj(f,m[j]) for j in range(k)):
                r=ext(m+[f])
                if r: return r
    M=ext([]);print('labels',M)
    chain=[0xfff,0x1ff,0xff,0x7f,0x3f,0x1f,0xf,7,3]
    o=[order([M[i] for i in range(12) if c>>i&1]) for c in chain]
    print('full order',o[0], o[0]==100669616553523347122516032313645505168688116411019768627200000000000)
    for a,b,x,y in zip(chain,chain[1:],o,o[1:]): print('%03x -> %03x index %d'%(a,b,x//y),x%y==0)
    print('last group',o[-1])
