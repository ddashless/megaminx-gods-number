# Replays the solutions in cert_*.txt on a separate Megaminx model (face geometry from an icosahedron, vectors only, no shared code).
# Checks: legal turns (only allowed faces), length limit, and that every listed piece ends at home. Also checks every listed state is a legal placement.
import sys, math
from itertools import combinations
P=(1+5**.5)/2
# faces as unit vectors: 0 top, 1-5 upper ring, 6-10 lower ring, 11 bottom, matching the numbering text in stage.h
z=1/5**.5; r=2/5**.5
def ring(a,h): return (r*math.cos(a),r*math.sin(a),h)
F=[(0,0,1)]+[ring(2*math.pi*i/5,z) for i in range(5)]+[ring(2*math.pi*(i-.5)/5,-z) for i in range(5)]+[(0,0,-1)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
adj=[[abs(dot(a,b)-z)<1e-9 for b in F] for a in F]
assert all(sum(x)==5 for x in adj)
def rot(v,k,t): # rotate v about unit k by t
    c,s=math.cos(t),math.sin(t); cr=(k[1]*v[2]-k[2]*v[1],k[2]*v[0]-k[0]*v[2],k[0]*v[1]-k[1]*v[0]); d=dot(k,v)
    return tuple(v[i]*c+cr[i]*s+k[i]*d*(1-c) for i in range(3))
def near(v): return next(i for i,f in enumerate(F) if dot(f,v)>.999)
ROT=[[[near(rot(f,F[a],sg*2*math.pi/5*p)) for f in F] for p in range(5)] for a in range(12) for sg in (1,)]
E=[(a,b) for a in range(12) for b in range(a+1,12) if adj[a][b]]  # same order as stage.h: a<b, lexicographic
assert len(E)==30
def corners_order(sign):
    C=[]
    for a in range(12):
        nb=[b for b in range(12) if adj[a][b]]
        # cyclic order around a; start as in stage.h
        if a==0: st=1
        elif a==11: st=None
        C.append(nb)
    return C
def run(path,nb,sign):
    # nb: cyclic neighbour lists as written in stage.h; only used to name corner places
    C=[]
    for a in range(12):
        for k in range(5):
            b,c=nb[a][k],nb[a][(k+1)%5]; assert adj[a][b] and adj[a][c] and adj[b][c]
            if a<b and a<c: C.append((a,b,c))
    assert len(C)==20
    hdr=None;n=0;mx=0;op=0;seen=set()
    for l in open(path):
        if l[0]=='#':
            w=l.replace(',',' ').split(); R=int(w[w.index('faces')+1],16); i=w.index('end'); R2=int(w[i+2],16); lim=int(w[w.index('limit')+1].strip('.')); continue
        st,mv=l.split(':'); t=st.split(); e=list(map(int,t[1:31])); c=list(map(int,t[32:52]))
        if 'OPEN' in mv: op+=1; continue
        # each piece: tuple of faces its stickers lie on, in home order
        pe={i:(E[s//2][s%2],E[s//2][1-s%2]) for i,s in enumerate(e) if s!=255}
        pc={i:tuple(C[s//3][(s%3+j)%3] for j in range(3)) for i,s in enumerate(c) if s!=255}
        inR=lambda m,p:any(m>>f&1 for f in p)
        assert set(pe)>={i for i,p in enumerate(E) if inR(R,p) and not inR(R2,p)}, 'edge coverage'
        assert set(pc)>={i for i,p in enumerate(C) if inR(R,p) and not inR(R2,p)}, 'corner coverage'
        assert len({frozenset(v) for v in pe.values()})==len(pe) and len({frozenset(v) for v in pc.values()})==len(pc)
        ms=[tuple(map(int,x.split('.'))) for x in mv.split()]
        assert len(ms)<=lim and all(R>>f&1 and 1<=p<=4 for f,p in ms)
        for f,p in ms:
            q=ROT[f][p if sign>0 else 5-p]
            for d in (pe,pc):
                for i,v in d.items():
                    if f in v: d[i]=tuple(q[x] for x in v)
        assert all(v==E[i] for i,v in pe.items()) and all(v==C[i] for i,v in pc.items()), 'not solved'
        n+=1; mx=max(mx,len(ms)); seen.add(st)
    print(path,'replayed',n,'different states',len(seen),'longest',mx,'limit',lim,'still open',op)
U=lambda i:1+i%5
L=lambda i:6+i%5
nb=[None]*12; nb[0]=[U(i) for i in range(5)]; b=[0]*5
for i in range(5): b[4-i]=L(i)
nb[11]=b
for i in range(5): nb[U(i)]=[0,U(i-1),L(i),L(i+1),U(i+1)]; nb[L(i)]=[11,L(i+1),U(i),U(i-1),L(i-1)]
# turning direction of power 1: face k goes to the next one in the cyclic list
sign=1 if ROT[0][1][nb[0][0]]==nb[0][1] else -1
for a in range(12): assert all(ROT[a][1 if sign>0 else 4][nb[a][k]]==nb[a][(k+1)%5] for k in range(5)), a
for p in sys.argv[1:]: run(p,nb,sign)
