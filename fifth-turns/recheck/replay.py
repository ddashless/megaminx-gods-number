# replays full-puzzle states and turn lists: python3 replay.py file last_faces flip? maxlen
import sys
g=[list(map(int,l.split())) for l in open('gens.txt')]
C=[int(c) for c in sys.argv[2].split(',')];flip=sys.argv[3]=='1';T=int(sys.argv[4])
faces=[[f for f in range(12) if g[f][i]!=i] for i in range(120)]  # faces touching each facelet
n=0;mx=0
for l in open(sys.argv[1]):
    a,b=l.split('|');s=list(map(int,a.split()));s=[v+(60 if i>=60 else 0) for i,v in enumerate(s)]
    assert sorted(s)==list(range(120));w=[tuple(map(int,t.split(':'))) for t in b.split()];c=sum(min(p,5-p) for f,p in w) if 'fifth' in sys.argv else len(w);assert c<=T;mx=max(mx,c)
    for f,p in w:
        for _ in range(p): s=[g[f][v] for v in s]
    for i in range(120):
        if not set(faces[i])&set(C): assert s[i]==i,"piece not solved"
    if flip: # all edge stickers must lie in the orbit of their own slot under the last faces
        orb=list(range(60))
        def find(x):
            while orb[x]!=x:x=orb[x]
            return x
        for f in C:
            for i in range(60): orb[find(i)]=find(g[f][i])
        for i in range(60): assert find(s[i])==find(i),"edge flipped"
    n+=1
print("replayed",n,"states, all end solved; longest",mx,"limit",T)
