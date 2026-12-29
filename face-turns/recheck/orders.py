from math import factorial as F
from sympy.combinatorics import Permutation,PermutationGroup
g=[Permutation(list(map(int,l.split()))) for l in open('gens.txt')]
o={n:PermutationGroup(g[:n]).order() for n in (12,9,8,7,6,5,4,3,2)}
formula=F(20)//2*3**19*F(30)//2*2**29
print("whole puzzle",o[12],o[12]==formula)
N={(12,9):11692800,(9,8):160056,(8,7):129600,(7,6):208099584,(6,5):68400,(5,4):64157184,(4,3):25945920,(3,2):2189721600}
for (a,b),n in N.items(): print(a,b,"index",o[a]//o[b],"stage size",n,o[a]==n*o[b])
print("two faces",o[2])
