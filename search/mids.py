import sys
exec(open('pred.py').read())
R0,R2=int(sys.argv[1],16),int(sys.argv[2],16)
o=[]
for m in range(4096):
    if m&R0==m and m&R2==R2 and m not in(R0,R2) and conn(m):
        a,b=lgG(R0)-lgG(m),lgG(m)-lgG(R2)
        if a>.01 and b>.01: o.append((max(a,b),a,b,'%x'%m))
for x in sorted(o): print('%s %.2f %.2f'%(x[3],x[1],x[2]))
