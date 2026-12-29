# Checks that every part of the four fifth-turn searches finished with nothing left, and that the parts are complete. It does not repeat the search.
import re
total=34  # two faces, published
for name,limit,parts in (('12_to_8_within_22',22,4),('8_to_6_within_27',27,4),('6_to_4_within_25',25,1),('4_to_2_within_34',34,8)):
    t=open('logs/%s.log'%name).read()
    # a part counts only if its own result line comes before the next part starts
    blocks=re.split(r'^part (?=\d+ of \d+: )',t,flags=re.M)[1:]
    done={int(b.split()[0]) for b in blocks if b.split()[2]=='%d:'%parts and re.search(r'^RESULT \S+ within %d: all, 0 left$'%limit,b,re.M)}
    assert done==set(range(parts)),(name,done)
    print(name,parts,'parts, 0 left'); total+=limit
print('total',total); assert total==142
# the second program
for name,limit,n in (('12to8_22',22,9595726),('8to6_27',27,90501),('6to4_25',25,55881),('4to2_34_d14',34,5817218),('4to2_34_d15',34,1146238),('4to2_34_d16',34,44378),('4to2_34_d17',34,112)):
    t=open('recheck/logs/%s.log'%name).read()
    a,b,c,d=map(int,re.search(r'^finished this time (\d+) \+ earlier (\d+) = (\d+) of (\d+)$',t,re.M).groups())
    assert a+b==c==d==n and re.search(r'^RESULT T=%d: states left 0 in 0 x,'%limit,t,re.M),name
print('second program: 7 logs, 0 left')
