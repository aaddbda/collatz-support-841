"""Independent integer verifier; streaming batches, no generator imports."""
import sys, numpy as np
from math import gcd
if not __debug__: raise RuntimeError
file,k,c,s,p,r=sys.argv[1:]
k,c,s,p,r=map(int,(k,c,s,p,r))
assert 6<=k<=14 and 0<c<=100 and 800<=s<=900 and p>0 and r>0
m=3**k; B=10**8
v=np.fromfile(file,dtype='<i4').reshape(m,c+1)
assert np.all(v[::3]==0) and v.max()<=B
floor=min(int(v[t::3].min()) for t in [1,2])
init=min(int(v[t::3,0].min()) for t in [1,2])
assert floor>0
g=gcd(s,1000); a,b=s//g,1000//g
ws=[]
for e in range(1,25):
    w=int(B*(3/2**e)**(s/1000))
    assert 0<w<2*B and w**b*2**(a*e)<=B**b*3**a<(w+1)**b*2**(a*e)
    ws.append(w)
assert B*sum(ws)<2**63
minimum=2**63;count=0
for l in range(0,3*m,6144):
    x=np.arange(l,min(l+6144,3*m),dtype=np.int64)
    x=x[x%3!=0]
    res=-B*v[x%m].astype(np.int64)
    for e,w in enumerate(ws,1):
        y,rem=divmod(x*2**e-1,3)
        good=(rem==0)&(y%3!=0)
        d=np.maximum(0,np.arange(c+1)+p-r*e)
        res[good,:sum(d<=c)]+=w*v[(y[good]%m)[:,None],d[d<=c]].astype(np.int64)
    count+=res.size
    if res.min()<minimum:
        i,j=np.unravel_index(res.argmin(),res.shape)
        minimum=int(res[i,j]);arg=(int(x[i]),int(j))
    assert minimum>0,(minimum,arg)
assert count==2*m*(c+1)
print('config',k,c,s,p,r,'states',count//3,'lift rows',count,'min gap',minimum,'at',arg,'min V',floor,'initial',init,'max',v.max())
