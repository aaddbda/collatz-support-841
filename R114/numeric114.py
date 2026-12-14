"""Direct independent integer checks, without Lean or the R112 search."""
import re,struct
from pathlib import Path
if not __debug__: raise RuntimeError('assertions required')
root=Path(__file__).resolve().parent.parent
q=3**11
data=struct.unpack('<%dI'%(7*q),(root/'R112/k11.bin').read_bytes())
w=int(re.search(r'def wt .*? := \((\d+) >>>',(root/'R113/Table.lean').read_text())[1])
scale=10**8
weights=[(w>>(28*i))%(2**28) for i in range(24)]
for a,c in enumerate(weights,1):
    assert (c**1000 << (841*a)) <= 3**841 * scale**1000
print('24 exact weight inequalities passed')
low=scale
high=tests=tight=0
minimum=None
for x in range(1,3*q):
    if not x%3: continue
    children=[]
    for a,c in enumerate(weights,1):
        y,r=divmod((x<<a)-1,3)
        if not r and y%3: children.append((a,c,7*(y%q)))
    for d in range(7):
        parent=data[7*(x%q)+d]
        assert scale<=300*parent and parent<=scale
        low=min(low,parent)
        high=max(high,parent)
        delta=-scale*parent
        for a,c,start in children:
            j=max(0,d+2-a)
            if j<=6: delta+=c*data[start+j]
        assert delta>=0,(x,d,delta)
        if minimum is None or delta<minimum[0]: minimum=(delta,x,d)
        tight+=delta==0
        tests+=1
assert tests==2480058
print('tests',tests,'label numerators',low,high,'denominator',scale)
print('minimum (integer slack,x,d)',minimum,'equality count',tight)
