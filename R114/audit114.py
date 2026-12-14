"""Read the actual export. Reconstruct interval types and each table lookup."""
import json, hashlib, re, sys, struct
from pathlib import Path
if not __debug__: raise RuntimeError('assertions required')
base=Path(__file__).resolve().parent
src=base.parent/'R112'/'k11.bin'
blob=src.read_bytes()
assert len(blob)==177147*7*4
print('k11.bin SHA256',hashlib.sha256(blob).hexdigest())
sys.set_int_max_str_digits(20000)
names={0:''}
apps={}
nums={}
const={}
lam={}
var={}
rows={}
ax=set()
thms=set()
chunk=None
def unpack(i):
    args=[]
    while i in apps:
        i,a=apps[i]
        args.append(a)
    return const[i],args[::-1]
def number(i):
    if i in nums: return nums[i]
    fn,args=unpack(i)
    assert fn=='OfNat.ofNat' and len(args)==3 and const[args[0]]=='Nat'
    return nums[args[1]]
sha=hashlib.sha256()
with (base/'proof.ndjson').open('rb') as f:
    for line in f:
        sha.update(line)
        if not line.startswith((b'{"in":',b'{"thm":',b'{"def":',b'{"axiom":',b'{"meta":',b'{"app":',b'{"const":',b'{"ie":',b'{"bvar":')): continue
        obj=json.loads(line)
        if 'meta' in obj: print(obj['meta'])
        if 'in' in obj:
            a=obj.get('str') or obj['num']
            p=names[a['pre']]
            names[obj['in']]=(p+'.' if p else '')+str(a.get('str',a.get('i')))
        if 'ie' in obj:
            i=obj['ie']
            if 'app' in obj: apps[i]=(obj['app']['fn'],obj['app']['arg'])
            if 'const' in obj: const[i]=names[obj['const']['name']]
            if 'natVal' in obj: nums[i]=int(obj['natVal'])
            if 'lam' in obj: lam[i]=obj['lam']['body']
            if 'bvar' in obj: var[i]=obj['bvar']
        if 'axiom' in obj: ax.add(names[obj['axiom']['name']])
        if 'def' in obj and names[obj['def']['name']]=='Support113.chunk':
            assert obj['def']['safety']=='safe'
            chunk=lam[obj['def']['value']]
        if 'thm' in obj:
            t=obj['thm']
            name=names[t['name']]
            thms.add(name)
            m=re.fullmatch(r'Support113\.row(\d+)',name)
            if m:
                fn,args=unpack(t['type'])
                assert fn=='Support113.Holds' and len(args)==2
                s,n=map(number,args)
                assert s==int(m[1]) and s not in rows
                rows[s]=n
print('export SHA256',sha.hexdigest())
print('axioms',sorted(ax))
assert ax=={'propext','Classical.choice','Quot.sound'}
for n in ['checked','support841','project841','launch841']:
    assert 'Support113.'+n in thms
    print('found theorem Support113.'+n)
assert rows=={s:min(192,531441-s) for s in range(0,531441,192)}
print(len(rows),'Holds intervals covering [0,531441), 2480058 unit/depth tests')
for k in range((177147+255)//256):
    e=chunk
    while e not in nums:
        f,(_,left,right,test)=unpack(e)
        g,(bound,index)=unpack(test)
        assert f=='Bool.rec' and g=='Nat.ble' and var[index]==0
        e=right if nums[bound]<=k else left
    packed=nums[e]
    for v, in struct.iter_unpack('<I',blob[k*7168:(k+1)*7168]):
        assert packed%2**27==v
        packed>>=27
    assert packed==0
print(k+1,'branches decoded, all',len(blob)//4,'labels agree with k11.bin')
