import hashlib,json,subprocess as sp,os,time,shutil
from pathlib import Path
axioms=['propext','Classical.choice','Quot.sound']
prims='Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split()
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
base=Path(__file__).resolve().parent
export=base/'proof.ndjson'
config=base/'nanoda.json'
names=['Support113.'+n for n in 'checked support841 project841 launch841'.split()]
def run(args,stdout=None):
    print(*args)
    tool=Path(shutil.which(args[0]))
    print('binary SHA256',sha(tool))
    sp.run(['/usr/bin/time','-f','wall=%e RSS_KiB=%M exit=%x','prlimit','--as=8589934592:8589934592','--',*args],stdout=stdout,check=True)
print(names)
with export.open('xb') as dst:
    run(['leanexport','Final113','--',*names,*axioms,*prims],dst)
export.chmod(0o400)
fingerprint=sha(export)
print('Bytes',export.stat().st_size,'SHA256',fingerprint)
