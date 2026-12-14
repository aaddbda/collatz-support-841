import hashlib,json,subprocess as sp,os,time,shutil
from pathlib import Path
axioms=['propext','Classical.choice','Quot.sound']
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
base=Path(__file__).resolve().parent
export=base/'proof.ndjson'
config=base/'nanoda.json'
names=['Support113.'+n for n in 'checked support841 project841 launch841'.split()]
import sys
os.environ['LEAN_NUM_THREADS']='2'
fingerprint=sha(export)
print('Bytes',export.stat().st_size,'SHA256',fingerprint)
def available():
    return int(next(s.split()[1] for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')))//1024
config.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(export),
    permitted_axioms=axioms,unpermitted_axiom_hard_error=True,num_threads=14,
    nat_extension=True,string_extension=True)))
jobs={}
try:
    if available()<16384: raise SystemExit('Need 16 GiB available for paired replay')
    for label,args in [('Lean',['leanchecker','--silent','--from-export',export]),('Nanoda',['nanoda_bin',config])]:
        print(label, 'binary SHA256',sha(Path(shutil.which(args[0]))),*args)
        with (base/(label+'.log')).open('wb') as log:
            jobs[label]=sp.Popen(['/usr/bin/time','-f','wall=%e RSS_KiB=%M exit=%x','prlimit','--as=8589934592:8589934592','--',*args],stdout=log,stderr=sp.STDOUT,start_new_session=True)
    failed=[]
    low=available()
    start=last=time.monotonic()
    while jobs:
        if time.monotonic()-last>=60:
            last=time.monotonic()
            print(int(last-start),"s, available MiB",available(),"running",list(jobs),flush=True)
            for label,p in jobs.items():
                for pid in Path(f"/proc/{p.pid}/task/{p.pid}/children").read_text().split() if Path(f"/proc/{p.pid}/task/{p.pid}/children").exists() else []:
                    try:
                        info=Path(f"/proc/{pid}/stat").read_text().split()
                        print(label,"cpu s",int(info[13])//os.sysconf("SC_CLK_TCK"),"rss MiB",int(info[23])*os.sysconf("SC_PAGE_SIZE")//1048576)
                    except (FileNotFoundError,IndexError,ProcessLookupError): pass
        low=min(low,available())
        if low<6144: raise SystemExit('Low available memory. Stopping.')
        for label,p in list(jobs.items()):
            if p.poll() is None: continue
            print(label,'exit',p.returncode,'min available MiB',low)
            del jobs[label]
            if p.returncode: failed.append(label)
        time.sleep(1)
finally:
    for p in jobs.values():
        if p.poll() is None: os.killpg(p.pid,15)
        p.wait()
if failed or sha(export)!=fingerprint: raise SystemExit('Failed '+str(failed))
print('Both kernels accepted the same export',fingerprint)
