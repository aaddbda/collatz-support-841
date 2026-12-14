from pathlib import Path
def merge(a):
    if len(a)==1:return a[0]
    i=len(a)//2
    return f'(join {merge(a[:i])} {merge(a[i:])})'
names=[]
for i,s in enumerate(range(0,531441,9600)):
    n=min(9600,531441-s)
    name=f'Rows{i:02}'
    names.append(name)
    lines=['import Range','namespace Support113','set_option maxHeartbeats 0','set_option maxRecDepth 8192']
    refs=[]
    for t in range(s,s+n,192):
        k=min(s+n-t,192)
        lines.append(f'theorem row{t} : Holds {t} {k} := build (s:={t}) (n:={k}) (by decide +kernel)')
        refs.append(f'row{t}')
    lines.append(f'theorem {name} : Holds {s} {n} := '+merge(refs))
    lines.append('end Support113')
    Path(name+'.lean').write_text('\n'.join(lines)+'\n')
Path('Verified.lean').write_text(''.join('import '+x+'\n' for x in names)+'namespace Support113\ntheorem checked : Holds 0 531441 := '+merge(names)+'\n#print axioms checked\nend Support113\n')
