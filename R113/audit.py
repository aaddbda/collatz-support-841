"""Independently check source ranges and completed compiler logs."""
from pathlib import Path
import re
if not __debug__:raise RuntimeError
end=0; clocks=[]; peaks=[]; steps=0
for j in range(56):
    name=f'Rows{j:02}'
    text=Path(name+'.lean').read_text()
    log=Path(name+'.log').read_text()
    assert Path(name+'.olean').stat().st_size>0
    m=re.fullmatch(r'peak_KiB=(\d+) seconds=([0-9.]+) exit=0\s*',log)
    assert m,name
    peaks.append(int(m[1]));clocks.append(float(m[2]))
    for i,n in re.findall(r': Holds (\d+) (\d+) := build',text):
        assert int(i)==end
        end+=int(n);steps+=1
assert end==3**12
print('chunks',len(peaks),'subranges',steps,'range',end,'eligible rows',end//3*2*7,'peak KiB per worker',max(peaks),'sum worker seconds',round(sum(clocks),2))
