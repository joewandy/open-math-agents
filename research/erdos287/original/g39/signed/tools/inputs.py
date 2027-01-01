from collections import Counter
import pathlib,re,hashlib
from pathlib import Path
hashes, deps={},{}
for l in Path('/work/hash.out').read_text().splitlines():
 a,b,*c=l.split()
 assert re.fullmatch('[0-9a-f]{16}.ltar',a)
 hashes[b]=a
 deps[b]=c
ns,cache,todo,ignored=set(),set(),["Erdos287.ClassicalDI.CorrectedBound.ClassicalSource"],set()
while todo:
 k=todo.pop()
 if k in ns or k in cache or k in ignored: continue
 if k in hashes:
  cache.add(k)
  todo.extend(deps[k])
  continue
 rel=Path(k.replace('.','/')+'.lean')
 f=next((p/rel for p in [Path('.'),Path('vendor/grh-compact/src')] if (p/rel).is_file()),None)
 if f is None:
  ignored.add(k)
  continue
 ns.add(k)
 todo.extend(re.findall(r'^\s*(?:public\s+|meta\s+|private\s+)*(?:import)\s+(?:all\s+)?([a-zA-Z0-9_.]+)',f.read_text(),re.M))
print('target imports',len(ns),len(cache),'root',Counter(i.split('.')[0] for i in ns),'missing',len(ignored),sorted(ignored)[:6])
Path('/work/cache.lst').write_text(''.join(hashes[k]+' '+k+'\n' for k in sorted(cache)))
Path('/work/units.lst').write_text(''.join(k+'\n' for k in sorted(ns)))
print('lowest targets',sorted(ns)[:4],len([k for k in ns if k.startswith('Erdos287')]))
