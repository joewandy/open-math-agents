import subprocess,pathlib,sys,re
src=pathlib.Path('build/cache.lst')
target=pathlib.Path('cache')
names=[l.split()[0] for l in src.read_text().splitlines()]
assert len(set(names))==len(names)==9031 and all(re.fullmatch('[a-f0-9]{16}[.]ltar',n) for n in names)
for i in range(0,len(names),600):
 p=[s for s in names[i:i+600] if not (target/s).exists()]
 if p:
  for origin in ['cache.mathlib.org','lakecache.blob.core.windows.net']:
   urls=''.join('url = "https://'+origin+'/mathlib4-master/f/'+s+'"\noutput = "cache/'+s+'.tmp"\n' for s in p)
   opts=['curl','--silent','--show-error','--fail','--proto','=https','--parallel','--parallel-max','8','--connect-timeout','15','--max-time','90','--retry','2','--remove-on-error','--config','-']
   proc=subprocess.run(opts,input=urls,text=True)
   for name in p:
    f=target/(name+'.tmp')
    if f.exists() and f.stat().st_size>8:
     with f.open('rb') as fd:
      h=fd.read(4)
     if h.startswith(b'LTR'): f.rename(target/name)
     else: raise SystemExit((name,h))
   p=[s for s in p if not (target/s).exists()]
   if not p: break
  if p:raise SystemExit((len(p),'missing',p[:3]))
 print('retrieved',min(len(names),i+600),len(names),flush=True)
print('cache bytes',sum((target/n).stat().st_size for n in names))
