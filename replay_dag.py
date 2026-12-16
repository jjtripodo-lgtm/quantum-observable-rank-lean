import pathlib, re, os, subprocess, concurrent.futures, collections
cwd=pathlib.Path.cwd(); out=cwd.parent/'dag'; out.mkdir(exist_ok=True)
sources={p.stem:p for p in cwd.glob('RankClosure*.lean')}
dep={m:set(re.findall(r'^import (RankClosure\w+)',sources[m].read_text(),re.M)) for m in sources}
def go(m):
 print('START',m,flush=True)
 p=subprocess.run(['lean','--trust=0','-DwarningAsError=true','--root='+str(cwd),'-o',str(out/(m+'.olean')),str(sources[m])],env={**os.environ,'LEAN_PATH':str(out)+':'+os.environ['LEAN_PATH']},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (out/(m+'.audit')).write_text(p.stdout)
 if p.returncode or 'sorryAx' in p.stdout or 'Lean.ofReduceBool' in p.stdout: raise RuntimeError(m+' '+p.stdout[-2000:])
 print('PASS', m,flush=True)
 return m
done=set(); active={}; pending=set(sources)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as e:
 while pending or active:
  for m in sorted(pending.copy()):
   if dep[m]<=done and len(active)<4:
    active[e.submit(go,m)]=m; pending.remove(m)
  if not active: raise RuntimeError(str(pending))
  for f in concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
   done.add(f.result());active.pop(f)
print('ALL PASS',len(done))
