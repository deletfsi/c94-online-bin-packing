from build import *
import time
root=HERE/'work'/'full'
src,out,logs=(root/d for d in ('source','out','log'))
for d in (src/'C94',out/'C94',logs):
 d.mkdir(parents=True,exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=str(out)+os.pathsep+env['LEAN_PATH']
env['LEAN_NUM_THREADS']='1'
jobs=int(os.getenv("JOBS","6"))
modules=sources()
deps=graph(modules)
pending=set(deps)
done=set()
failed=set()
running={}
def check(n):
 t=time.time()
 dest=out/relative(n).with_suffix('.olean')
 track=src/relative(n)
 original=modules[n]
 if (dest.exists() and track.is_file() and original.read_bytes()==track.read_bytes() and
     all((out/relative(m).with_suffix('.olean')).stat().st_mtime < dest.stat().st_mtime for m in deps[n])):
  return 'reused'
 dest.unlink(missing_ok=True)
 shutil.copyfile(original,track)
 build_one(n,src,out,logs,env)
 return round(time.time()-t,1)
with ThreadPoolExecutor(max_workers=jobs) as pool:
 while pending or running:
  ready=sorted((n for n in pending if deps[n]<=done),key=lambda n:(n not in ('C94.Part77','K99','Chart','C94.Branch','C94.EvalSound','Fast','C94.CertData','C94.Records'),n))
  for n in ready[:jobs-len(running)]:
   running[pool.submit(check,n)]=n
   pending.remove(n)
  if not running:break
  for f in wait(running,return_when=FIRST_COMPLETED).done:
   n=running.pop(f)
   try:
    duration=f.result()
    done.add(n)
    print(f'[{len(done)}/{len(modules)}] {n} {duration}',flush=True)
   except Exception as e:
    print('FAILED:',n,e,flush=True)
    failed.add(n)
if failed or pending:raise SystemExit(f'failed {failed}; still blocked: {len(pending)}')
audit(src,logs)
print('PASS',len(done))
