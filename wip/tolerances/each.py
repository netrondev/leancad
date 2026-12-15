# each.py BIN OUT [WORD…]: every case by a program, its messages kept beside its file (nothing is graded)
import sys,os,re,subprocess,time
from concurrent.futures import ThreadPoolExecutor
R=os.path.expanduser('~/.cache/leancad-tol/'); K=R+'bench/kernels/leancad/'
bin_,out=sys.argv[1:3]; words=sys.argv[3:]; os.makedirs(out,exist_ok=True)
ids=[i for i in re.findall(r'^  \("([^"]+)"',open(K+'registry.lean').read(),re.M) if i!='swept/tumbling-benchy' and (not words or any(w in i for w in words))]
def one(c):
    p=f"{out}/{c.replace('/','_')}"; t=time.time()
    with open(p+'.log','w') as e:
        try: r=subprocess.run([bin_,c,'/dev/null',p+'.step'],stdout=subprocess.PIPE,stderr=e,text=True,timeout=float(os.environ.get('TIMEOUT',100)))
        except subprocess.TimeoutExpired: return c,'timeout',time.time()-t
    open(p+'.out','w').write(r.stdout); return c,r.stdout[:120],time.time()-t
with ThreadPoolExecutor(int(os.environ.get('WORKERS',6))) as x: l=list(x.map(one,ids))
for c,s,t in l:
    if '"ok"' not in s: print(c,s,f'{t:.0f}s')
print(len(l),'cases,',sum(t for *_,t in l),'seconds in all')
