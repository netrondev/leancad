# kinds.py BASE OTHER [k]: are the files of two runs of one build up to the size 2^k? Entities by kind, then the vertices' places.
import sys,glob,os,re,collections
a,b=sys.argv[1:3]; k=2.0**int(sys.argv[3]) if len(sys.argv)>3 else 1.0
def read(p):
    t=open(p).read(); d=dict(re.findall(r'^#(\d+)=(.*);$',t,re.M)); c=collections.Counter(re.match(r'\(?\w*',v)[0] for v in d.values())
    pts=[tuple(map(float,re.findall(r'[-+.\dE]+',d[re.search(r'#(\d+)',v)[1]].split("''")[1]))) for v in d.values() if v.startswith('VERTEX_POINT')]
    return c,pts
TOPO=['ADVANCED_FACE','EDGE_CURVE','VERTEX_POINT','EDGE_LOOP','CLOSED_SHELL']
same=other=0; bad=[]; lost=[]; moved=[]
for p in sorted(glob.glob(a+'/*.step')):
    n=os.path.basename(p)[:-5]; q=f'{b}/{n}.step'
    if not os.path.exists(q): lost.append(n); continue
    (c,v),(d,w)=read(p),read(q)
    if [c[x] for x in TOPO]!=[d[x] for x in TOPO]: bad.append((n,[c[x] for x in TOPO],[d[x] for x in TOPO])); continue
    size=max((abs(x) for u in v for x in u),default=1) or 1
    off=0
    for u in v: off=max(off,min(max(abs(x*k-y)/k for x,y in zip(u,z)) for z in w)/size)
    if c==d: same+=1
    else: other+=1; moved.append((n,'splines',c['B_SPLINE_CURVE_WITH_KNOTS'],d['B_SPLINE_CURVE_WITH_KNOTS'],c['B_SPLINE_SURFACE_WITH_KNOTS'],d['B_SPLINE_SURFACE_WITH_KNOTS'],'points',c['CARTESIAN_POINT'],d['CARTESIAN_POINT']))
    if off>1e-7: moved.append((n,f'a vertex off by {off:.1e} of the size'))
print(f'{same} alike, {other} alike but in how they are written, {len(bad)} of other faces, edges or vertices, {len(lost)} with no file')
for x in lost: print('  no file:',x, (open(f'{b}/{x}.out').read()[:230] if os.path.exists(f'{b}/{x}.out') else 'out of time').strip())
for x in bad: print('  other:',*x)
if '-v' in sys.argv:
    for x in moved: print('  ',*x)
