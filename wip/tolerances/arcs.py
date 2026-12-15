import glob,re,collections,math,sys
N=r'(-inf|inf|nan|-?[\d.]+)'
two=[];arc=collections.Counter();sins=collections.Counter()
for f in glob.glob(sys.argv[1]+'/*.log'):
    c=f.split('/')[-1][:-4]
    for l in open(f):
        if m:=re.match(rf'TWO {N} gap {N} raw {N} doubts {N} {N} signs (\S+) (\S+) (\S+) (\S+) of (.*)',l): two.append((float(m[2]),float(m[1]),float(m[3]),float(m[4]),float(m[5]),*map(int,m.groups()[5:9]),m[10],c))
        elif m:=re.match(rf'ARC at {N} of {N} r {N} sin {N} param {N} space {N} signs (\S+) (\S+) of (.*)',l):
            arc[(math.floor(float(m[3])) if m[3] not in('inf','nan','-inf') else m[3],math.floor(float(m[6])) if m[6] not in('inf','nan','-inf') else m[6],'cross' if m[7]!=m[8] else 'touch')]+=1; sins[math.floor(math.log10(float(m[4]) or 1e-99)) if m[4]!='nan' else 'nan']+=1
print('sine between the two surfaces at a cut',sorted(sins.items(),key=str))
for k,v in sorted(arc.items(),key=str): print('r 10^%s doubt 10^%s %s: %d'%(*k,v))
def root(x): return x[5]!=x[6] and x[7]!=x[8]
for name,l in (('both cross',[x for x in two if x[5]!=x[6] and x[7]!=x[8]]),('one touches',[x for x in two if (x[5]!=x[6])!=(x[7]!=x[8])]),('both touch',[x for x in two if x[5]==x[6] and x[7]==x[8]])):
    h=collections.Counter(math.floor(x[0]) if abs(x[0])<99 else x[0] for x in l); print(name,len(l),' '.join(f'{a}:{k}' for a,k in sorted(h.items())))
