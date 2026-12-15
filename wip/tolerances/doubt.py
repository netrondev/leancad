import glob,re,collections,math,sys
num=r'(-inf|inf|nan|-?[\d.]+)'
on=[];off=[];rough=[];alone=collections.Counter()
for f in glob.glob(sys.argv[1]+'/*.log'):
    c=f.split('/')[-1][:-4]
    for l in open(f):
        if m:=re.match(rf'EXACT (true|false) {num} within {num} signs (\S+) (\S+) of (.*)',l):
            (on if m[1]=='true' else off).append((float(m[2])-float(m[3]),float(m[2]),float(m[3]),m[4],m[5],m[6],c))
        elif m:=re.match(rf'ROUGH {num} within {num} signs (\S+) (\S+) (\S+) (\S+) of (.*)',l): rough.append((float(m[1])-float(m[2]),float(m[1]),float(m[2]),*m.groups()[2:],c))
        elif m:=re.match(rf'DOUBT {num} signs (\S+) (\S+) of (.*)',l): alone[(math.floor(float(m[1])),'told' if '0' not in (m[2],m[3]) else 'not told','cross' if m[2]!=m[3] else 'touch')]+=1
for n,l in (('exact corner on the surface: 10^(distance/doubt)',on),('exact corner off it',off),('both near',rough)):
    l.sort(); print(n,len(l)); h=collections.Counter(math.floor(x[0]) if x[0]>-99 else -99 for x in l); print('   ',' '.join(f'{a}:{k}' for a,k in sorted(h.items())))
    for x in l[-4:] if l is on else l[:4]: print('     ',*x)
    if l is rough:
        for x in [x for x in l if x[0]<=0][-3:]+[x for x in l if x[0]>0][:5]: print('      ..',*x)
for k,v in sorted(alone.items()): print(*k,v)
