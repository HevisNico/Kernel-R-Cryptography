# Check: in the RAW Goldreich gadget (OrderGoldreich.net, cap 1), non-curriculum single-line
# lessons reach post(y) for an arbitrary target y, without any preimage.
import itertools, random
def build(n,m,S,P):
    cells=[]  # topological: race, minterm, merge, readout
    ports=[]  # (owner, src)  src=('line',l) or ('cell',c)
    idx={}
    for i in range(n):
        for v in (1,0): idx[('r',i,v)]=len(cells); cells.append(('r',i,v,1))
    Y=list(itertools.product((0,1),repeat=5))
    for j in range(m):
        for y in Y: idx[('mt',j,y)]=len(cells); cells.append(('mt',j,y,5))
    for j in range(m):
        for v in (1,0): idx[('z',j,v)]=len(cells); cells.append(('z',j,v,0))
    for j in range(m): idx[('o',j)]=len(cells); cells.append(('o',j,None,1))
    pid={}
    def addp(name,owner,src): pid[name]=len(ports); ports.append((owner,src))
    for i in range(n):
        for v in (1,0):
            addp(('rL',i,v),idx[('r',i,v)],('line',('a' if v else 'b',i)))
            addp(('rC',i,v),idx[('r',i,v)],('line',('c',i)))
    for j in range(m):
        for y in Y:
            for k in range(5): addp(('mP',j,y,k),idx[('mt',j,y)],('cell',idx[('r',S[j][k],y[k])]))
    for j in range(m):
        for y in Y: addp(('zM',j,y),idx[('z',j,P(y))],('cell',idx[('mt',j,y)]))
    for j in range(m):
        for v in (1,0): addp(('oZ',j,v),idx[('o',j)],('cell',idx[('z',j,v)]))
    byowner=[[] for _ in cells]
    for p,(o,s) in enumerate(ports): byowner[o].append(p)
    return cells,ports,byowner,pid
def step(net,g,L):
    cells,ports,byowner,pid=net
    fire=[False]*len(cells); new=list(g)
    for c,cell in enumerate(cells):
        pul=[p for p in byowner[c] if (ports[p][1][0]=='line' and ports[p][1][1] in L) or (ports[p][1][0]=='cell' and fire[ports[p][1][1]])]
        if pul and sum(g[p] for p in pul)>=cell[3]: fire[c]=True
        elif pul:
            for p in pul:
                if g[p]<1: new[p]=g[p]+1
    return new
def post(net,y):
    cells,ports,byowner,pid=net; g=[0]*len(ports)
    for name,p in pid.items():
        if name[0] in ('rL','rC','mP'): g[p]=1
        elif name[0]=='oZ': g[p]=1 if y[name[1]]==name[2] else 0
    return g
rng=random.Random(5)
P=lambda u: u[0]^u[1]^u[2]^(u[3]&u[4])
ok=0; tot=0
for trial in range(30):
    n=rng.randint(6,9); m=rng.randint(2,4)
    S=[tuple(rng.sample(range(n),5)) for _ in range(m)]
    net=build(n,m,S,P)
    # honest-image check: which y are in the image
    img=set(tuple(P(tuple(x[S[j][k]] for k in range(5))) for j in range(m)) for x in itertools.product((0,1),repeat=n))
    for y in itertools.product((0,1),repeat=m):
        g=[0]*len(net[1])
        for i in range(n): g=step(net,g,{('c',i)})             # rC both rails
        for i in range(n): g=step(net,g,{('a',i)}); g=step(net,g,{('b',i)})   # rL both rails
        for i in range(n): g=step(net,g,{('c',i)})             # train minterm ports (no minterm fires)
        for j in range(m):
            u=next(u for u in itertools.product((0,1),repeat=5) if P(u)==y[j])
            g=step(net,g,{(('a' if u[k] else 'b'),S[j][k]) for k in range(5)})
        tot+=1; ok+= (g==post(net,y))
        if tot<=3 or (y not in img and trial<3): print("n",n,"m",m,"y",y,"in image:",y in img,"forged post(y):",g==post(net,y))
print("forged exactly post(y):",ok,"/",tot)
# failure attribution
bad_sub=0; bad_other=0
rng=random.Random(5)
for trial in range(30):
    n=rng.randint(6,9); m=rng.randint(2,4)
    S=[tuple(rng.sample(range(n),5)) for _ in range(m)]
    net=build(n,m,S,P)
    sub=any(set(S[a])<=set(S[b]) for a in range(m) for b in range(m) if a!=b)
    img=set(tuple(P(tuple(x[S[j][k]] for k in range(5))) for j in range(m)) for x in itertools.product((0,1),repeat=n))
    for y in itertools.product((0,1),repeat=m):
        g=[0]*len(net[1])
        for i in range(n): g=step(net,g,{('c',i)})
        for i in range(n): g=step(net,g,{('a',i)}); g=step(net,g,{('b',i)})
        for i in range(n): g=step(net,g,{('c',i)})
        for j in range(m):
            u=next(u for u in itertools.product((0,1),repeat=5) if P(u)==y[j])
            g=step(net,g,{(('a' if u[k] else 'b'),S[j][k]) for k in range(5)})
        if g!=post(net,y):
            if sub: bad_sub+=1
            else: bad_other+=1
print("failures with a contained index set:",bad_sub," other failures:",bad_other)
