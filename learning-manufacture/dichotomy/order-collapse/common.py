import random, subprocess, itertools
RULES = {  # name: (mode, t, C, size)
 'a_t2C2':   (0,2,2,3),
 'b1_t2C2_dose2iffzero': (3,2,2,3),
 'b2_t2C2_fixeddose12':  (1,2,2,3),
 'b3_t2C2_freedose12':   (2,2,2,3),
 'c_t3C3':   (0,3,3,3),
 'd_t3C2_sat': (0,3,2,3),
 'd_t4C2_sat': (0,4,2,3),
 'e_t1C1_s2':  (0,1,1,2),
 'e_t1C1_s4':  (0,1,1,4),
 'x_t2C3':   (0,2,3,3),
}
def curriculum(n,k,s,rng):
    L=set()
    while len(L)<k: L.add(tuple(sorted(rng.sample(range(n),s))))
    L=sorted(L); return L
def fmt(n,k,mode,t,C,iid,L,D):
    out=[f"{n} {k} {mode} {t} {C} {iid}"]
    for T,d in zip(L,D): out.append(f"{d} {len(T)} "+" ".join(map(str,T)))
    return "\n".join(out)+"\n"
def run_oc(text,dump=False):
    env={'DUMP':'1'} if dump else {}
    import os; e=dict(os.environ); e.update(env)
    if not dump: e.pop('DUMP',None)
    r=subprocess.run(['./oc'],input=text,capture_output=True,text=True,env=e,cwd=__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    return r.stdout
def sim(n,order,t,C,mode,D,choice=None):
    """order: list of lesson indices; returns assignment tuple and g. choice: dict idx->dose for mode 2."""
    g=[0]*n; a=[0]*len(D)
    for i,T in order:
        s=sum(g[p] for p in T)
        if s<t and any(g[p]<C for p in T):
            if mode==0: d=1
            elif mode==1: d=D[i]
            elif mode==2: d=choice[i]
            else: d=2 if s==0 else 1
            for p in T: g[p]=min(C,g[p]+d)
            a[i]=d if mode in (2,3) else 1
    return tuple(a),tuple(g)
