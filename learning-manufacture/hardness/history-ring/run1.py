"""Run one instance file through srpc3 (F2, F3), and indpoly (exact face profile) or prefmc (MCMC mean + exact
prefix); print one JSON line. usage: run1.py file Dmax maxsec [polysec]"""
import sys, subprocess, json, re, os
HERE = os.path.dirname(os.path.abspath(__file__)); B = lambda name: os.path.join(HERE, name)
f, Dmax, maxsec = sys.argv[1], sys.argv[2], sys.argv[3]; polysec = float(sys.argv[4]) if len(sys.argv) > 4 else 600
out = {'file': f, 'info': open(f + '.info').read().strip()}
try:
    r = subprocess.run([B('indpoly')], stdin=open(f), capture_output=True, text=True, timeout=polysec).stdout.split('\n')
    h = r[0].split(); out['nu'] = int(h[1]); out['Kstar'] = int(h[3]); out['mean'] = float(h[5])
    out['profile'] = [float(x) for x in r[1].split()[1:]]
except subprocess.TimeoutExpired:
    r = subprocess.run([B('prefmc'), '5', '40000', '8'], stdin=open(f), capture_output=True, text=True).stdout
    out['mcmc_mean'] = float(re.search(r'MCMC_MEAN (\S+)', r).group(1)); out['mcmc_se'] = float(re.search(r'SE (\S+)', r).group(1))
    out['Kstar_lower'] = re.search(r'KSTAR_LOWER (\S+)', r).group(1)
import time
for p in (2, 3):
    T0 = time.time()
    for d in range(2, int(Dmax) + 1):   # dense quotient mode is only used at the last level, so climb one level per run
        left = float(maxsec) - (time.time() - T0)
        if left < 5: break
        r = subprocess.run([B('srpc3'), str(p), str(d), '80000000', str(int(left))], stdin=open(f), capture_output=True, text=True).stdout
        mm = re.search(r'RESULT p=\d+ D=(\S+)', r).group(1)
        if mm.isdigit() or mm == 'abort': break
    m = re.search(r'RESULT p=\d+ D=(\S+) lastD=(\d+) time=(\S+) cols=(\d+)', r)
    D = m.group(1); out['D%d' % p] = int(D) if D.isdigit() else D; out['lastD%d' % p] = int(m.group(2)); out['t%d' % p] = float(m.group(3))
    pv = re.search(r'PIVOTS_BY_SIZE (.*)', r)
    if pv: out['piv%d' % p] = [int(x) for x in pv.group(1).split()]
    fc = re.search(r'FACES_BY_SIZE (.*)', r)
    if fc and len(fc.group(1).split()) > len(out.get('faces', [])): out['faces'] = [int(x) for x in fc.group(1).split()]
print(json.dumps(out), flush=True)
