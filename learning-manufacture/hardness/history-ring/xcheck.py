# cross-check srpc (C++) against the pure-Python reference ref_srpc.py on identical instances
import os, sys, random, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
from gen import forge, write_ec
from ref_srpc import sr_pc_degree
os.makedirs(os.path.join(HERE, 'inst'), exist_ok=True); x = os.path.join(HERE, 'inst', 'x.txt')
for n, t, seed in [(37,12,1),(37,12,2),(37,12,3),(37,12,4),(30,10,5),(30,10,6),(60,20,1)]:
    E, W = forge(n, 3, t, random.Random(seed)); write_ec(x, E, W)
    for p in (2, 3):
        py = sr_pc_degree(E, W, p, 4)
        c = subprocess.run([os.path.join(HERE, 'srpc'), str(p), '4'], stdin=open(x), capture_output=True, text=True).stdout.split('\n')[0]
        print(n, seed, 'm=%d E=%d p=%d python D=%s | C++ %s' % (len(W), len(E), p, py, c), flush=True)
