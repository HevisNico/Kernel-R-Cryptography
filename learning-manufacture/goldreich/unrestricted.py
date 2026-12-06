from gadget import *
for zt in (0,1):
    net = build(5, [(0,1,2,3,4)], ztheta=zt)
    res, finals = check(net, restricted=False, verbose=False)
    # classify spurious
    from collections import Counter
    kinds = Counter()
    for g, xs in finals.items():
        ro = readout(net, g)[0]
        kinds[ro] += 1
    print("ztheta", zt, res)
    print("  O readouts (z0,z1) over finals:", dict(kinds))
