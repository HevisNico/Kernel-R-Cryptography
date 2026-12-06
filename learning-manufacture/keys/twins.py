"""Twin cells vs replayer: is there a secrecy regime for the sub-dose remainder written at the edges of the present?
Abstraction (not CELL.md itself): input = N pulses, pulse i starts at i*T + j_i (j_i ~ U(0,J): the secret instants), width tau.
Cell, while coupled (outside its present): dV/dt = a*I(t) - lam*V ; dz/dt = (q/tau)*I(t) while silent (V < th).
Crossing V >= th: spike, enter the present for Delta (input not admitted, nothing written), then V = 0 and reopen.
Remainder rho = z mod q: whole admitted pulses add q; pulses cut by the cell's own boundaries add fractions.
Twins A, B: same instants, constants (a, lam, th, Delta, tau_eff) perturbed by fabrication mismatch eps (relative sd).
Eve: replays instants quantised to resolution delta on her own cell (also perturbed by eps; best case eps_E=0 tested too).
Readout noise sigma on rho. Secrecy lower bound: I(A;B) - I(A;E) in bits (binned circular estimate, bias-corrected
by subtracting the shuffled estimate)."""
import numpy as np, sys
rng = np.random.default_rng(1)
N, T, tau, J, q = 12, 1.0, 0.5, 0.5, 0.6
nom = dict(a=3.0, lam=0.3, th=1.0, Delta=0.7)
dt = 0.002
def simulate(starts, P):
    """starts: (M,N) pulse start times; P: dict of (M,) arrays of constants. Returns rho (M,)."""
    M = starts.shape[0]; tmax = N * T + 2
    V = np.zeros(M); z = np.zeros(M); Rend = np.full(M, -1.0)
    ts = np.arange(0, tmax, dt)
    for t in ts:
        I = ((t >= starts) & (t < starts + tau)).any(axis=1).astype(float)
        inR = t < Rend
        reopen = (~inR) & (Rend > 0) & (t - Rend < dt)
        V = np.where(reopen, 0.0, V)
        coupled = ~inR
        silent = V < P["th"]
        z += np.where(coupled & silent, (q / tau) * I * dt, 0.0)
        V = np.where(coupled, V + (P["a"] * I - P["lam"] * V) * dt, V)
        fire = coupled & (V >= P["th"])
        Rend = np.where(fire, t + P["Delta"], Rend)
    return np.mod(z, q)
def consts(M, eps):
    return {k: v * (1 + eps * rng.standard_normal(M)) for k, v in nom.items()}
def mi(x, y, bins=12):
    hx = np.floor(x / q * bins).astype(int) % bins; hy = np.floor(y / q * bins).astype(int) % bins
    joint = np.zeros((bins, bins)); np.add.at(joint, (hx, hy), 1); joint /= joint.sum()
    px = joint.sum(1, keepdims=True); py = joint.sum(0, keepdims=True)
    nz = joint > 0
    return float((joint[nz] * np.log2(joint[nz] / (px @ py)[nz])).sum())
def mi_c(x, y):
    return mi(x, y) - mi(x, rng.permutation(y))
M = 4000
print(f"N={N} pulses, jitter J={J}, tau={tau}, q={q}; trials={M}")
print("eps   delta   sigma | H(rho_A)  I(A;B)  I(A;E)  I(A;E0) | secrecy I(A;B)-I(A;E)")
for eps in [0.0, 0.001, 0.01, 0.03]:
    for delta in [0.0005, 0.005, 0.05]:
        for sigma in [0.001]:
            starts = np.arange(N)[None, :] * T + rng.uniform(0, J, (M, N))
            ra = simulate(starts, consts(M, eps)); rb = simulate(starts, consts(M, eps))
            se = np.round(starts / delta) * delta
            re = simulate(se, consts(M, eps)); re0 = simulate(se, consts(M, 0.0))
            ra, rb, re, re0 = [np.mod(r + sigma * rng.standard_normal(M), q) for r in (ra, rb, re, re0)]
            Iab, Iae, Iae0 = mi_c(ra, rb), mi_c(ra, re), mi_c(ra, re0)
            print(f"{eps:<5} {delta:<7} {sigma:<5} | {mi(ra,ra):7.2f}  {Iab:6.2f}  {Iae:6.2f}  {Iae0:6.2f}  | {Iab-max(Iae,Iae0):+.2f}", flush=True)
