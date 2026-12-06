"""Discretised Brader-Senn-Fusi stop-learning perceptron with binary synapses.

Rule (abstract/discretised form, Senn & Fusi 2005; BSF 2007 stop-learning):
  h = sum_i J_i xi_i            (total synaptic input; inhibition is constant for
                                 fixed-size patterns and is absorbed into theta)
  target sigma=1 and h <  theta+delta : for each active i (xi_i=1): J_i 0->1 w.p. q+
  target sigma=0 and h >  theta-delta : for each active i:          J_i 1->0 w.p. q-
  otherwise (output correct with margin delta): no change  ("stop learning")
Stochasticity: a public seeded mask R[t,i] ~ Bernoulli(q) indexed by global step t
and synapse i (not by pattern), so the dynamics is a deterministic function of order.
"""
import numpy as np


class Instance:
    def __init__(self, N, P, m, theta, delta, q=1.0, epochs=1, seed=0, J0_density=0.5):
        rng = np.random.default_rng(seed)
        self.N, self.P, self.m = N, P, m
        self.theta, self.delta, self.q, self.epochs = theta, delta, q, epochs
        X = np.zeros((P, N), dtype=np.int8)
        for mu in range(P):
            X[mu, rng.choice(N, m, replace=False)] = 1
        self.X = X
        self.S = [np.flatnonzero(X[mu]) for mu in range(P)]
        self.sigma = rng.integers(0, 2, P).astype(np.int8)
        self.J0 = (rng.random(N) < J0_density).astype(np.int8)
        T = P * epochs
        self.R = (rng.random((T, N)) < q).astype(np.int8) if q < 1 else np.ones((T, N), np.int8)
        # integer guards: potentiate iff h <= K1 ; depress iff h >= K0
        self.K1 = int(np.ceil(theta + delta) - 1)   # h < theta+delta
        self.K0 = int(np.floor(theta - delta) + 1)  # h > theta-delta
        self.true_order = None
        self.Jf = None

    def step(self, J, mu, t):
        S = self.S[mu]
        h = int(J[S].sum())
        if self.sigma[mu] == 1:
            if h <= self.K1:
                r = self.R[t, S]
                J[S] = np.maximum(J[S], r)
                return True
        else:
            if h >= self.K0:
                r = self.R[t, S]
                J[S] = J[S] * (1 - r)
                return True
        return False

    def run(self, seq):
        J = self.J0.copy()
        for t, mu in enumerate(seq):
            self.step(J, mu, t)
        return J

    def random_seq(self, rng):
        return np.concatenate([rng.permutation(self.P) for _ in range(self.epochs)])

    def plant(self, rng):
        self.true_order = self.random_seq(rng)
        self.Jf = self.run(self.true_order)
        return self.Jf
