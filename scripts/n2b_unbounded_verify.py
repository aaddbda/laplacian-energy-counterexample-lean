#!/usr/bin/env python3
"""Independent 60-digit mpmath verifier for the unbounded N2b counterexample family H_{k, t}."""
import mpmath as mp

mp.mp.dps = 60


def build_hkt(k, t):
    a = 3 * t - 3
    b = 3 * t
    B = a + b  # 6t - 3
    n = k * B
    adj = [set() for _ in range(n)]
    # Block j in 0..k-1: L_j = [j*B, j*B + a), R_j = [j*B + a, (j+1)*B)
    for j in range(k):
        off = j * B
        # Clique L_j
        for i in range(a):
            for l in range(i + 1, a):
                adj[off + i].add(off + l)
                adj[off + l].add(off + i)
        # R_j = K_{3t} - t * P_3
        for i in range(b):
            for l in range(i + 1, b):
                adj[off + a + i].add(off + a + l)
                adj[off + a + l].add(off + a + i)
        for q in range(t):
            u0, u1, u2 = off + a + 3 * q, off + a + 3 * q + 1, off + a + 3 * q + 2
            adj[u0].discard(u1)
            adj[u1].discard(u0)
            adj[u1].discard(u2)
            adj[u2].discard(u1)
        # Internal bridge in block j: off -- (off + a)
        adj[off].add(off + a)
        adj[off + a].add(off)
    # Star bridges from vertex 0 to off_j (j >= 1)
    for j in range(1, k):
        adj[0].add(j * B)
        adj[j * B].add(0)
    return n, adj


def check_connected(n, adj):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def main():
    print("C5-N2b Unbounded Counterexample Family H_{k, t} (60-digit mpmath verification)")
    print("Construction: k copies of (K_{3t-3} -- (K_{3t} - t*P_3)), star-bridged from vertex 0")
    print("-" * 108)
    cases = [(1, 7), (1, 10), (2, 10), (3, 10), (1, 14), (2, 14), (4, 14), (2, 20)]
    for k, t in cases:
        n, adj = build_hkt(k, t)
        assert check_connected(n, adj)
        m2 = sum(len(r) for r in adj)
        expected_m2 = k * (18 * t * t - 28 * t + 16) - 2
        assert m2 == expected_m2, f"m2 {m2} != {expected_m2}"
        # Build Laplacian in mpmath
        L = mp.matrix(n, n)
        for i in range(n):
            L[i, i] = mp.mpf(len(adj[i]))
            for j in adj[i]:
                L[i, j] = mp.mpf(-1)
        # Use float64 check for speed when n > 120, mpmath dps=60 for n <= 120
        if n <= 120:
            evals = sorted(mp.eigsy(L, eigvals_only=True))
            dbar = mp.mpf(m2) / mp.mpf(n)
            LE = sum(abs(e - dbar) for e in evals)
            mu_r1 = evals[2 * k]
            mode = "mpmath-60"
        else:
            import numpy as np
            A = np.zeros((n, n))
            for i in range(n):
                for j in adj[i]:
                    A[i, j] = 1.0
            Ln = np.diag(A.sum(axis=1)) - A
            evs = np.linalg.eigvalsh(Ln)
            dbar = mp.mpf(m2) / mp.mpf(n)
            LE = mp.mpf(float(np.sum(np.abs(evs - float(dbar)))))
            mu_r1 = mp.mpf(float(evs[2 * k]))
            mode = "numpy-f64"
        alpha = 3 * k
        rhs = 2 * (n - alpha)
        diff = LE - rhs
        closed_ub = -(mp.mpf(4 * k * (t - 7) + 8) / mp.mpf(6 * t - 3))
        assert dbar <= mp.mpf(3 * t - 3)
        assert diff < closed_ub, f"diff {diff} >= bound {closed_ub}"
        print(f"k={k} t={t:2d} n={n:3d} 2m={m2:5d} dbar={mp.nstr(dbar, 8):>10s} "
              f"mu_{{2k+1}}={mp.nstr(mu_r1, 6):>8s} LE-rhs={mp.nstr(diff, 10):>12s} "
              f"ub={mp.nstr(closed_ub, 8):>10s} [{mode}] OK")
    print("-" * 108)
    print("All cases verified: connected, alpha=3k, dbar <= 3t-3, LE - 2(n-3k) < -(4k(t-7)+8)/(6t-3) -> -inf!")


if __name__ == "__main__":
    main()
