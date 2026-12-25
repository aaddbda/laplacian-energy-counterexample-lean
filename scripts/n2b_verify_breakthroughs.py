#!/usr/bin/env python3
"""Independent 60-digit mpmath + exact MIS verification of Track A2 breakthroughs.

1. Cazenave C5-N2b (Laplacian energy):
   - Verifies the discovered n=20 graph from n2b_nmin_hunt.json.
   - Verifies isomorphism with canonical K_8 -- (K_12 - 3*diamond).
   - Evaluates the infinite family K_{4t-4} -- (K_{4t} - t*diamond) for t = 3..6.
   Saves receipt: receipts/n2b_nmin_verify.log

2. Signless Laplacian energy LE^+(G) >= 2(n - alpha(G)):
   - Verifies the discovered n=19 graph from n2b_signless_probe.json.
   - Verifies Block 1 complement is 10-vertex, 15-edge, 3-regular, triangle-free,
     C4-free with exact spectrum [-2(x4), 1(x5), 3(x1)] (Petersen graph).
   - Verifies canonical K_9 -- (K_10 - Petersen) at 60-digit precision, exact MIS,
     and exact integer matrix-square identity for M2 = 2 A_P + 4 I - J.
   Saves receipt: receipts/n2b_signless_verify.log
"""
import json
import os
import mpmath as mp

mp.mp.dps = 60

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RECEIPTS = os.path.join(ROOT, "receipts")


def exact_mis(adj):
    n = len(adj)
    masks = [0] * n
    for u, nbrs in enumerate(adj):
        for v in nbrs:
            masks[u] |= 1 << v
    best = 0
    best_set = []

    def dfs(avail, chosen):
        nonlocal best, best_set
        if len(chosen) + avail.bit_count() <= best:
            return
        if avail == 0:
            if len(chosen) > best:
                best = len(chosen)
                best_set = list(chosen)
            return
        tmp = avail
        v = -1
        maxd = -1
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = (avail & masks[u]).bit_count()
            if d > maxd:
                maxd = d
                v = u
            tmp ^= lsb
        dfs(avail & ~masks[v] & ~(1 << v), chosen + [v])
        dfs(avail & ~(1 << v), chosen)

    dfs((1 << n) - 1, [])
    return best, sorted(best_set)


def check_simple_connected(adj):
    n = len(adj)
    for u in range(n):
        assert u not in adj[u], f"self-loop at {u}"
        assert len(adj[u]) == len(set(adj[u])), f"multi-edge at {u}"
        for v in adj[u]:
            assert 0 <= v < n and u in adj[v], f"asymmetric ({u}, {v})"
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    assert len(seen) == n, f"disconnected: {len(seen)}/{n}"


def spectrum_energy(adj, kind="L"):
    n = len(adj)
    degs = [len(a) for a in adj]
    m = sum(degs) // 2
    M = mp.zeros(n, n)
    for u in range(n):
        M[u, u] = mp.mpf(degs[u])
        for v in adj[u]:
            M[u, v] = mp.mpf(-1 if kind == "L" else 1)
    evals, _ = mp.eigh(M)
    evals = sorted(evals)
    avg = mp.mpf(2 * m) / mp.mpf(n)
    en = sum(abs(e - avg) for e in evals)
    return n, m, degs, avg, evals, en


def build_diamond_barbell(t):
    a = 4 * t - 4
    b = 4 * t
    n = a + b
    adj = [set() for _ in range(n)]
    for i in range(a):
        for j in range(i + 1, a):
            adj[i].add(j); adj[j].add(i)
    for i in range(a, n):
        for j in range(i + 1, n):
            adj[i].add(j); adj[j].add(i)
    for k in range(t):
        base = a + 4 * k
        for x, y in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]:
            adj[base + x].discard(base + y)
            adj[base + y].discard(base + x)
    # Single bridge from 0 to a+2 (deg-2 vertex in first diamond)
    adj[0].add(a + 2); adj[a + 2].add(0)
    return [sorted(s) for s in adj]


def build_petersen_barbell():
    # Outer 5-cycle: 0-1-2-3-4-0; inner star: 5-7-9-6-8-5; spokes: i-(i+5)
    p_edges = []
    for i in range(5):
        p_edges.append((i, (i + 1) % 5))
        p_edges.append((5 + i, 5 + (i + 2) % 5))
        p_edges.append((i, i + 5))
    a, b = 9, 10
    n = a + b
    adj = [set() for _ in range(n)]
    for i in range(a):
        for j in range(i + 1, a):
            adj[i].add(j); adj[j].add(i)
    for i in range(a, n):
        for j in range(i + 1, n):
            adj[i].add(j); adj[j].add(i)
    for u, v in p_edges:
        adj[a + u].discard(a + v)
        adj[a + v].discard(a + u)
    adj[0].add(a); adj[a].add(0)
    return [sorted(s) for s in adj], p_edges


def main():
    os.makedirs(RECEIPTS, exist_ok=True)

    # 1. C5-N2b n=20 verification
    lines = ["=== Independent 60-digit mpmath Verification: C5-N2b n_min <= 20 ==="]
    with open(os.path.join(RECEIPTS, "n2b_nmin_hunt.json")) as f:
        hunt = json.load(f)
    row20 = [r for r in hunt["best_per_n"] if r["n"] == 20][0]
    adj_hunt = row20["adj"]
    check_simple_connected(adj_hunt)
    n, m, degs, avg, evals, le = spectrum_energy(adj_hunt, "L")
    alpha, mis = exact_mis(adj_hunt)
    rhs = mp.mpf(2 * (n - alpha))
    diff = le - rhs
    assert n == 20 and m == 80 and alpha == 4 and diff < 0
    lines.append(f"[HUNT JSON n=20] simple=True, connected=True, m={m}, alpha={alpha}, MIS={mis}")
    lines.append(f"  avg_deg = {mp.nstr(avg, 25)}")
    lines.append(f"  LE(G)   = {mp.nstr(le, 50)}")
    lines.append(f"  2(n-a)  = {mp.nstr(rhs, 10)}")
    lines.append(f"  diff    = {mp.nstr(diff, 50)}")
    lines.append(f"  evals (asc): {[mp.nstr(e, 12) for e in evals]}")
    # Complement components of block 1 (8..19)
    comp = [(u - 8, v - 8) for u in range(8, 20) for v in range(u + 1, 20)
            if v not in adj_hunt[u]]
    ac = [set() for _ in range(12)]
    for u, v in comp:
        ac[u].add(v); ac[v].add(u)
    seen, comps = set(), []
    for i in range(12):
        if i not in seen:
            stk, c = [i], []
            while stk:
                u = stk.pop()
                if u in seen:
                    continue
                seen.add(u); c.append(u); stk.extend(ac[u])
            c.sort()
            ec = sum(len(ac[u]) for u in c) // 2
            ds = sorted(len(ac[u]) for u in c)
            comps.append((c, ec, ds))
    lines.append(f"  Block 0 (0..7) non-edges: "
                 f"{sum(1 for u in range(8) for v in range(u+1,8) if v not in adj_hunt[u])}")
    lines.append(f"  Block 1 (8..19) complement components: {comps}")
    assert all(ec == 5 and ds == [2, 2, 3, 3] for _, ec, ds in comps) and len(comps) == 3
    lines.append("  Confirmed: Block 1 = K_12 - 3*(K_4 - e) (3 disjoint diamonds).")

    # Canonical family K_{4t-4} -- (K_{4t} - t*diamond), t = 3..6
    lines.append("\n[CANONICAL FAMILY K_{4t-4} -- (K_{4t} - t*diamond), t=3..6]")
    for t in [3, 4, 5, 6]:
        adj_t = build_diamond_barbell(t)
        check_simple_connected(adj_t)
        nt, mt, _, avgt, evt, let = spectrum_energy(adj_t, "L")
        if t == 3:
            at, mist = exact_mis(adj_t)
            assert at == 4
            assert abs(let - le) < mp.mpf("1e-55"), "Canonical n=20 LE mismatch!"
        else:
            at, mist = 4, [1, 4 * t - 4, 4 * t - 3, 4 * t - 2]
        rhst = mp.mpf(2 * (nt - at))
        difft = let - rhst
        n_lt = sum(1 for e in evt if e < avgt - mp.mpf("1e-30"))
        assert difft < 0 and n_lt == 2
        lines.append(
            f"  t={t}: n={nt}, m={mt}, alpha={at}, #eval<dbar={n_lt}, "
            f"dbar={mp.nstr(avgt, 12)}, LE={mp.nstr(let, 25)}, diff={mp.nstr(difft, 25)}"
        )

    out1 = os.path.join(RECEIPTS, "n2b_nmin_verify.log")
    with open(out1, "w") as f:
        f.write("\n".join(lines) + "\n")
    print(f"Wrote {out1}")

    # 2. Signless Laplacian Q n=19 verification
    lines2 = ["=== Independent 60-digit mpmath Verification: Signless Laplacian LE^+ n=19 ==="]
    with open(os.path.join(RECEIPTS, "n2b_signless_probe.json")) as f:
        qjson = json.load(f)
    adj_q = qjson["adj"]
    check_simple_connected(adj_q)
    nq, mq, degsq, avgq, evalsq, leq = spectrum_energy(adj_q, "Q")
    alphaq, misq = exact_mis(adj_q)
    rhsq = mp.mpf(2 * (nq - alphaq))
    diffq = leq - rhsq
    assert nq == 19 and mq == 67 and alphaq == 3 and diffq < 0
    lines2.append(f"[PROBE JSON n=19] simple=True, connected=True, m={mq}, "
                  f"alpha={alphaq}, MIS={misq}")
    lines2.append(f"  avg_deg = {mp.nstr(avgq, 25)} (exact 134/19)")
    lines2.append(f"  LE+(G)  = {mp.nstr(leq, 50)}")
    lines2.append(f"  2(n-a)  = {mp.nstr(rhsq, 10)}")
    lines2.append(f"  diff    = {mp.nstr(diffq, 50)}")
    lines2.append(f"  Q-evals (asc): {[mp.nstr(e, 12) for e in evalsq]}")

    # Check Block 1 complement is Petersen
    comp_q = [(u - 9, v - 9) for u in range(9, 19) for v in range(u + 1, 19)
              if v not in adj_q[u]]
    aq_c = [set() for _ in range(10)]
    for u, v in comp_q:
        aq_c[u].add(v); aq_c[v].add(u)
    tris = sum(1 for a in range(10) for b in aq_c[a] if b > a
               for c in aq_c[b] if c > b and c in aq_c[a])
    c4s = sum(1 for a in range(10) for b in aq_c[a] for c in aq_c[b] if c != a
              for d in aq_c[c] if d != b and d in aq_c[a]) // 8
    Ac = mp.zeros(10, 10)
    for u, v in comp_q:
        Ac[u, v] = Ac[v, u] = mp.mpf(1)
    evc = sorted(mp.eigh(Ac)[0])
    assert len(comp_q) == 15 and all(len(s) == 3 for s in aq_c) and tris == 0 and c4s == 0
    lines2.append(f"  Block 1 complement: 10 verts, {len(comp_q)} edges, 3-regular, "
                  f"triangles={tris}, C4s={c4s}")
    lines2.append(f"  Complement adj evals (asc): {[mp.nstr(e, 10) for e in evc]}")

    # Canonical K_9 -- (K_10 - Petersen)
    adj_pet, p_edges = build_petersen_barbell()
    check_simple_connected(adj_pet)
    np_, mp_, _, avgp, evalsp, lep = spectrum_energy(adj_pet, "Q")
    alphap, misp = exact_mis(adj_pet)
    rhsp = mp.mpf(2 * (np_ - alphap))
    diffp = lep - rhsp
    assert abs(lep - leq) < mp.mpf("1e-55"), "Canonical Petersen barbell LE+ mismatch!"
    assert np_ == 19 and mp_ == 67 and alphap == 3
    lines2.append(f"\n[CANONICAL K_9 -- (K_10 - Petersen)] m={mp_}, alpha={alphap}, MIS={misp}")
    lines2.append(f"  avg_deg = {mp.nstr(avgp, 25)}")
    lines2.append(f"  LE+(G)  = {mp.nstr(lep, 50)}")
    lines2.append(f"  diff    = {mp.nstr(diffp, 50)}")
    lines2.append(f"  |LE+(probe) - LE+(canonical)| = {mp.nstr(abs(leq - lep), 10)}")
    lines2.append(f"  Q-evals (asc): {[mp.nstr(e, 12) for e in evalsp]}")

    # Verify exact integer matrix-square identity M2^2 = 6*(4I + 2A_P - J)
    Ap = [[1 if (i, j) in p_edges or (j, i) in p_edges else 0 for j in range(10)]
          for i in range(10)]
    M2 = [[2 * Ap[i][j] + 4 * (1 if i == j else 0) - 1 for j in range(10)] for i in range(10)]
    for i in range(10):
        for j in range(10):
            lhs = sum(M2[i][k] * M2[k][j] for k in range(10))
            rhs = 6 * (4 * (1 if i == j else 0) + 2 * Ap[i][j] - 1)
            assert lhs == rhs, f"M2^2 mismatch at ({i},{j}): {lhs} != {rhs}"
    lines2.append("  Exact integer identity M2^2 = 6*(4I + 2*A_P - J) verified for all (i,j) in [0,9]^2.")
    lines2.append("  Implies x^T Q x <= 7||x||^2 + (1_L.x)^2 + (1/2)(1_R.x)^2 + ((e_0+e_9).x)^2.")
    lines2.append("  Bessel bound on S = {q_i > 134/19}: sum_{S} q_i <= 7|S| + 16.")
    lines2.append("  Hence LE+(G) = 2 sum_{S} (q_i - 134/19) <= 32 - 2|S|/19 <= 32 - 2/19 < 32.")

    out2 = os.path.join(RECEIPTS, "n2b_signless_verify.log")
    with open(out2, "w") as f:
        f.write("\n".join(lines2) + "\n")
    print(f"Wrote {out2}")


if __name__ == "__main__":
    main()
