#!/usr/bin/env python3
"""Independent 60-digit mpmath verifier for C5-N2b Laplacian Energy vs 2(n - alpha)."""
import argparse
import hashlib
import json
import mpmath as mp


def parse_g6(s):
    n = ord(s[0]) - 63
    adj = [0] * n
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def exact_alpha(n, adj):
    best = 0
    def dfs(cand, sz):
        nonlocal best
        if cand == 0:
            if sz > best:
                best = sz
            return
        if sz + cand.bit_count() <= best:
            return
        # pick highest-degree vertex in cand
        tmp = cand
        bv = -1
        bd = -1
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            dg = (cand & adj[v]).bit_count()
            if dg > bd:
                bd = dg
                bv = v
        vb = 1 << bv
        dfs(cand & ~(vb | adj[bv]), sz + 1)
        if bd > 0:
            dfs(cand & ~vb, sz)
    dfs((1 << n) - 1, 0)
    return best


def verify_adj(n, adj):
    m = sum(row.bit_count() for row in adj) // 2
    L = mp.matrix(n, n)
    for i in range(n):
        L[i, i] = mp.mpf(adj[i].bit_count())
        for j in range(n):
            if i != j and ((adj[i] >> j) & 1):
                L[i, j] = mp.mpf(-1)
    evals = [mp.re(x) for x in mp.eigsy(L, eigvals_only=True)]
    evals.sort(reverse=True)
    dbar = mp.mpf(2 * m) / mp.mpf(n)
    LE = sum(abs(x - dbar) for x in evals)
    alpha = exact_alpha(n, adj)
    tau = n - alpha
    diff = LE - mp.mpf(2 * tau)
    return m, alpha, tau, LE, diff, evals


def verify_g6(s):
    n, adj = parse_g6(s)
    return (n,) + verify_adj(n, adj)


def main():
    mp.mp.dps = 60
    ap = argparse.ArgumentParser()
    ap.add_argument("input", help="JSON summary file (n2b_n10_summary.json or n2b_vns_results.json)")
    ap.add_argument("--log", default=None)
    ap.add_argument("--max-check", type=int, default=30)
    args = ap.parse_args()

    with open(args.input, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    lines = []
    lines.append("C5-N2b Independent 60-digit mpmath Verification")
    lines.append(f"Input: {args.input}")
    lines.append(f"SHA256: {sha}")
    lines.append("-" * 88)

    items = data.get("top", data.get("candidates", []))[: args.max_check]
    min_diff = None
    counterexamples = 0
    for idx, item in enumerate(items):
        if "g6" in item:
            n, m, alpha, tau, LE, diff, _ = verify_g6(item["g6"])
            label = item["g6"]
        else:
            n = item["n"]
            adj = [0] * n
            for u, nbrs in enumerate(item["adj"]):
                for v in nbrs:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            m, alpha, tau, LE, diff, _ = verify_adj(n, adj)
            label = item.get("family", f"n{n}_#{idx}")
        rep_diff = item["diff"]
        err = abs(float(diff) - rep_diff)
        assert err < 1e-6, f"diff mismatch at {label}: mp={float(diff)} rep={rep_diff}"
        if min_diff is None or diff < min_diff:
            min_diff = diff
        status = "COUNTEREXAMPLE!" if diff < mp.mpf("-1e-6") else "OK"
        if diff < mp.mpf("-1e-6"):
            counterexamples += 1
        lines.append(
            f"[{idx+1:>2}] {label:<24} n={n:>2} m={m:>3} a={alpha:>2} tau={tau:>2} "
            f"LE={mp.nstr(LE, 18)} diff={mp.nstr(diff, 18)} {status}"
        )

    lines.append("-" * 88)
    lines.append(
        f"Verified {len(items)} graphs at 60-digit mpmath. "
        f"min_diff={mp.nstr(min_diff, 18) if min_diff is not None else 'N/A'}, "
        f"counterexamples={counterexamples}"
    )
    out = "\n".join(lines) + "\n"
    print(out, end="")
    if args.log:
        with open(args.log, "w", encoding="utf-8") as f:
            f.write(out)


if __name__ == "__main__":
    main()
