#!/usr/bin/env python3
"""Diagnostic analysis for C5-N2b: K_{2k}-M_k exact equality & Barbell(a,a) asymptotics."""
import json
import mpmath as mp


def barbell_le_gap(a):
    """Compute exact LE(Barbell(a,a)) - 2*(2a - 2) using 60-digit mpmath."""
    mp.mp.dps = 60
    n = 2 * a
    L = mp.matrix(n, n)
    # Clique 1: 0..a-1, Clique 2: a..2a-1, bridge: (0, a)
    for c in (0, a):
        for i in range(c, c + a):
            for j in range(c, c + a):
                if i != j:
                    L[i, j] = -1
    L[0, a] = -1
    L[a, 0] = -1
    for i in range(n):
        L[i, i] = -sum(L[i, j] for j in range(n) if j != i)
    m = a * (a - 1) + 1
    dbar = mp.mpf(2 * m) / mp.mpf(n)
    evals = sorted([mp.re(x) for x in mp.eigsy(L, eigvals_only=True)], reverse=True)
    LE = sum(abs(x - dbar) for x in evals)
    alpha = 2
    tau = n - alpha
    diff = LE - 2 * tau
    return m, dbar, LE, diff, evals


def k2k_minus_mk_check(k):
    mp.mp.dps = 60
    n = 2 * k
    # Exact spectrum: 2k (mult k-1), 2k-2 (mult k), 0 (mult 1); dbar = 2k-2
    dbar = mp.mpf(2 * k - 2)
    LE = (k - 1) * abs(2 * k - dbar) + k * abs(2 * k - 2 - dbar) + abs(0 - dbar)
    tau = n - 2
    return LE, tau, LE - 2 * tau


def main():
    mp.mp.dps = 60
    print("=== Exact Equality Family: K_{2k} - M_k ===")
    for k in [3, 4, 5, 10, 20, 50]:
        LE, tau, diff = k2k_minus_mk_check(k)
        print(f"k={k:>2} (n={2*k:>3}): LE={mp.nstr(LE, 12)}, 2*tau={2*tau}, diff={mp.nstr(diff, 12)}")

    print("\n=== Asymptotic Tight Family: Barbell(a, a) ===")
    for a in [5, 10, 15, 20, 25, 30]:
        m, dbar, LE, diff, _ = barbell_le_gap(a)
        print(
            f"a={a:>2} (n={2*a:>2}): diff={mp.nstr(diff, 15)}, "
            f"a*diff={mp.nstr(a * diff, 10)}, a^2*diff={mp.nstr(a * a * diff, 10)}"
        )

    try:
        with open("route_c/receipts/n2b_n10_summary.json", "r", encoding="utf-8") as f:
            s = json.load(f)
        print("\n=== n=10 Exhaustive Microscope Summary ===")
        print(f"count={s['count']} (exact_match={s['exact_match']}), viol={s['viol_count']}")
        print(f"min_diff={s['min_diff']:.12f}")
        print(f"tight_005={s['tight_005']}, tight_020={s['tight_020']}")
        print(f"S_tau viol={s['s_tau_viol']}, min_gap={s['min_s_tau_gap']:.6f}")
        print(f"S_{{tau-1}} viol={s['s_taum1_viol']}, min_gap={s['min_s_taum1_gap']:.6f}")
        print(f"S_{{tau+1}} viol={s['s_taup1_viol']}, min_gap={s['min_s_taup1_gap']:.6f}")
        print(f"tr(L[U]) viol={s['tr_u_viol']}, min_gap={s['min_tr_u_gap']:.6f}")
        print(f"hist(k* - tau) = {s['hist_kstar_minus_tau']}")
        print(f"hist(k_ge - tau) = {s['hist_kge_minus_tau']}")
    except FileNotFoundError:
        pass


if __name__ == "__main__":
    main()
