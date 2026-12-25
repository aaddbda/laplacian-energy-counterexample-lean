#!/usr/bin/env python3
"""Run exhaustive n=10 connected graph scan for C5-N2b across 24 parallel shards."""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT_DIR = "/home/canary/antigravity"
NAUTY_ROOT = f"{ROOT_DIR}/route_c/tools/nauty/root"
GENG = f"{NAUTY_ROOT}/usr/bin/nauty-geng"
SCANNER = f"{ROOT_DIR}/route_c/scripts/n2b_n10_scan"
SHARD_DIR = f"{ROOT_DIR}/route_c/receipts/n2b_n10_shards"
OUT_JSON = f"{ROOT_DIR}/route_c/receipts/n2b_n10_summary.json"


def run_shard(idx, total):
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = f"{NAUTY_ROOT}/usr/lib/x86_64-linux-gnu:{NAUTY_ROOT}/usr/lib"
    out_path = os.path.join(SHARD_DIR, f"shard_{idx:02d}.json")
    cmd = f'"{GENG}" -c -q 10 {idx}/{total} | "{SCANNER}" --top 30 --out "{out_path}"'
    t0 = time.time()
    p = subprocess.run(["bash", "-o", "pipefail", "-c", cmd], env=env, capture_output=True, text=True)
    dt = time.time() - t0
    if p.returncode != 0:
        raise RuntimeError(f"Shard {idx}/{total} failed (rc={p.returncode}): {p.stderr}")
    with open(out_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    return idx, data, dt


def main():
    shards = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    os.makedirs(SHARD_DIR, exist_ok=True)
    t_start = time.time()

    results = []
    with ThreadPoolExecutor(max_workers=shards) as ex:
        futs = [ex.submit(run_shard, i, shards) for i in range(shards)]
        for fut in as_completed(futs):
            idx, data, dt = fut.result()
            print(
                f"[shard {idx:02d}/{shards}] count={data['count']} "
                f"viol={data['viol_count']} min_diff={data['min_diff']:.6f} ({dt:.1f}s)",
                flush=True,
            )
            results.append(data)

    total_time = time.time() - t_start
    total_count = sum(r["count"] for r in results)
    viol_count = sum(r["viol_count"] for r in results)
    tight_005 = sum(r["tight_005"] for r in results)
    tight_020 = sum(r["tight_020"] for r in results)
    s_tau_viol = sum(r["s_tau_viol"] for r in results)
    s_taum1_viol = sum(r["s_taum1_viol"] for r in results)
    s_taup1_viol = sum(r["s_taup1_viol"] for r in results)
    tr_u_viol = sum(r["tr_u_viol"] for r in results)

    min_diff = min(r["min_diff"] for r in results)
    min_s_tau_gap = min(r["min_s_tau_gap"] for r in results)
    min_s_taum1_gap = min(r["min_s_taum1_gap"] for r in results)
    min_s_taup1_gap = min(r["min_s_taup1_gap"] for r in results)
    min_tr_u_gap = min(r["min_tr_u_gap"] for r in results)

    hist_kstar = [sum(r["hist_kstar_minus_tau"][i] for r in results) for i in range(33)]
    hist_kge = [sum(r["hist_kge_minus_tau"][i] for r in results) for i in range(33)]

    all_top = []
    for r in results:
        all_top.extend(r["top"])
    all_top.sort(key=lambda x: x["diff"])
    top30 = all_top[:30]

    # Build sparse readable dicts for histograms
    kstar_dict = {str(i - 16): hist_kstar[i] for i in range(33) if hist_kstar[i] > 0}
    kge_dict = {str(i - 16): hist_kge[i] for i in range(33) if hist_kge[i] > 0}

    summary = {
        "n": 10,
        "expected_count": 11716571,
        "count": total_count,
        "exact_match": total_count == 11716571,
        "shards": shards,
        "wall_sec": round(total_time, 2),
        "viol_count": viol_count,
        "tight_005": tight_005,
        "tight_020": tight_020,
        "min_diff": min_diff,
        "min_s_tau_gap": min_s_tau_gap,
        "s_tau_viol": s_tau_viol,
        "min_s_taum1_gap": min_s_taum1_gap,
        "s_taum1_viol": s_taum1_viol,
        "min_s_taup1_gap": min_s_taup1_gap,
        "s_taup1_viol": s_taup1_viol,
        "min_tr_u_gap": min_tr_u_gap,
        "tr_u_viol": tr_u_viol,
        "hist_kstar_minus_tau": kstar_dict,
        "hist_kge_minus_tau": kge_dict,
        "top": top30,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)

    print("=" * 72)
    print(f"n=10 EXHAUSTIVE DONE in {total_time:.1f}s")
    print(f"count={total_count} (exact_match={summary['exact_match']})")
    print(f"viol_count={viol_count}, min_diff={min_diff:.12f}")
    print(f"tight_005={tight_005}, tight_020={tight_020}")
    print(f"s_tau_viol={s_tau_viol} (min_gap={min_s_tau_gap:.6f})")
    print(f"s_taum1_viol={s_taum1_viol} (min_gap={min_s_taum1_gap:.6f})")
    print(f"s_taup1_viol={s_taup1_viol} (min_gap={min_s_taup1_gap:.6f})")
    print(f"tr_u_viol={tr_u_viol} (min_gap={min_tr_u_gap:.6f})")
    print(f"hist(k* - tau) = {kstar_dict}")
    print(f"hist(k_ge - tau) = {kge_dict}")
    assert summary["exact_match"], f"Expected 11716571 graphs, got {total_count}"


if __name__ == "__main__":
    main()
