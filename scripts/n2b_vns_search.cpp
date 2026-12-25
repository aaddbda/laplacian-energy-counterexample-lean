#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAXN = 52;

struct GraphN {
    int n = 0;
    uint64_t adj[MAXN] = {};

    void clear(int n_) {
        n = n_;
        std::memset(adj, 0, sizeof(adj));
    }
    inline bool has_edge(int u, int v) const {
        return (adj[u] & (1ULL << v)) != 0ULL;
    }
    inline void add_edge(int u, int v) {
        if (u == v) return;
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    inline void toggle_edge(int u, int v) {
        if (u == v) return;
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }
    inline int edge_count() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += __builtin_popcountll(adj[i]);
        return s / 2;
    }
    bool is_connected() const {
        if (n == 0) return false;
        const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        uint64_t vis = 1ULL;
        uint64_t front = 1ULL;
        while (front) {
            uint64_t next = 0ULL;
            uint64_t f = front;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                next |= adj[u];
            }
            next &= ~vis;
            vis |= next;
            front = next;
        }
        return vis == full;
    }
};

// Symmetric tridiagonalization + tql1 (only std::fabs / std::sqrt / std::hypot)
static void sym_eigvals(int n, const double A_in[MAXN][MAXN], double d[MAXN]) {
    double a[MAXN][MAXN];
    double e[MAXN];
    for (int i = 0; i < n; ++i) {
        d[i] = 0.0;
        e[i] = 0.0;
        for (int j = 0; j < n; ++j) a[i][j] = A_in[i][j];
    }
    for (int i = n - 1; i > 0; --i) {
        int l = i - 1;
        double h = 0.0, scale = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; ++k) scale += std::fabs(a[i][k]);
            if (scale == 0.0) {
                e[i] = a[i][l];
            } else {
                for (int k = 0; k <= l; ++k) {
                    a[i][k] /= scale;
                    h += a[i][k] * a[i][k];
                }
                double f = a[i][l];
                double g = (f >= 0.0) ? -std::sqrt(h) : std::sqrt(h);
                e[i] = scale * g;
                h -= f * g;
                a[i][l] = f - g;
                f = 0.0;
                for (int j = 0; j <= l; ++j) {
                    g = 0.0;
                    for (int k = 0; k <= j; ++k) g += a[j][k] * a[i][k];
                    for (int k = j + 1; k <= l; ++k) g += a[k][j] * a[i][k];
                    e[j] = g / h;
                    f += e[j] * a[i][j];
                }
                double hh = f / (h + h);
                for (int j = 0; j <= l; ++j) {
                    f = a[i][j];
                    e[j] = g = e[j] - hh * f;
                    for (int k = 0; k <= j; ++k) a[j][k] -= (f * e[k] + g * a[i][k]);
                }
            }
        } else {
            e[i] = a[i][l];
        }
        d[i] = h;
    }
    for (int i = 0; i < n; ++i) d[i] = a[i][i];
    for (int i = 1; i < n; ++i) e[i - 1] = e[i];
    e[n - 1] = 0.0;

    for (int l = 0; l < n; ++l) {
        int iter = 0;
        int m;
        do {
            for (m = l; m < n - 1; ++m) {
                double dd = std::fabs(d[m]) + std::fabs(d[m + 1]);
                if (std::fabs(e[m]) + dd == dd) break;
            }
            if (m != l) {
                if (iter++ >= 80) break;
                double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
                double r = std::hypot(g, 1.0);
                g = d[m] - d[l] + e[l] / (g + ((g >= 0.0) ? r : -r));
                double s = 1.0, c = 1.0, p = 0.0;
                int i;
                for (i = m - 1; i >= l; --i) {
                    double f = s * e[i];
                    double b = c * e[i];
                    r = std::hypot(f, g);
                    e[i + 1] = r;
                    if (r == 0.0) {
                        d[i + 1] -= p;
                        e[m] = 0.0;
                        break;
                    }
                    s = f / r;
                    c = g / r;
                    g = d[i + 1] - p;
                    r = (d[i] - g) * s + 2.0 * c * b;
                    p = s * r;
                    d[i + 1] = g + p;
                    g = c * r - b;
                }
                if (r == 0.0 && i >= l) continue;
                d[l] -= p;
                e[l] = g;
                e[m] = 0.0;
            }
        } while (m != l);
    }
    std::sort(d, d + n, std::greater<double>());
}

// Fast exact MIS with greedy clique-cover / coloring upper bound
struct MISSolver {
    const GraphN* g = nullptr;
    int best = 0;
    uint64_t node_budget = 0;
    bool timed_out = false;

    void dfs(uint64_t cand, int sz) {
        if (timed_out) return;
        if (++node_budget > 2000000ULL) {
            timed_out = true;
            return;
        }
        if (cand == 0ULL) {
            if (sz > best) best = sz;
            return;
        }
        int rem = __builtin_popcountll(cand);
        if (sz + rem <= best) return;

        // Exact greedy clique-cover of G[cand]: every class cls is a clique,
        // so at most 1 vertex of cls can enter any independent set => num_colors >= alpha(G[cand]).
        int ord[MAXN];
        int col[MAXN];
        int k = 0;
        uint64_t left = cand;
        int num_colors = 0;
        while (left) {
            ++num_colors;
            uint64_t cls = 0ULL;
            uint64_t avail = left;
            while (avail) {
                int v = __builtin_ctzll(avail);
                uint64_t vb = 1ULL << v;
                cls |= vb;
                ord[k] = v;
                col[k] = num_colors;
                ++k;
                avail &= g->adj[v];
            }
            left &= ~cls;
        }
        // Reverse order: branch vertices with highest color number first
        for (int i = k - 1; i >= 0; --i) {
            if (sz + col[i] <= best) return;
            int v = ord[i];
            uint64_t vb = 1ULL << v;
            cand &= ~vb;
            dfs(cand & ~(g->adj[v]), sz + 1);
            if (timed_out) return;
        }
    }

    int solve(const GraphN& g_) {
        g = &g_;
        best = 0;
        node_budget = 0;
        timed_out = false;
        uint64_t full = (g->n == 64) ? ~0ULL : ((1ULL << g->n) - 1ULL);
        dfs(full, 0);
        return timed_out ? -1 : best;
    }
};

struct EvalResult {
    bool ok = false;
    int m = 0;
    int alpha = 0;
    int tau = 0;
    double LE = 0.0;
    double diff = 1e100;
};

static EvalResult eval_n2b(const GraphN& g) {
    EvalResult res;
    if (!g.is_connected()) return res;
    MISSolver ms;
    int alpha = ms.solve(g);
    if (alpha <= 0) return res;
    double L[MAXN][MAXN] = {};
    int m2 = 0;
    for (int i = 0; i < g.n; ++i) {
        int dg = __builtin_popcountll(g.adj[i]);
        L[i][i] = static_cast<double>(dg);
        m2 += dg;
        uint64_t nu = g.adj[i];
        while (nu) {
            int j = __builtin_ctzll(nu);
            nu &= (nu - 1ULL);
            L[i][j] = -1.0;
        }
    }
    double ev[MAXN];
    sym_eigvals(g.n, L, ev);
    double dbar = static_cast<double>(m2) / static_cast<double>(g.n);
    double LE = 0.0;
    for (int i = 0; i < g.n; ++i) LE += std::fabs(ev[i] - dbar);
    int tau = g.n - alpha;
    res.ok = true;
    res.m = m2 / 2;
    res.alpha = alpha;
    res.tau = tau;
    res.LE = LE;
    res.diff = LE - 2.0 * static_cast<double>(tau);
    return res;
}

static GraphN make_k2k_minus_mk(int n) {
    GraphN g;
    g.clear(n);
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((i ^ 1) != j) g.add_edge(i, j);
        }
    }
    return g;
}

static GraphN make_kk_box_k2(int k) {
    GraphN g;
    g.clear(2 * k);
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            g.add_edge(i, j);
            g.add_edge(k + i, k + j);
        }
        g.add_edge(i, k + i);
    }
    return g;
}

static GraphN make_clique_chain(const std::vector<int>& sizes, bool cycle) {
    GraphN g;
    int total = 0;
    for (int s : sizes) total += s;
    g.clear(total);
    std::vector<int> off;
    int cur = 0;
    for (int s : sizes) {
        off.push_back(cur);
        for (int i = 0; i < s; ++i) {
            for (int j = i + 1; j < s; ++j) g.add_edge(cur + i, cur + j);
        }
        cur += s;
    }
    int k = static_cast<int>(sizes.size());
    for (int i = 0; i + 1 < k; ++i) {
        g.add_edge(off[i], off[i + 1] + (sizes[i + 1] > 1 ? 1 : 0));
    }
    if (cycle && k >= 3) {
        g.add_edge(off[k - 1], off[0] + (sizes[0] > 1 ? 1 : 0));
    }
    return g;
}

static GraphN make_random_connected(int n, double p, std::mt19937_64& rng) {
    std::uniform_real_distribution<double> u(0.0, 1.0);
    GraphN g;
    for (int tr = 0; tr < 20; ++tr) {
        g.clear(n);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (u(rng) < p) g.add_edge(i, j);
            }
        }
        if (g.is_connected()) return g;
    }
    // Force a spanning path
    for (int i = 0; i + 1 < n; ++i) g.add_edge(i, i + 1);
    return g;
}

static GraphN make_windmill(int num_cliques, int clique_sz) {
    GraphN g;
    int n = 1 + num_cliques * (clique_sz - 1);
    g.clear(n);
    int cur = 1;
    for (int c = 0; c < num_cliques; ++c) {
        for (int i = 0; i < clique_sz - 1; ++i) {
            g.add_edge(0, cur + i);
            for (int j = i + 1; j < clique_sz - 1; ++j) g.add_edge(cur + i, cur + j);
        }
        cur += clique_sz - 1;
    }
    return g;
}

static GraphN make_seed(int family, int n, std::mt19937_64& rng, std::string& label) {
    if (family == 0) {
        // K_n minus matching OR K_k box K_2 (exact tightness for even n) + small perturbation
        GraphN g = (n % 2 == 0 && (rng() & 1ULL)) ? make_kk_box_k2(n / 2) : make_k2k_minus_mk(n);
        int pert = 1 + static_cast<int>(rng() % 4);
        for (int k = 0; k < pert; ++k) {
            int u = static_cast<int>(rng() % n);
            int v = static_cast<int>(rng() % n);
            if (u != v) g.toggle_edge(u, v);
        }
        label = (n % 2 == 0) ? "tight_even_pert" : "K_n-M_pert";
        return g;
    }
    if (family == 1) {
        // Barbell(a, b) with perturbation
        int a = std::max(3, n / 2 + static_cast<int>(rng() % 3) - 1);
        int b = n - a;
        if (b < 3) { b = 3; a = n - 3; }
        GraphN g = make_clique_chain({a, b}, false);
        int extra = static_cast<int>(rng() % 3);
        for (int k = 0; k < extra; ++k) {
            int u = static_cast<int>(rng() % a);
            int v = a + static_cast<int>(rng() % b);
            g.toggle_edge(u, v);
        }
        label = "barbell(" + std::to_string(a) + "," + std::to_string(b) + ")";
        return g;
    }
    if (family == 2) {
        // 3-clique or 4-clique chain/cycle
        int k = (n >= 16 && (rng() & 1ULL)) ? 4 : 3;
        std::vector<int> sz(k, n / k);
        for (int i = 0; i < n % k; ++i) sz[i]++;
        bool cyc = (rng() & 1ULL) != 0;
        GraphN g = make_clique_chain(sz, cyc);
        if (rng() & 1ULL) {
            int u = static_cast<int>(rng() % n);
            int v = static_cast<int>(rng() % n);
            if (u != v) g.toggle_edge(u, v);
        }
        label = std::string(cyc ? "cyc_cliques_" : "path_cliques_") + std::to_string(k);
        return g;
    }
    if (family == 3) {
        // Dense near-regular complement of sparse graph (small alpha)
        GraphN g;
        g.clear(n);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) g.add_edge(i, j);
        }
        int rem = n / 2 + static_cast<int>(rng() % (n + 1));
        for (int k = 0; k < rem; ++k) {
            int u = static_cast<int>(rng() % n);
            int v = static_cast<int>(rng() % n);
            if (u != v && g.has_edge(u, v)) g.toggle_edge(u, v);
        }
        label = "dense_near_reg";
        return g;
    }
    if (family == 4) {
        // Windmill + perturbation (or barbell with pendant leaf)
        if ((n - 1) % 3 == 0 && (n - 1) / 3 >= 2) {
            GraphN g = make_windmill((n - 1) / 3, 4);
            label = "windmill_K4";
            return g;
        }
        GraphN g = make_clique_chain({n / 2, n - n / 2 - 1, 1}, false);
        label = "barbell_pendant";
        return g;
    }
    // Random connected ER graph across density spectrum
    double ps[5] = {0.2, 0.35, 0.5, 0.7, 0.85};
    double p = ps[rng() % 5];
    label = "er_p" + std::to_string(static_cast<int>(p * 100));
    return make_random_connected(n, p, rng);
}

struct Candidate {
    double diff;
    double LE;
    int n;
    int m;
    int alpha;
    int tau;
    std::string family;
    GraphN g;
};

int main(int argc, char** argv) {
    int threads = 24;
    double total_sec = 90.0;
    std::string out_path = "route_c/receipts/n2b_vns_results.json";
    uint64_t seed = 20261225ULL;
    bool self_test = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--sec" && i + 1 < argc) total_sec = std::stod(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--seed" && i + 1 < argc) seed = std::stoull(argv[++i]);
        else if (a == "--self-test") self_test = true;
    }

    if (self_test) {
        // Dump 500 random graphs (n=12..18) + MISSolver alpha as JSON lines for Python verification
        std::mt19937_64 rng(424242ULL);
        for (int t = 0; t < 500; ++t) {
            int n = 12 + (t % 7);
            double p = 0.2 + 0.12 * (t % 6);
            GraphN g = make_random_connected(n, p, rng);
            MISSolver ms;
            int alpha = ms.solve(g);
            std::cout << "{\"n\": " << n << ", \"alpha\": " << alpha << ", \"adj\": [";
            for (int u = 0; u < n; ++u) {
                if (u) std::cout << ", ";
                std::cout << "[";
                uint64_t nu = g.adj[u];
                bool first = true;
                while (nu) {
                    int v = __builtin_ctzll(nu);
                    nu &= (nu - 1ULL);
                    if (!first) std::cout << ", ";
                    std::cout << v;
                    first = false;
                }
                std::cout << "]";
            }
            std::cout << "]}\n";
        }
        return 0;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<bool> counterexample_found{false};
    std::atomic<uint64_t> total_evals{0};
    std::mutex mtx;
    std::vector<Candidate> top;
    const size_t MAX_TOP = 40;
    double global_min_diff = 1e100;

    // Seed target sizes covering [11, 50]
    std::vector<int> ns;
    for (int n = 11; n <= 24; ++n) ns.push_back(n);
    for (int n = 25; n <= 50; n += 2) ns.push_back(n);
    // Include even 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50 explicitly
    for (int n = 26; n <= 50; n += 2) ns.push_back(n);

    auto submit = [&](const GraphN& g, const EvalResult& er, const std::string& fam) {
        if (!er.ok) return;
        // Skip exact trivial K_{2k}-M_k zeros unless we want 2 examples for receipt
        std::lock_guard<std::mutex> lk(mtx);
        if (er.diff < global_min_diff) {
            global_min_diff = er.diff;
            if (er.diff < -1e-6) {
                counterexample_found.store(true, std::memory_order_relaxed);
                std::cout << "[COUNTEREXAMPLE CANDIDATE!!] n=" << g.n << " m=" << er.m
                          << " alpha=" << er.alpha << " LE=" << std::setprecision(12) << er.LE
                          << " diff=" << er.diff << " fam=" << fam << "\n" << std::flush;
            }
        }
        bool record = (er.diff < 0.08) || (top.size() < MAX_TOP);
        if (record && (top.size() < MAX_TOP || er.diff < top.back().diff)) {
            bool dup = false;
            for (const auto& c : top) {
                if (c.n == g.n && c.m == er.m && std::fabs(c.diff - er.diff) < 1e-10) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                top.push_back({er.diff, er.LE, g.n, er.m, er.alpha, er.tau, fam, g});
                std::sort(top.begin(), top.end(), [](const Candidate& a, const Candidate& b) {
                    return a.diff < b.diff;
                });
                if (top.size() > MAX_TOP) top.pop_back();
            }
        }
    };

    // Deterministic checks of known tight families first (K_{2k}-M_k, K_k □ K_2, Barbell, CycleCliques)
    for (int k = 3; k <= 25; ++k) {
        int n = 2 * k;
        GraphN g = make_k2k_minus_mk(n);
        submit(g, eval_n2b(g), "exact_K" + std::to_string(n) + "-M" + std::to_string(k));
        GraphN g2 = make_kk_box_k2(k);
        submit(g2, eval_n2b(g2), "exact_K" + std::to_string(k) + "_box_K2");
    }
    for (int a = 4; a <= 25; ++a) {
        GraphN g = make_clique_chain({a, a}, false);
        submit(g, eval_n2b(g), "exact_barbell(" + std::to_string(a) + "," + std::to_string(a) + ")");
    }
    for (int a = 4; a <= 16; ++a) {
        GraphN g = make_clique_chain({a, a, a}, true);
        submit(g, eval_n2b(g), "exact_cyc3(" + std::to_string(a) + ")");
    }

    auto worker = [&](int tid) {
        std::mt19937_64 rng(seed + static_cast<uint64_t>(tid) * 0x9e3779b97f4a7c15ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        uint64_t levals = 0;
        int iter_outer = 0;

        while (!counterexample_found.load(std::memory_order_relaxed)) {
            double el = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (el >= total_sec) break;

            int n = ns[(tid + iter_outer) % ns.size()];
            int family = (tid + iter_outer / 2) % 6;
            std::string fam;
            GraphN g = make_seed(family, n, rng, fam);
            EvalResult cur = eval_n2b(g);
            if (!cur.ok) { ++iter_outer; continue; }
            ++levals;
            submit(g, cur, fam);

            double best_local = cur.diff;
            int sa_steps = (n <= 20) ? 1500 : (n <= 34 ? 600 : 250);
            double T0 = 0.25, T1 = 0.005;
            double logr = std::log(T1 / T0);

            for (int it = 0; it < sa_steps; ++it) {
                if ((it & 63) == 0) {
                    if (counterexample_found.load(std::memory_order_relaxed)) break;
                    double e2 = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    if (e2 >= total_sec) break;
                }
                double frac = static_cast<double>(it) / static_cast<double>(sa_steps);
                double T = T0 * std::exp(logr * frac);

                int move = static_cast<int>(rng() % 3);
                int u1 = -1, v1 = -1, u2 = -1, v2 = -1;
                if (move == 0 || move == 1) {
                    // Single edge flip
                    u1 = static_cast<int>(rng() % n);
                    v1 = static_cast<int>(rng() % n);
                    if (u1 == v1) continue;
                    g.toggle_edge(u1, v1);
                } else {
                    // Two-edge flip (preserve density loosely)
                    u1 = static_cast<int>(rng() % n);
                    v1 = static_cast<int>(rng() % n);
                    u2 = static_cast<int>(rng() % n);
                    v2 = static_cast<int>(rng() % n);
                    if (u1 == v1 || u2 == v2) continue;
                    g.toggle_edge(u1, v1);
                    g.toggle_edge(u2, v2);
                }

                EvalResult nxt = eval_n2b(g);
                ++levals;
                bool accept = false;
                if (nxt.ok) {
                    double d = nxt.diff - cur.diff;
                    if (d <= 0.0 || u01(rng) < std::exp(-d / T)) accept = true;
                    if (nxt.diff < best_local) {
                        best_local = nxt.diff;
                        accept = true;
                        if (nxt.diff < 0.08) submit(g, nxt, fam + "+sa");
                    }
                }
                if (accept) {
                    cur = nxt;
                } else {
                    if (u2 >= 0) g.toggle_edge(u2, v2);
                    g.toggle_edge(u1, v1);
                }
            }
            ++iter_outer;
        }
        total_evals.fetch_add(levals, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    pool.reserve(threads);
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    double elapsed = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();
    std::ofstream out(out_path);
    out << std::setprecision(15);
    out << "{\n";
    out << "  \"wall_sec\": " << elapsed << ",\n";
    out << "  \"threads\": " << threads << ",\n";
    out << "  \"total_evals\": " << total_evals.load() << ",\n";
    out << "  \"counterexample_found\": " << (counterexample_found.load() ? "true" : "false") << ",\n";
    out << "  \"global_min_diff\": " << global_min_diff << ",\n";
    out << "  \"candidates\": [\n";
    for (size_t i = 0; i < top.size(); ++i) {
        const auto& c = top[i];
        out << "    {\"n\": " << c.n << ", \"m\": " << c.m
            << ", \"alpha\": " << c.alpha << ", \"tau\": " << c.tau
            << ", \"LE\": " << c.LE << ", \"diff\": " << c.diff
            << ", \"family\": \"" << c.family << "\", \"adj\": [";
        for (int u = 0; u < c.n; ++u) {
            if (u) out << ", ";
            out << "[";
            uint64_t nu = c.g.adj[u];
            bool first = true;
            while (nu) {
                int v = __builtin_ctzll(nu);
                nu &= (nu - 1ULL);
                if (!first) out << ", ";
                out << v;
                first = false;
            }
            out << "]";
        }
        out << "]}" << (i + 1 < top.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";

    std::cout << "VNS done in " << std::fixed << std::setprecision(1) << elapsed
              << "s | evals=" << total_evals.load()
              << " | min_diff=" << std::setprecision(12) << global_min_diff
              << " | counterexample=" << (counterexample_found.load() ? "YES" : "NO")
              << "\n";
    return 0;
}
