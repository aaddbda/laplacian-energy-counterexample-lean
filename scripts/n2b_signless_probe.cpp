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
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAXN = 40;

struct Graph {
    int n = 0;
    uint64_t adj[MAXN] = {};

    void clear(int n_) {
        n = n_;
        std::memset(adj, 0, sizeof(adj));
    }
    inline void add_edge(int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    inline void toggle_edge(int u, int v) {
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }
    inline bool has_edge(int u, int v) const {
        return (adj[u] & (1ULL << v)) != 0ULL;
    }
    bool connected() const {
        uint64_t vis = 1ULL, front = 1ULL;
        while (front) {
            uint64_t nxt = 0ULL;
            for (uint64_t f = front; f; f &= (f - 1ULL)) nxt |= adj[__builtin_ctzll(f)];
            nxt &= ~vis;
            vis |= nxt;
            front = nxt;
        }
        return vis == ((n == 64) ? ~0ULL : ((1ULL << n) - 1ULL));
    }
};

struct MISSolver {
    const Graph* g = nullptr;
    int best = 0;

    void dfs(uint64_t cand, int depth) {
        if (depth + __builtin_popcountll(cand) <= best) return;
        if (!cand) {
            if (depth > best) best = depth;
            return;
        }
        int colors = 0;
        uint64_t uncol = cand;
        int order[MAXN], col[MAXN], len = 0;
        while (uncol) {
            ++colors;
            uint64_t avail = uncol;
            while (avail) {
                int v = __builtin_ctzll(avail);
                avail &= (avail - 1ULL);
                uncol &= ~(1ULL << v);
                order[len] = v;
                col[len] = colors;
                ++len;
                avail &= g->adj[v];
            }
        }
        while (len > 0) {
            if (depth + col[len - 1] <= best) return;
            int v = order[--len];
            cand &= ~(1ULL << v);
            dfs(cand & ~(g->adj[v]), depth + 1);
        }
    }

    int solve(const Graph& gr) {
        g = &gr;
        best = 0;
        uint64_t all = (gr.n == 64) ? ~0ULL : ((1ULL << gr.n) - 1ULL);
        dfs(all, 0);
        return best;
    }
};

static void sym_eigvals(int n, double A[MAXN][MAXN], double d[MAXN]) {
    double e[MAXN] = {};
    for (int i = n - 1; i > 0; --i) {
        int l = i - 1;
        double h = 0.0, scale = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; ++k) scale += std::fabs(A[i][k]);
            if (scale == 0.0) e[i] = A[i][l];
            else {
                for (int k = 0; k <= l; ++k) { A[i][k] /= scale; h += A[i][k] * A[i][k]; }
                double f = A[i][l];
                double g = (f >= 0.0) ? -std::sqrt(h) : std::sqrt(h);
                e[i] = scale * g;
                h -= f * g;
                A[i][l] = f - g;
                f = 0.0;
                for (int j = 0; j <= l; ++j) {
                    g = 0.0;
                    for (int k = 0; k <= j; ++k) g += A[j][k] * A[i][k];
                    for (int k = j + 1; k <= l; ++k) g += A[k][j] * A[i][k];
                    e[j] = g / h;
                    f += e[j] * A[i][j];
                }
                double hh = f / (h + h);
                for (int j = 0; j <= l; ++j) {
                    f = A[i][j];
                    e[j] = g = e[j] - hh * f;
                    for (int k = 0; k <= j; ++k) A[j][k] -= (f * e[k] + g * A[i][k]);
                }
            }
        } else e[i] = A[i][l];
        d[i] = h;
    }
    e[0] = 0.0;
    for (int i = 0; i < n; ++i) d[i] = A[i][i];
    for (int i = 1; i < n; ++i) e[i - 1] = e[i];
    e[n - 1] = 0.0;

    for (int l = 0; l < n; ++l) {
        int iter = 0;
        while (true) {
            int m = l;
            while (m < n - 1) {
                double dd = std::fabs(d[m]) + std::fabs(d[m + 1]);
                if (std::fabs(e[m]) + dd == dd) break;
                ++m;
            }
            if (m == l || ++iter == 60) break;
            double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            double r = std::hypot(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + ((g >= 0.0) ? r : -r));
            double s = 1.0, c = 1.0, p = 0.0;
            for (int i = m - 1; i >= l; --i) {
                double f = s * e[i], b = c * e[i];
                r = std::hypot(f, g);
                e[i + 1] = r;
                if (r == 0.0) { d[i + 1] -= p; e[m] = 0.0; break; }
                s = f / r; c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
            }
            if (r == 0.0 && l < m) continue;
            d[l] -= p; e[l] = g; e[m] = 0.0;
        }
    }
}

static double eval_signless_diff(const Graph& g, int& out_m, int& out_alpha, double& out_LEQ) {
    if (!g.connected()) return 1e9;
    const int n = g.n;
    double Q[MAXN][MAXN] = {};
    int m2 = 0;
    for (int i = 0; i < n; ++i) {
        int di = __builtin_popcountll(g.adj[i]);
        m2 += di;
        Q[i][i] = static_cast<double>(di);
        for (uint64_t mask = g.adj[i] & ~((1ULL << (i + 1)) - 1ULL); mask; mask &= (mask - 1ULL)) {
            int j = __builtin_ctzll(mask);
            Q[i][j] = 1.0;
            Q[j][i] = 1.0;
        }
    }
    double ev[MAXN];
    sym_eigvals(n, Q, ev);
    double dbar = static_cast<double>(m2) / static_cast<double>(n);
    double LEQ = 0.0;
    for (int i = 0; i < n; ++i) LEQ += std::fabs(ev[i] - dbar);
    MISSolver mis;
    int alpha = mis.solve(g);
    out_m = m2 / 2;
    out_alpha = alpha;
    out_LEQ = LEQ;
    return LEQ - 2.0 * static_cast<double>(n - alpha);
}

int main(int argc, char** argv) {
    int threads = 24;
    double sec_limit = 60.0;
    std::string out_path = "n2b_upgrade/receipts/n2b_signless_probe.json";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--sec" && i + 1 < argc) sec_limit = std::stod(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<uint64_t> total_evals{0};
    std::mutex mtx;
    double global_min = 1e9;
    int best_n = 0, best_m = 0, best_a = 0;
    double best_LEQ = 0.0;
    Graph best_g;
    std::string best_fam;

    auto worker = [&](int tid) {
        std::mt19937_64 rng(99173ULL + static_cast<uint64_t>(tid) * 0xbf58476d1ce4e5b9ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        uint64_t levals = 0;
        while (true) {
            double el = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (el >= sec_limit) break;

            int n = 10 + static_cast<int>(rng() % 27); // 10..36
            Graph g;
            g.clear(n);
            int mode = static_cast<int>(rng() % 3);
            std::string fam;
            if (mode == 0) {
                int a = std::max(3, n / 2);
                for (int i = 0; i < a; ++i) for (int j = i + 1; j < a; ++j) g.add_edge(i, j);
                for (int i = a; i < n; ++i) for (int j = i + 1; j < n; ++j) g.add_edge(i, j);
                g.add_edge(0, a);
                fam = "barbell_Q";
            } else if (mode == 1) {
                // Complete bipartite minus edges (bipartite: Spec(Q) = Spec(L)!)
                int a = std::max(2, n / 2);
                for (int i = 0; i < a; ++i) for (int j = a; j < n; ++j) g.add_edge(i, j);
                int dels = static_cast<int>(rng() % (n / 2 + 1));
                for (int k = 0; k < dels; ++k) {
                    int u = static_cast<int>(rng() % a);
                    int v = a + static_cast<int>(rng() % (n - a));
                    if (g.has_edge(u, v)) g.toggle_edge(u, v);
                }
                fam = "bip_del_Q";
            } else {
                double p = 0.25 + 0.65 * (static_cast<double>(rng() % 100) / 100.0);
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if (static_cast<double>(rng() % 1000) / 1000.0 < p) g.add_edge(i, j);
                    }
                }
                fam = "er_Q";
            }
            if (!g.connected()) continue;

            int m = 0, alpha = 0;
            double LEQ = 0.0;
            double cur = eval_signless_diff(g, m, alpha, LEQ);
            ++levals;
            Graph lg = g;
            int lm = m, la = alpha;
            double lLEQ = LEQ, ld = cur;

            for (int st = 0; st < 800; ++st) {
                int u = static_cast<int>(rng() % n);
                int v = static_cast<int>(rng() % n);
                if (u == v) continue;
                g.toggle_edge(u, v);
                if (!g.connected()) { g.toggle_edge(u, v); continue; }
                int nm = 0, na = 0;
                double nLEQ = 0.0;
                double nd = eval_signless_diff(g, nm, na, nLEQ);
                ++levals;
                double T = 0.5 * std::pow(0.02, static_cast<double>(st) / 800.0);
                if (nd < cur || u01(rng) < std::exp((cur - nd) / T)) {
                    cur = nd;
                    if (nd < ld) { ld = nd; lg = g; lm = nm; la = na; lLEQ = nLEQ; }
                } else g.toggle_edge(u, v);
            }

            std::lock_guard<std::mutex> lk(mtx);
            if (ld < global_min) {
                global_min = ld;
                best_n = n; best_m = lm; best_a = la; best_LEQ = lLEQ; best_g = lg; best_fam = fam;
                if (ld < -1e-6) {
                    std::cout << "[Q-CX! n=" << n << "] m=" << lm << " alpha=" << la
                              << " LE+=" << std::fixed << std::setprecision(8) << lLEQ
                              << " diff=" << ld << " (" << fam << ")\n" << std::flush;
                }
            }
        }
        total_evals.fetch_add(levals);
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    double elapsed = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();

    std::ofstream ofs(out_path);
    ofs << std::setprecision(15);
    ofs << "{\n";
    ofs << "  \"n_range\": [10, 36], \"wall_sec\": " << elapsed
        << ", \"threads\": " << threads << ", \"total_evals\": " << total_evals.load() << ",\n";
    ofs << "  \"counterexample_found\": " << (global_min < -1e-6 ? "true" : "false") << ",\n";
    ofs << "  \"min_diff\": " << global_min << ", \"best_n\": " << best_n
        << ", \"best_m\": " << best_m << ", \"best_alpha\": " << best_a
        << ", \"best_LEQ\": " << best_LEQ << ", \"best_family\": \"" << best_fam << "\",\n";
    ofs << "  \"adj\": [";
    for (int i = 0; i < best_g.n; ++i) {
        if (i) ofs << ", ";
        ofs << "[";
        bool first = true;
        for (int j = 0; j < best_g.n; ++j) {
            if (best_g.has_edge(i, j)) {
                if (!first) ofs << ", ";
                ofs << j;
                first = false;
            }
        }
        ofs << "]";
    }
    ofs << "]\n}\n";

    std::cout << "[SIGNLESS Q PROBE DONE] wall=" << std::fixed << std::setprecision(2) << elapsed
              << "s evals=" << total_evals.load()
              << " min_diff=" << std::setprecision(8) << global_min
              << " at n=" << best_n << " m=" << best_m << " alpha=" << best_a
              << " (" << best_fam << ")\n";
    return 0;
}
