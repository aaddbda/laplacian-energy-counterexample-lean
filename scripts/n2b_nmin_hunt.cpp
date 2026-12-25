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
#include <sstream>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAXN = 32;

struct Graph {
    int n = 0;
    uint32_t adj[MAXN] = {};

    void clear(int n_) {
        n = n_;
        std::memset(adj, 0, sizeof(adj));
    }
    inline void add_edge(int u, int v) {
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
    }
    inline void toggle_edge(int u, int v) {
        adj[u] ^= (1u << v);
        adj[v] ^= (1u << u);
    }
    inline bool has_edge(int u, int v) const {
        return (adj[u] & (1u << v)) != 0u;
    }
    bool connected() const {
        uint32_t vis = 1u, front = 1u;
        while (front) {
            uint32_t nxt = 0u;
            for (uint32_t f = front; f; f &= (f - 1u)) {
                nxt |= adj[__builtin_ctz(f)];
            }
            nxt &= ~vis;
            vis |= nxt;
            front = nxt;
        }
        return vis == ((n == 32) ? ~0u : ((1u << n) - 1u));
    }
    int edge_count() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += __builtin_popcount(adj[i]);
        return s / 2;
    }
};

// Exact Maximum Independent Set with greedy clique-cover upper bound
struct MISSolver {
    const Graph* g = nullptr;
    int best = 0;

    void dfs(uint32_t cand, int depth) {
        if (depth + __builtin_popcount(cand) <= best) return;
        if (!cand) {
            if (depth > best) best = depth;
            return;
        }
        // Greedy clique cover bound
        int colors = 0;
        uint32_t uncol = cand;
        int order[MAXN];
        int col[MAXN];
        int len = 0;
        while (uncol) {
            ++colors;
            uint32_t clique_avail = uncol;
            while (clique_avail) {
                int v = __builtin_ctz(clique_avail);
                clique_avail &= (clique_avail - 1u);
                uncol &= ~(1u << v);
                order[len] = v;
                col[len] = colors;
                ++len;
                // Only vertices adjacent to v can join the same clique!
                clique_avail &= g->adj[v];
            }
        }
        while (len > 0) {
            if (depth + col[len - 1] <= best) return;
            int v = order[--len];
            cand &= ~(1u << v);
            dfs(cand & ~(g->adj[v]), depth + 1);
        }
    }

    int solve(const Graph& gr) {
        g = &gr;
        best = 0;
        uint32_t all = (gr.n == 32) ? ~0u : ((1u << gr.n) - 1u);
        dfs(all, 0);
        return best;
    }
};

// Householder tridiagonalization + implicit QL shifts for symmetric matrix (up to 32x32)
static void sym_eigvals(int n, double A[MAXN][MAXN], double d[MAXN]) {
    double e[MAXN] = {};
    for (int i = n - 1; i > 0; --i) {
        int l = i - 1;
        double h = 0.0, scale = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; ++k) scale += std::fabs(A[i][k]);
            if (scale == 0.0) {
                e[i] = A[i][l];
            } else {
                for (int k = 0; k <= l; ++k) {
                    A[i][k] /= scale;
                    h += A[i][k] * A[i][k];
                }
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
        } else {
            e[i] = A[i][l];
        }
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
            if (m == l) break;
            if (++iter == 60) break;
            double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            double r = std::hypot(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + ((g >= 0.0) ? r : -r));
            double s = 1.0, c = 1.0, p = 0.0;
            for (int i = m - 1; i >= l; --i) {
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
            if (r == 0.0 && l < m) continue;
            d[l] -= p;
            e[l] = g;
            e[m] = 0.0;
        }
    }
}

static double eval_diff(const Graph& g, int& out_m, int& out_alpha, double& out_LE) {
    if (!g.connected()) return 1e9;
    const int n = g.n;
    double A[MAXN][MAXN] = {};
    int m2 = 0;
    for (int i = 0; i < n; ++i) {
        int di = __builtin_popcount(g.adj[i]);
        m2 += di;
        A[i][i] = static_cast<double>(di);
        for (uint32_t mask = g.adj[i] & ~((1u << (i + 1)) - 1u); mask; mask &= (mask - 1u)) {
            int j = __builtin_ctz(mask);
            A[i][j] = -1.0;
            A[j][i] = -1.0;
        }
    }
    double ev[MAXN];
    sym_eigvals(n, A, ev);
    double dbar = static_cast<double>(m2) / static_cast<double>(n);
    double LE = 0.0;
    for (int i = 0; i < n; ++i) LE += std::fabs(ev[i] - dbar);
    MISSolver mis;
    int alpha = mis.solve(g);
    out_m = m2 / 2;
    out_alpha = alpha;
    out_LE = LE;
    return LE - 2.0 * static_cast<double>(n - alpha);
}

struct Cand {
    int n = 0;
    int m = 0;
    int alpha = 0;
    double LE = 0.0;
    double diff = 1e9;
    std::string family;
    Graph g;
};

static void make_seed(int mode, int n, std::mt19937_64& rng, Graph& g, std::string& name) {
    g.clear(n);
    if (mode == 0) {
        // Asymmetric barbell K_a -- K_b with random deletions in R
        int a = std::max(3, n / 2 - static_cast<int>(rng() % 4));
        int b = n - a;
        for (int i = 0; i < a; ++i) for (int j = i + 1; j < a; ++j) g.add_edge(i, j);
        for (int i = a; i < n; ++i) for (int j = i + 1; j < n; ++j) g.add_edge(i, j);
        int nb = 1 + static_cast<int>(rng() % 3);
        for (int t = 0; t < nb; ++t) g.add_edge(t % a, a + (t % b));
        // Delete some P3s or matching edges in R (and optionally L)
        int del_p3 = static_cast<int>(rng() % (b / 3 + 1));
        for (int q = 0; q < del_p3; ++q) {
            int u = a + 3 * q;
            g.toggle_edge(u, u + 1);
            g.toggle_edge(u + 1, u + 2);
        }
        name = "barbell(" + std::to_string(a) + "," + std::to_string(b) + ")_p3x" + std::to_string(del_p3);
    } else if (mode == 1) {
        // Asymmetric barbell with matching deleted + SA
        int a = std::max(3, n / 2 - 2 + static_cast<int>(rng() % 5));
        int b = n - a;
        for (int i = 0; i < a; ++i) for (int j = i + 1; j < a; ++j) g.add_edge(i, j);
        for (int i = a; i < n; ++i) for (int j = i + 1; j < n; ++j) g.add_edge(i, j);
        g.add_edge(0, a);
        int dm = static_cast<int>(rng() % (b / 2 + 1));
        for (int q = 0; q < dm; ++q) g.toggle_edge(a + 2 * q, a + 2 * q + 1);
        name = "barbell_M(" + std::to_string(a) + "," + std::to_string(b) + ")";
    } else if (mode == 2) {
        // Dense near-regular K_n minus random edges
        double del_p = 0.05 + 0.25 * (static_cast<double>(rng() % 100) / 100.0);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (static_cast<double>(rng() % 1000) / 1000.0 >= del_p) g.add_edge(i, j);
            }
        }
        name = "dense_kn_del";
    } else {
        // 3-clique chain / triangle-free complement
        int a = std::max(3, n / 3);
        int b = std::max(3, (n - a) / 2);
        for (int i = 0; i < a; ++i) for (int j = i + 1; j < a; ++j) g.add_edge(i, j);
        for (int i = a; i < a + b; ++i) for (int j = i + 1; j < a + b; ++j) g.add_edge(i, j);
        for (int i = a + b; i < n; ++i) for (int j = i + 1; j < n; ++j) g.add_edge(i, j);
        g.add_edge(0, a);
        g.add_edge(a + 1, a + b);
        name = "3clique_chain";
    }
}

int main(int argc, char** argv) {
    int nmin = 11, nmax = 26, threads = 24;
    double sec_limit = 90.0;
    std::string out_path = "n2b_upgrade/receipts/n2b_nmin_hunt.json";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--nmin" && i + 1 < argc) nmin = std::stoi(argv[++i]);
        else if (a == "--nmax" && i + 1 < argc) nmax = std::stoi(argv[++i]);
        else if (a == "--sec" && i + 1 < argc) sec_limit = std::stod(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<uint64_t> total_evals{0};
    std::atomic<bool> found_cx{false};
    std::mutex mtx;
    std::vector<Cand> best_per_n(nmax + 1);
    std::vector<Cand> top_all;

    auto worker = [&](int tid) {
        std::mt19937_64 rng(20261225ULL + static_cast<uint64_t>(tid) * 0x9e3779b97f4a7c15ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        uint64_t levals = 0;

        while (true) {
            double el = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (el >= sec_limit) break;

            int n = nmin + static_cast<int>(rng() % (nmax - nmin + 1));
            int mode = static_cast<int>(rng() % 4);
            Graph g;
            std::string fname;
            make_seed(mode, n, rng, g, fname);
            if (!g.connected()) continue;

            int m = 0, alpha = 0;
            double LE = 0.0;
            double cur = eval_diff(g, m, alpha, LE);
            ++levals;
            Graph best_g = g;
            int bm = m, ba = alpha;
            double bLE = LE, bd = cur;

            const int steps = 1500;
            for (int st = 0; st < steps; ++st) {
                int u = static_cast<int>(rng() % n);
                int v = static_cast<int>(rng() % n);
                if (u == v) continue;
                g.toggle_edge(u, v);
                if (!g.connected()) {
                    g.toggle_edge(u, v);
                    continue;
                }
                int nm = 0, na = 0;
                double nLE = 0.0;
                double nd = eval_diff(g, nm, na, nLE);
                ++levals;
                double T = 0.4 * std::pow(0.01, static_cast<double>(st) / steps);
                if (nd < cur || u01(rng) < std::exp((cur - nd) / T)) {
                    cur = nd;
                    if (nd < bd) {
                        bd = nd; best_g = g; bm = nm; ba = na; bLE = nLE;
                    }
                } else {
                    g.toggle_edge(u, v);
                }
            }

            std::lock_guard<std::mutex> lk(mtx);
            if (bd < best_per_n[n].diff) {
                best_per_n[n] = {n, bm, ba, bLE, bd, fname + "+sa", best_g};
                if (bd < -1e-6) {
                    found_cx.store(true);
                    std::cout << "[CX! n=" << n << "] m=" << bm << " alpha=" << ba
                              << " LE=" << std::fixed << std::setprecision(8) << bLE
                              << " diff=" << bd << " (" << fname << ")\n" << std::flush;
                }
            }
            if (top_all.size() < 25 || bd < top_all.back().diff) {
                top_all.push_back({n, bm, ba, bLE, bd, fname + "+sa", best_g});
                std::sort(top_all.begin(), top_all.end(),
                          [](const Cand& a, const Cand& b) { return a.diff < b.diff; });
                if (top_all.size() > 25) top_all.pop_back();
            }
        }
        total_evals.fetch_add(levals);
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    double elapsed = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();

    auto write_adj = [](std::ostream& os, const Graph& g) {
        os << "[";
        for (int i = 0; i < g.n; ++i) {
            if (i) os << ", ";
            os << "[";
            bool first = true;
            for (int j = 0; j < g.n; ++j) {
                if (g.has_edge(i, j)) {
                    if (!first) os << ", ";
                    os << j;
                    first = false;
                }
            }
            os << "]";
        }
        os << "]";
    };

    std::ofstream ofs(out_path);
    ofs << std::setprecision(15);
    ofs << "{\n";
    ofs << "  \"nmin\": " << nmin << ", \"nmax\": " << nmax << ",\n";
    ofs << "  \"wall_sec\": " << elapsed << ", \"threads\": " << threads << ",\n";
    ofs << "  \"total_evals\": " << total_evals.load() << ",\n";
    ofs << "  \"counterexample_found\": " << (found_cx.load() ? "true" : "false") << ",\n";
    ofs << "  \"best_per_n\": [\n";
    bool f1 = true;
    for (int n = nmin; n <= nmax; ++n) {
        const auto& c = best_per_n[n];
        if (c.n == 0) continue;
        if (!f1) ofs << ",\n";
        f1 = false;
        ofs << "    {\"n\": " << c.n << ", \"m\": " << c.m << ", \"alpha\": " << c.alpha
            << ", \"LE\": " << c.LE << ", \"diff\": " << c.diff
            << ", \"family\": \"" << c.family << "\", \"adj\": ";
        write_adj(ofs, c.g);
        ofs << "}";
    }
    ofs << "\n  ]\n}\n";

    std::cout << "[NMIN HUNT DONE] wall=" << std::fixed << std::setprecision(2) << elapsed
              << "s evals=" << total_evals.load()
              << " cx_found=" << (found_cx.load() ? "YES" : "NO") << "\n";
    for (int n = nmin; n <= nmax; ++n) {
        if (best_per_n[n].n) {
            std::cout << "  n=" << std::setw(2) << n << " m=" << std::setw(3) << best_per_n[n].m
                      << " alpha=" << best_per_n[n].alpha
                      << " diff=" << std::setprecision(6) << best_per_n[n].diff
                      << " (" << best_per_n[n].family << ")\n";
        }
    }
    return 0;
}
