#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

// Fast symmetric tridiagonalization (Householder, Golub-Van Loan / tred2 without vectors)
// followed by implicit QL with Wilkinson shift (tql1). Only uses std::fabs.
template <int MAXN>
static void sym_eigvals(int n, const double A_in[MAXN][MAXN], double d[MAXN]) {
    double a[MAXN][MAXN];
    double e[MAXN];
    for (int i = 0; i < n; ++i) {
        d[i] = 0.0;
        e[i] = 0.0;
        for (int j = 0; j < n; ++j) a[i][j] = A_in[i][j];
    }

    // Householder reduction to tridiagonal form
    for (int i = n - 1; i > 0; --i) {
        int l = i - 1;
        double h = 0.0;
        double scale = 0.0;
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
                    for (int k = 0; k <= j; ++k) {
                        a[j][k] -= (f * e[k] + g * a[i][k]);
                    }
                }
            }
        } else {
            e[i] = a[i][l];
        }
        d[i] = h;
    }
    e[0] = 0.0;
    for (int i = 0; i < n; ++i) d[i] = a[i][i];

    // Shift e[i] left so e[0..n-2] are subdiagonal elements
    for (int i = 1; i < n; ++i) e[i - 1] = e[i];
    e[n - 1] = 0.0;

    // tql1
    for (int l = 0; l < n; ++l) {
        int iter = 0;
        int m;
        do {
            for (m = l; m < n - 1; ++m) {
                double dd = std::fabs(d[m]) + std::fabs(d[m + 1]);
                if (std::fabs(e[m]) + dd == dd) break;
            }
            if (m != l) {
                if (iter++ >= 60) break;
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

    // Sort descending
    std::sort(d, d + n, std::greater<double>());
}

// Parse graph6 format for n <= 62
static bool parse_g6(const char* s, int& n, uint16_t adj[16], int& m_edges) {
    if (!s || !*s) return false;
    int pos = 0;
    unsigned char c0 = static_cast<unsigned char>(s[pos++]);
    if (c0 < 63 || c0 > 125) return false;
    n = c0 - 63;
    if (n > 16) return false;
    for (int i = 0; i < n; ++i) adj[i] = 0;
    m_edges = 0;
    int bit_idx = 0;
    int cur = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit_idx == 0) {
                unsigned char ch = static_cast<unsigned char>(s[pos++]);
                if (ch < 63 || ch > 126) return false;
                cur = ch - 63;
                bit_idx = 6;
            }
            --bit_idx;
            if ((cur >> bit_idx) & 1) {
                adj[i] |= static_cast<uint16_t>(1U << j);
                adj[j] |= static_cast<uint16_t>(1U << i);
                ++m_edges;
            }
        }
    }
    return true;
}

// Exact maximum independent set via bitmask branch-and-bound
static int best_alpha;
static uint16_t best_mis;
static void mis_bb(uint16_t cand, uint16_t cur_set, int cur_sz, const uint16_t adj[16]) {
    if (cand == 0) {
        if (cur_sz > best_alpha) {
            best_alpha = cur_sz;
            best_mis = cur_set;
        }
        return;
    }
    int rem = __builtin_popcount(cand);
    if (cur_sz + rem <= best_alpha) return;

    // Pick vertex with highest degree in cand for fast pruning
    int best_v = -1;
    int best_deg = -1;
    uint16_t tmp = cand;
    while (tmp) {
        int v = __builtin_ctz(tmp);
        tmp &= static_cast<uint16_t>(tmp - 1);
        int dg = __builtin_popcount(cand & adj[v]);
        if (dg > best_deg) {
            best_deg = dg;
            best_v = v;
        }
    }
    // Branch 1: include best_v
    uint16_t vb = static_cast<uint16_t>(1U << best_v);
    mis_bb(static_cast<uint16_t>(cand & ~(vb | adj[best_v])),
           static_cast<uint16_t>(cur_set | vb), cur_sz + 1, adj);
    // Branch 2: exclude best_v (only if best_deg > 0; deg 0 vertex is always optimal to include)
    if (best_deg > 0) {
        mis_bb(static_cast<uint16_t>(cand & ~vb), cur_set, cur_sz, adj);
    }
}

struct TopEntry {
    double diff;
    double LE;
    int m;
    int alpha;
    int tau;
    int k_star;
    int k_ge;
    std::string g6;
};

int main(int argc, char** argv) {
    int top_k = 30;
    std::string out_json = "";
    bool test_eig_mode = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--top" && i + 1 < argc) top_k = std::stoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_json = argv[++i];
        else if (a == "--test-eig") test_eig_mode = true;
    }

    if (test_eig_mode) {
        // Read graph6 lines from stdin and output eigenvalues for cross-check
        char buf[128];
        while (std::fgets(buf, sizeof(buf), stdin)) {
            size_t len = std::strlen(buf);
            while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
            if (len == 0) continue;
            int n = 0, m = 0;
            uint16_t adj[16];
            if (!parse_g6(buf, n, adj, m)) continue;
            double L[16][16] = {};
            for (int i = 0; i < n; ++i) {
                L[i][i] = static_cast<double>(__builtin_popcount(adj[i]));
                for (int j = 0; j < n; ++j) {
                    if (i != j && ((adj[i] >> j) & 1U)) L[i][j] = -1.0;
                }
            }
            double ev[16];
            sym_eigvals<16>(n, L, ev);
            std::cout << std::setprecision(15);
            for (int i = 0; i < n; ++i) {
                if (i) std::cout << " ";
                std::cout << ev[i];
            }
            std::cout << "\n";
        }
        return 0;
    }

    uint64_t count = 0;
    uint64_t viol_count = 0;
    uint64_t tight_005 = 0;
    uint64_t tight_020 = 0;
    uint64_t s_tau_viol = 0;
    uint64_t s_taum1_viol = 0;
    uint64_t s_taup1_viol = 0;
    uint64_t tr_u_viol = 0;
    double min_diff = 1e100;
    double min_s_tau_gap = 1e100;
    double min_s_taum1_gap = 1e100;
    double min_s_taup1_gap = 1e100;
    double min_tr_u_gap = 1e100;
    int hist_kstar_minus_tau[33] = {}; // offset +16
    int hist_kge_minus_tau[33] = {};   // offset +16

    std::vector<TopEntry> top;
    top.reserve(top_k + 1);
    double worst_top = 1e100;

    char buf[128];
    while (std::fgets(buf, sizeof(buf), stdin)) {
        size_t len = std::strlen(buf);
        while (len > 0 && (buf[len - 1] == '\n' || buf[len - 1] == '\r')) buf[--len] = '\0';
        if (len == 0) continue;

        int n = 0, m = 0;
        uint16_t adj[16];
        if (!parse_g6(buf, n, adj, m)) continue;
        ++count;

        double L[16][16] = {};
        int deg[16];
        for (int i = 0; i < n; ++i) {
            deg[i] = __builtin_popcount(adj[i]);
            L[i][i] = static_cast<double>(deg[i]);
            for (int j = 0; j < n; ++j) {
                if (i != j && ((adj[i] >> j) & 1U)) L[i][j] = -1.0;
            }
        }
        double ev[16];
        sym_eigvals<16>(n, L, ev);

        double dbar = static_cast<double>(2 * m) / static_cast<double>(n);
        double LE = 0.0;
        int k_star = 0, k_ge = 0;
        for (int i = 0; i < n; ++i) {
            double x = ev[i] - dbar;
            LE += std::fabs(x);
            if (x > 1e-9) ++k_star;
            if (x >= -1e-9) ++k_ge;
        }

        // Exact alpha(G)
        best_alpha = 0;
        best_mis = 0;
        uint16_t full = static_cast<uint16_t>((1U << n) - 1U);
        mis_bb(full, 0, 0, adj);
        int alpha = best_alpha;
        int tau = n - alpha;
        double diff = LE - 2.0 * static_cast<double>(tau);

        if (diff < min_diff) min_diff = diff;
        if (diff < -1e-6) ++viol_count;
        if (diff <= 0.05) ++tight_005;
        if (diff <= 0.20) ++tight_020;

        int o1 = std::max(0, std::min(32, k_star - tau + 16));
        int o2 = std::max(0, std::min(32, k_ge - tau + 16));
        hist_kstar_minus_tau[o1]++;
        hist_kge_minus_tau[o2]++;

        // Ky Fan partial sums S_k - k*dbar - tau
        double pref = 0.0;
        for (int k = 1; k <= n; ++k) {
            pref += ev[k - 1] - dbar;
            double gap = pref - static_cast<double>(tau);
            if (k == tau) {
                if (gap < min_s_tau_gap) min_s_tau_gap = gap;
                if (gap < -1e-6) ++s_tau_viol;
            } else if (k == tau - 1) {
                if (gap < min_s_taum1_gap) min_s_taum1_gap = gap;
                if (gap < -1e-6) ++s_taum1_viol;
            } else if (k == tau + 1) {
                if (gap < min_s_taup1_gap) min_s_taup1_gap = gap;
                if (gap < -1e-6) ++s_taup1_viol;
            }
        }

        // tr(L[V \ I]) - tau * dbar - tau = sum_{v not in I} deg(v) - tau * (dbar + 1)
        // Since I is independent, sum_{v in I} deg(v) = edges between I and U,
        // so tr(L[U]) = 2m - sum_{v in I} deg(v).
        int deg_I = 0;
        uint16_t im = best_mis;
        while (im) {
            int v = __builtin_ctz(im);
            im &= static_cast<uint16_t>(im - 1);
            deg_I += deg[v];
        }
        double tr_u = static_cast<double>(2 * m - deg_I);
        double tr_u_gap = (tr_u - tau * dbar) - tau;
        if (tr_u_gap < min_tr_u_gap) min_tr_u_gap = tr_u_gap;
        if (tr_u_gap < -1e-6) ++tr_u_viol;

        if (static_cast<int>(top.size()) < top_k || diff < worst_top) {
            top.push_back({diff, LE, m, alpha, tau, k_star, k_ge, std::string(buf)});
            std::sort(top.begin(), top.end(), [](const TopEntry& a, const TopEntry& b) {
                return a.diff < b.diff;
            });
            if (static_cast<int>(top.size()) > top_k) top.pop_back();
            worst_top = top.back().diff;
        }
    }

    std::ostream* os = &std::cout;
    std::ofstream fout;
    if (!out_json.empty()) {
        fout.open(out_json);
        os = &fout;
    }
    *os << std::setprecision(15);
    *os << "{\n";
    *os << "  \"count\": " << count << ",\n";
    *os << "  \"viol_count\": " << viol_count << ",\n";
    *os << "  \"tight_005\": " << tight_005 << ",\n";
    *os << "  \"tight_020\": " << tight_020 << ",\n";
    *os << "  \"min_diff\": " << min_diff << ",\n";
    *os << "  \"min_s_tau_gap\": " << min_s_tau_gap << ",\n";
    *os << "  \"s_tau_viol\": " << s_tau_viol << ",\n";
    *os << "  \"min_s_taum1_gap\": " << min_s_taum1_gap << ",\n";
    *os << "  \"s_taum1_viol\": " << s_taum1_viol << ",\n";
    *os << "  \"min_s_taup1_gap\": " << min_s_taup1_gap << ",\n";
    *os << "  \"s_taup1_viol\": " << s_taup1_viol << ",\n";
    *os << "  \"min_tr_u_gap\": " << min_tr_u_gap << ",\n";
    *os << "  \"tr_u_viol\": " << tr_u_viol << ",\n";
    *os << "  \"hist_kstar_minus_tau\": [";
    for (int i = 0; i < 33; ++i) {
        if (i) *os << ",";
        *os << hist_kstar_minus_tau[i];
    }
    *os << "],\n";
    *os << "  \"hist_kge_minus_tau\": [";
    for (int i = 0; i < 33; ++i) {
        if (i) *os << ",";
        *os << hist_kge_minus_tau[i];
    }
    *os << "],\n";
    *os << "  \"top\": [\n";
    for (size_t i = 0; i < top.size(); ++i) {
        const auto& e = top[i];
        *os << "    {\"diff\": " << e.diff
            << ", \"LE\": " << e.LE
            << ", \"m\": " << e.m
            << ", \"alpha\": " << e.alpha
            << ", \"tau\": " << e.tau
            << ", \"k_star\": " << e.k_star
            << ", \"k_ge\": " << e.k_ge
            << ", \"g6\": \"";
        for (char c : e.g6) {
            if (c == '\\' || c == '"') *os << '\\';
            *os << c;
        }
        *os << "\"}" << (i + 1 < top.size() ? "," : "") << "\n";
    }
    *os << "  ]\n";
    *os << "}\n";
    return 0;
}
