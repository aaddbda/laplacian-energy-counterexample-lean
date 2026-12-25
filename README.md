# Infinite Family of Counterexamples to the Laplacian Energy–Independence Number Conjecture

- **Author**: Wangchaohong Ke (`kewangchaohong@gmail.com`)
- **Affiliation**: East China University of Science and Technology, Shanghai, China
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Repository**: https://github.com/aaddbda/laplacian-energy-counterexample-lean
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621230.svg)](https://doi.org/10.5281/zenodo.25621230) (Concept DOI: `10.5281/zenodo.25621230`; `v1.0.0` Version DOI: `10.5281/zenodo.25621231`)
- **Date**: December 25, 2026

## Main Result

We disprove Cazenave's Laplacian energy–independence number conjecture (`arXiv:2611.03879v2`, Table 1 #40),
$$\operatorname{LE}(G) = \sum_{i=1}^{n} |\mu_i - \bar{d}(G)| \ge 2(n - \alpha(G)),$$
by exhibiting an explicit infinite family of connected simple counterexamples
$G_t = K_{3t-3} -_{\mathrm{bridge}} (K_{3t} - t P_3)$ for every integer $t \ge 5$ on $n = 6t - 3$
vertices with independence number $\alpha(G_t) = 3$.

The smallest member of the family, $G_5$ ($n = 27$, $m = 162$, $\bar{d} = 12$, $\alpha = 3$),
satisfies $\operatorname{LE}(G_5) \approx 47.73805073 < 48 = 2(n - \alpha)$ (margin $-0.26194927$).
The asymptotic violation margin approaches $-2/3$ as $t \to \infty$.

## Formal Verification (Lean 4.36.0 + Mathlib v4.36.0)

`LaplacianEnergyN2b.lean` provides a complete, floating-point-free, Sturm-free formal proof with
zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero warnings:

- `RouteC.laplacianEnergy_lt_four_mul_avgDegree` — codimension-2 spectral upper bound
- `RouteC.counterexampleGraph_connected` — connectivity of $G_t$ for all $t \ge 5$
- `RouteC.counterexampleGraph_indepNumber` — $\alpha(G_t) = 3$
- `RouteC.counterexampleGraph_avgDegree_le` — $\bar{d}(G_t) \le 3t - 3$
- `RouteC.counterexampleGraph_quadForm_ge` — quadratic form lower bound on $\{x : \sum_L x = \sum_R x = 0\}$
- `RouteC.cazenave_n2b_disproved` — main theorem for all $t \ge 5$
- `RouteC.cazenave_n2b_counterexample_n27` — explicit instance $t = 5$, $n = 27$

## Reproduction

```bash
# Integrity check
sha256sum -c SHA256SUMS.txt

# Lean 4 build & axiom audit
lake build
lake env lean verify_axioms.lean

# High-precision mpmath verification
python3 scripts/n2b_verify.py receipts/n2b_vns_results.json

# Compile preprint PDF
cd paper && tectonic -X compile c5_n2b_disproof.tex --keep-logs
```

## License

Apache-2.0. See `LICENSE`.
