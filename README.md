# Unbounded and Minimal-Order Disproofs of the Laplacian and Signless Laplacian Energy–Independence Number Conjectures

- **Author**: Wangchaohong Ke (`kewangchaohong@gmail.com`)
- **Affiliation**: East China University of Science and Technology, Shanghai, China
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Repository**: https://github.com/aaddbda/laplacian-energy-counterexample-lean
- **Version**: `v2.0.0`
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621230.svg)](https://doi.org/10.5281/zenodo.25621230) (Concept DOI: `10.5281/zenodo.25621230`; `v1.0.0` Version DOI: `10.5281/zenodo.25621231`)
- **Date**: December 25, 2026

## Main Results (`v2.0.0` — 4 Lean 4.36.0 Modules, 45/45 Standard-Axiom Declarations)

We disprove Cazenave's Laplacian energy–independence number conjecture (`arXiv:2611.03879v2`, Table 1 #40),
$$\operatorname{LE}(G) = \sum_{i=1}^{n} |\mu_i - \bar{d}(G)| \ge 2(n - \alpha(G)),$$
together with its signless Laplacian analogue $\operatorname{LE}^+(G) \ge 2(n - \alpha(G))$:

| Module | Main Theorem | Result |
| :--- | :--- | :--- |
| `LaplacianEnergyN2b.lean` (`v1.0.0`) | `RouteC.cazenave_n2b_disproved` | Infinite family $G_t = K_{3t-3} -_{\mathrm{bridge}} (K_{3t} - t P_3)$ ($t \ge 5$, smallest $n = 27$, $\alpha = 3$, margin $-0.261949 \to -2/3$) |
| `LaplacianEnergyUnbounded.lean` (`v2.0.0`) | `LaplacianEnergyUnbounded.cazenave_n2b_unbounded` | **Unbounded violation**: star-bridged family $H_{k,t}$ ($k \ge 1, t \ge 7$) achieves $\operatorname{LE}(G) - 2(n - \alpha(G)) < -M$ for **every** $M \in \mathbb{R}$ |
| `LaplacianEnergyN20.lean` (`v2.0.0`) | `LaplacianEnergyN20.cazenave_n2b_disproved_n20` | **Order compression to $n = 20$**: $K_8 -_{\mathrm{bridge}} (K_{12} - 3 \cdot \mathrm{diamond})$ ($m = 80$, $\alpha = 4$, $\bar{d} = 8$, $\operatorname{LE} \approx 31.65527 < 32$, diff $-0.344726$) |
| `SignlessLaplacianEnergyN19.lean` (`v2.0.0`) | `SignlessLaplacianEnergyN19.signless_cazenave_n2b_disproved_n19` | **Signless Laplacian disproof at $n = 19$**: $K_9 -_{\mathrm{bridge}} (K_{10} - \mathrm{Petersen})$ ($m = 67$, $\alpha = 3$, $\bar{d} = 134/19$, $\operatorname{LE}^+ \le 32 - 2/19 < 32$, exact diff $-0.979946$) |

All proofs are completely floating-point free and Sturm free, with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero warnings (`[propext, Classical.choice, Quot.sound]` only).

## Reproduction

```bash
sha256sum -c SHA256SUMS.txt
lake build
lake env lean verify_axioms.lean
python3 scripts/n2b_verify.py receipts/n2b_vns_results.json
python3 scripts/n2b_verify_breakthroughs.py
cd paper && tectonic -X compile c5_n2b_disproof.tex --keep-logs
```

## License

Apache-2.0. See `LICENSE`.
