# `fmm-4x4-moduli-lean4`: Pure-Kernel Lean 4 Proofs & Certificates for the 10-Dimensional Rational Moduli Variety of `<4, 4, 4 : 48>` and 2-Adic Obstructions of `<4, 4, 4 : 47>`

**Author**: Katsutoshi Hashimoto (`Independent Researcher, Kyoto, Japan`, ORCID: `0009-0009-8292-5085`)  
**Software & Certificates DOI**: [10.5281/zenodo.24969438](https://doi.org/10.5281/zenodo.24969438)  
**Preprint DOI**: [10.5281/zenodo.24969498](https://doi.org/10.5281/zenodo.24969498)  
**Repository**: [https://github.com/ramuza0113-sketch/fmm-4x4-moduli-lean4](https://github.com/ramuza0113-sketch/fmm-4x4-moduli-lean4)

## Overview

This repository contains the pure-kernel **Lean 4 (`v4.36.0`)** formal proofs (`0 sorry`, `0 native_decide`, zero external dependencies) and standalone zero-float rational/modular certificates accompanying the paper:

> *Non-Isotropic Rational Moduli, Dyadic Sparsity Optimization, and 2-Adic Obstructions in $4 \times 4$ Fast Matrix Multiplication*

### Main Verified Results (29 Audited Lean 4 Theorems)

1. **10-Dimensional Non-Isotropic Moduli Space & Infinite Family of Non-Isotropic Rational `<4, 4, 4 : 48>` Schemes**:
   - `tangent10_all_in_jacobian_kernel_Z` & `tangent10_quotient_linearly_independent`: Certifies 10 linearly independent integer tangent vectors in $\ker(J) / (\mathcal{G}_{\mathrm{scale}} \oplus \mathfrak{pgl}_4^{\oplus 3} \cdot x_0)$.
   - `curve7_symbolic_Zt_identity`: Certifies $\sum_{\mu=1}^{48} U_\mu(t) \otimes V_{0,\mu} \otimes W_\mu(t) = (32 + 48 t + 16 t^2) T_{4,4,4}$ over $\mathbb{Z}[t]$ across all $20{,}480$ polynomial coefficients.
   - `cross_ratio_gl4_and_scale_invariant` & `curve7_cross_ratio_equals_neg_one_plus_t`: Certifies complete $\mathrm{GL}_4^3$ and scaling invariance of the $2\times 2$ dual-pairing cross-ratio and proves $\mathrm{CR}(t) = -(1+t)$, separating every $t \in \mathbb{Q}_{>0}$ into a distinct complex de Groote orbit.
   - `pole8_flattening_minor_nonsingular`: Certifies flattening rank $8$ of the $8$-triad boundary pole subtensor.
2. **Archimedean--Dyadic Height-Filtered Sparsity (`616` Nonzeros / `504` Naive Additions) & 2-Adic Valuation (`32` Poles / `32` Pure-$\mathbb{Z}$ Triads) Improvements on `<4, 4, 4 : 48>`**:
   - `sparse48_exact_mm444` & `sparse48_nnz_eq_616`: Certifies a bounded-height $\mathbb{Z}[1/2]$ rank-48 scheme with `616` nonzeros (`504` naive additions, `275` pairwise-CSE additions), improving on Dumas--Pernet--Sedoglavic (2026) (`872` / `760`, `329` pairwise-CSE additions) and AlphaEvolve/DPS (2025) (`1072` / `960`, `374` pairwise-CSE additions).
   - `dyadic48_exact_mm444`, `dyadic48_total_pole_eq_32`, & `dyadic48_thirtytwo_pure_Z_triads`: Certifies total intrinsic 2-adic pole sum `32` and `32 / 48` pure-$\mathbb{Z}$ triads (`{0: 32, 2: 16}`, max triad denominator `4`, vs `88` and `0` in DPS 2025 and `92` and `4` in DPS 2026).
3. **Unpinned $\bmod 4$ Hensel Non-Liftability & $H_{12} \cong S_3 \times C_2$ Symmetry of AlphaTensor `<4, 4, 4 : 47>`**:
   - `single_triad_mod4_taylor`, `unpinned_farkas_mod4_impossibility`, `alphatensor47_valid_mod2`, `alphatensor47_h12_invariant`, `alphatensor47_farkas_jty_zero`, & `alphatensor47_farkas_residual_eq_2_mod4`: Proves unconditionally across all $2^{2256}$ unpinned $\bmod 4$ lifts that no $\mathbb{Z}_{(2)}$-scheme reduces $\bmod 2$ to AlphaTensor's $\mathbb{F}_2$ `<4, 4, 4 : 47>` scheme.

## Quick Verification

```bash
cd lean4 && lake build && lake env lean scripts/verify_axioms.lean
cd .. && python verifier/verify_all_certificates.py
```
