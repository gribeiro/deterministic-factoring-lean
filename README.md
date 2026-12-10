# Deterministic Integer Factorization via Quadratic-Image Sieving & Covering-Code Batching

Repository: [https://github.com/gribeiro/deterministic-factoring-lean](https://github.com/gribeiro/deterministic-factoring-lean)

This repository contains the LaTeX manuscript, compiled PDF, and Lean 4 (`v4.35.0` + Mathlib) formalization of the core algebraic, number-theoretic, combinatorial, character-theoretic, and real-analytic lemmas behind our sharpened deterministic $N^{1/5}$ integer factorization bounds.

## Contents

- `paper/DeterministicFactoringPaper.tex` & `paper/DeterministicFactoringPaper.pdf` — Complete manuscript:
  - **Theorem 1:** Unconditional deterministic factorization of all $N \ge 2$ in bit complexity $N^{1/5}\exp\bigl(-(\frac{\ln(4/3)}{25} + o(1))\frac{\ln N}{\ln\ln N}\bigr)$ (strictly doubling Stănică's Nov 2026 secondary constant $\frac{\ln(4/3)}{50}$).
  - **Theorem 2:** Binary covering-code batching for ordinary/balanced factors in $N^{1/5}\exp\bigl(-(\frac{2\ln(1+2^{-3/2})}{25} + o(1))\frac{\ln N}{\ln\ln N}\bigr)$ ($> 4.2\times$ Stănică's constant) and $O(N^{1/6})$ divisor detection for semiprime inputs in balanced lower-half bands up to relative width $N^{-1/18}\exp(\kappa \ln N / \ln\ln N)$ for $\kappa < \frac{1}{9}\ln(1+2^{-3/2})$.
  - **Theorem 3:** Exact tightness of the one-translation union-mask bound $\prod u_i$ and boundary optimality over intermediate local mask densities $\rho \in [1/2, 3/4]$.
- `lean/FactoringCore.lean` — Machine-checked proofs of automatic semiprime reduction, Abelian $\operatorname{lcm}$-order combination, coprime-wheel projected order, Fermat trace congruence, quadratic-image expansion mod $m^2 l$, exact-$d$ CRT class multiplicity, slab trace width / $a \neq 0$ threshold, translated integer-start representation, and uniqueness of the matching baby index for a represented exact trace.
- `lean/MaskOptimality.lean` — Machine-checked proofs of the quadratic character shift sum, one-translation union-mask lower bound, Gibbs entropy tradeoff, intermediate mask-density boundary optimality, sharp constant comparisons, and balanced-band exponent gaps.
- `lean/AuditAxioms.lean` — `#print axioms` audit across all 21 main declarations confirming zero `sorryAx` and zero custom axioms.

The Lean audit covers the listed lemmas, translated-start representation, and constant/exponent comparisons. For a represented exact trace, Lean proves that the matching baby index is unique and the associated prime divisor is an integer root of the reconstructed quadratic. The manuscript supplies the sum over lattice normals, end-to-end collision algorithm, band-specific wheel construction, and bit-complexity proofs. The band decision may recover a factor internally.

## Building & Verifying in Lean 4

With Lean 4 (`v4.35.0`) and `lake` installed:

```bash
lake exe cache get
lake build
lake env lean lean/AuditAxioms.lean
```
