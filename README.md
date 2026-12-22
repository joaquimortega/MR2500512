# Formalization of Massaneda–Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra* (2009)

A Lean 4 / Mathlib formalization of

> X. Massaneda, J. Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra*, Amer. Math. Soc. Transl. (2) **226** (2009), 75–84. MR2500512.

Page numbers are those of the author's version (10 pages). The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

The Bernstein algebra `𝓑` is the algebra of the entire functions `f` with `log |f(z)| ≤ A + B |Im z|`, that is, of the entire functions of exponential type that are bounded on
the real line. A discrete sequence `Λ` is an interpolation sequence for `𝓑` if every sequence of values with `|v_λ| ≤ M e^{C |Im λ|}` is the restriction to `Λ` of a function of `𝓑`.
The paper describes these sequences, in analytic and in geometric terms.

| Paper | Lean (namespace `BernsteinAlgebra`) |
|---|---|
| **Theorem A**: interpolation ⇔ free interpolation ⇔ peak functions ⇔ generating function `F ∈ 𝓑` with `\|F'(λ)\| ≥ ε e^{-C\|Im λ\|}` | `theoremA` |
| **Theorem B**: interpolation ⇔ `N_Λ(λ, \|Im λ\| + 1) ≤ C (\|Im λ\| + 1)` and `sup_x ∑_{\|Im λ\| > 1} \|Im λ\| / \|x - λ\|² < ∞` | `theoremB` |
| **Theorem 2**: a weakly separated union of two interpolation sequences is an interpolation sequence | `theorem2` |
| **Lemma 1**: weak separation and its consequence | `lemma1_i`, `lemma1_ii` |
| **Lemmas 3 and 4**, in corrected form; Lemma 3 fails as printed | `lemma3`, `lemma3_two_constants`, `lemma4`, `lemma3_printed_false`, `lemma3_printed_sign_false` |
| Stability of the interpolation (p. 2) | `stable_interpolation` |
| Facts on `𝓑` (pp. 1–3): `𝓑 = ⋃ B_σ`, exponential type, no nonconstant polynomials, free interpolation | `memB_iff_exists_memBernsteinSpace`, `memB_iff_exponentialType`, `not_memB_polynomial`, `isFreeInterpolation_iff` |
| **Example** `{2^k (n + i)}` (p. 4): interpolating for `𝓑`, but not for any Bernstein space `B_σ` | `isInterpolation_dyadicExample`, `sum_abs_im_dyadicExample`, `not_isTwoSidedCarleson_dyadicExample`, `not_isBernsteinInterpolating_dyadicExample`, `exists_isInterpolation_not_isBernsteinInterpolating` |
| The theorem of [OS99], as quoted on pp. 2–3, fails with the printed distance | `quoted_theorem_printed_false` |

All definitions used in these statements are in [`BernsteinAlgebra/Defs.lean`](BernsteinAlgebra/Defs.lean).

**No hypotheses from the literature.** Theorem B uses two deep results of J. Ortega-Cerdà and K. Seip, *Multipliers for entire functions and an interpolation problem of
Beurling* (J. Funct. Anal. 162 (1999)), [OS99]: the description of the interpolating sequences for `B_σ` and the existence of multipliers. They were formalized before
(MR1682065); the files needed are copied in `OrtegaCerdaSeip/`, adapted to this version of Lean ([`VENDORED.md`](OrtegaCerdaSeip/VENDORED.md)).

**Not formalized**: facts of the introduction that no proof uses. They are listed in section 5 of [`NOTEBOOK.md`](NOTEBOOK.md).

## What the formalization found

Theorems A, B and 2 are correct as stated. [`NOTEBOOK.md`](NOTEBOOK.md) has 13 entries on errors and gaps; the main ones:

- **Lemma 3** (1): the bound (ii) is false as printed, for two reasons: `d(z₀, Λ)` must be replaced by `min(1, d(z₀, Λ))`, and the same constant cannot be in the two exponents.
- **Proof of Lemma 3** (2): the reduction to `z₀ = 0` hides a dependence on `Im z₀`. Lemma 4 is needed with explicit constants.
- **Necessity of (ii)** (3): the argument works only for the points with `Im λ > 1`, and this is enough.
- **Quotation of [OS99]** (4): with the distance printed in the paper the quoted theorem is false.
- **Lower bound of the Blaschke product** (6): it is only asserted; a proof from (i) and (ii) is given.

A corrected version of the paper is [`fixed/bernstein_algebra_fixed.pdf`](fixed/bernstein_algebra_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 21 theorems are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`BernsteinAlgebraChallenge.lean`](BernsteinAlgebraChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The library (@LOC@ lines, 14 files, and 16 900 lines of vendored files) builds without warnings with the Mathlib standard linter set;
see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library `AnalysisToolkit` `v0.2.0` (private repository
`joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build BernsteinAlgebra
```

## Repository

| Path | Content |
|---|---|
| `BernsteinAlgebra/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `OrtegaCerdaSeip/` | files copied from the formalization of [OS99] |
| `BernsteinAlgebraChallenge.lean`, `BernsteinAlgebraSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
