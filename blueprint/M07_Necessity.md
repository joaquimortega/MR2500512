# M07 — Theorem B, necessity
File `BernsteinAlgebra/Necessity.lean`. Depends on: M02, M06; vendored `OrtegaCerdaSeip/Products/Blaschke.lean`. Paper: p. 8, §3.1.

## Statements
```lean
variable {Λ : Set ℂ}

/-- **Jensen's inequality** in a disc: if `f` is entire, `f(a) = 1`, `|f| ≤ K` on the closed disc
`D(a, r)` and `f` vanishes on the finite set `s`, then `∑_{w ∈ s} log (r / |a - w|) ≤ log K`.
(The zeros outside the disc contribute negative terms.) -/
theorem sum_log_le_of_jensen {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : f a = 1) {r K : ℝ}
    (hr : 0 < r) (hK : ∀ z ∈ closedBall a r, ‖f z‖ ≤ K) {s : Finset ℂ}
    (hs : ∀ w ∈ s, f w = 0) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) ≤ Real.log K

/-- Necessity of condition (i). -/
theorem HasPeakFunctions.conditionI (h : HasPeakFunctions Λ) : ConditionI Λ

/-- Peak functions for `-Λ`: the functions `f_λ(-z)`. -/
theorem HasPeakFunctions.neg (h : HasPeakFunctions Λ) : HasPeakFunctions (-Λ)

/-- **Jensen's inequality in the upper half-plane** for the function `f_λ(z) e^{i C z}` (p. 8):
`∑_{λ' ≠ λ, Im λ' > 0} log |(λ - λ') / (λ - conj λ')|⁻¹ ≤ K (Im λ + 1)` for `λ ∈ Λ ∩ ℍ`. -/
theorem HasPeakFunctions.exists_sum_neg_log_pseudoHyp_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 0 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 0 < w.im) →
      ∑ w ∈ s, -Real.log (OCS.pseudoHyp a w) ≤ K * (a.im + 1)

/-- `Λ ∩ ℍ` is a Blaschke sequence (p. 8). -/
theorem HasPeakFunctions.isBlaschkeSeq_upper (h : HasPeakFunctions Λ) :
    OCS.IsBlaschkeSeq (Λ ∩ {z : ℂ | 0 < z.im})

/-- Jensen's inequality in the upper half-plane, after the
estimate `1 - t ≤ log (1 / t)`: for `λ ∈ Λ`, `Im λ > 1`,
`∑_{λ' ≠ λ, Im λ' > 1} Im λ' / |λ - conj λ'|² ≤ K`, with `K` independent of `λ`. -/
theorem HasPeakFunctions.exists_sum_im_div_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 1 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 1 < w.im) → ∑ w ∈ s, w.im / ‖a - conj w‖ ^ 2 ≤ K

/-- Necessity of condition (ii) for the points in the upper half-plane. -/
theorem HasPeakFunctions.exists_sum_upper_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, ∀ s : Finset ℂ, (∀ w ∈ s, w ∈ Λ ∧ 1 < w.im) →
      ∑ w ∈ s, w.im / ‖(x : ℂ) - w‖ ^ 2 ≤ K

/-- Necessity of condition (ii). -/
theorem HasPeakFunctions.conditionII (h : HasPeakFunctions Λ) : ConditionII Λ
```

## Proofs
**`sum_log_le_of_jensen`.** Either from Jensen's formula (`MeromorphicOn.circleAverage_log_norm`, Mathlib `Analysis/Complex/JensenFormula`; Tau Ceti has more forms in `Analysis/Complex/JensenFormula` and `Radial/Jensen`): the average of `log|f|` on the circle is
`log|f(a)| + ∑_w ord_w(f) log(r/|a - w|)`, it is `≤ log K`, and the terms are `≥ 0`. Or directly: `g = f / ∏_{w ∈ s} b_w` with `b_w(z) = r(z - w)/(r² - conj(w - a)(z - a))` is holomorphic, `|b_w| = 1` on the circle, so
`|g(a)| ≤ K` by the maximum principle, and `|b_w(a)| = |a - w|/r`. The points of `s` with `|a - w| = r` contribute `log 1 = 0` and can be dropped first. Note `w ≠ a` since `f(a) = 1`.

**`conditionI`.** Let `A, B, C, f_λ` be as in (c), `r = |Im λ| + 1`. On `closedBall λ r`, `|Im z| ≤ 2|Im λ| + 1`, so `log|f_λ| ≤ log A + B|Im λ| + C(2|Im λ| + 1)`. `Λ` is discrete by `lemma1_i`. By `integratedCountingFun_eq_sum` and Jensen's
inequality `N(λ, r) ≤ log A + B|Im λ| + 2C|Im λ| + C + log r ≤ (|log A| + B + 2C + 1) r`.

**`neg`.** `f_λ(-z)` is a peak function of `-Λ` at `-λ`, with the same constants (or Theorem A and `IsInterpolation.neg`).

**`exists_sum_neg_log_pseudoHyp_le`.** Let `Im λ > 0` and `g(z) = f_λ(z) e^{iCz}`. For `Im z > 0`: `|g(z)| ≤ A e^{B Im λ} =: M`. `|g(λ)| = e^{-C Im λ}` and `g = 0` on `s`. Divide by the finite Blaschke product (`OCS.norm_le_mul_norm_finBlaschke`,
`norm_finBlaschke`): `e^{-C Im λ} ≤ M ∏_{w ∈ s} ρ(λ, w)`, `ρ = OCS.pseudoHyp`. This is the inequality that the paper takes from Jensen's formula in the half-plane. So `∑ log(1/ρ(λ, w)) ≤ log A + (B + C) Im λ`.
The paper writes this as an equality with the measure `Δ log|g|`; in general only `≤` holds (`f = 1`, `λ = 2i`: `log|g(λ)| = -2C`, and the boundary values of `log|g|` are `0`).

**`isBlaschkeSeq_upper`.** If the set is empty it is trivial. Otherwise fix `a` in it. By the previous lemma and `1 - t ≤ log(1/t)`, `t = ρ²`, the sums `∑_{w ∈ s} 4 Im a Im w/|a - conj w|²` are bounded. If `|w| ≥ |a|`,
`|a - conj w| ≤ 2|w|`, so `Im w/|w|² ≤ 4 Im w/|a - conj w|²`; only finitely many `w` have `|w| < |a|` (`lemma1_i`, `isDiscreteSeq`).

**`exists_sum_im_div_le`.** Let `Im λ > 1`.
With `t = ρ²`, `1 - t ≤ log(1/t)` and `1 - ρ² = 4 Im λ Im w/|λ - conj w|²` (`one_sub_pseudoHyp_sq`): `4 Im λ ∑ Im w/|λ - conj w|² ≤ 2 (log A + (B + C) Im λ)`. Divide by `4 Im λ > 4`: the sum is `≤ (|log A| + B + C)/2`.
*The paper takes the supremum over all `λ ∈ Λ ∩ ℍ`; this is not justified, because `(Im λ + 1)/Im λ` is not bounded when `Im λ → 0`. Only `Im λ > 1` is needed.*

**`exists_sum_upper_le`.** Let `K` be the constant above. If no point of `Λ` has `Im > 1` the sums are empty. Otherwise let `a` be a point of `Λ ∩ {Im z > 1}` closest to `x` (it exists: `Λ` is discrete). For `w ∈ s`:
`|a - conj w| ≤ |a - x| + |x - conj w| = |a - x| + |x - w| ≤ 2|x - w|`, so `Im w/|x - w|² ≤ 4 Im w/|a - conj w|²` (the paper has `2` instead of `4`). The term `w = a`, not included in the previous estimate, is `Im a/|x - a|² ≤ 1/Im a ≤ 1`.
Total: `4K + 1`.

**`conditionII`.** Apply the previous lemma to `Λ` and to `-Λ` (peak functions `f_λ(-z)`), and pass from finite sums to the `ℝ≥0∞`-valued sum (`ENNReal.tsum_le_of_sum_range_le`/`ENNReal.tsum_eq_iSup_sum`), splitting `|Im w| > 1` in `Im w > 1` and `Im w < -1`.

## Implementation notes
* `sum_log_le_of_jensen`: the direct route, removing one zero at a time (private `norm_mul_prod_div_le`, `dslope` and the maximum principle).
  The points of `s` on the circle need not be dropped first, and the hypothesis `‖a - w‖ ≤ r` of the statement above was removed
  (a zero outside the disc only contributes a negative term).
* `Necessity.lean` does not import `TheoremA.lean` (M03); `lemma1_i` comes from M02.
* The estimate `4 Im λ ∑ Im w / |λ - conj w|² ≤ 2 K (Im λ + 1)` is the private `exists_sum_im_mul_div_le`, used by both `isBlaschkeSeq_upper`
  and `exists_sum_im_div_le`.
* `isBlaschkeSeq_upper`: one first shows that `∑ Im w / (1 + |w|²)` converges, via `|a - conj w|² ≤ 2 (1 + |a|²)(1 + |w|²)`;
  discreteness is only used for the finitely many `w` with `|w| < 1`.
* `exists_sum_upper_le`: the point `a` closest to `x` is taken in the finite set `s`, not in `Λ`; discreteness is not needed.
