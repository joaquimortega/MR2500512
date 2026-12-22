# M12 — The example `{2^k (n + i)}`
File `BernsteinAlgebra/Example.lean`. Depends on: M08, M11. Paper: p. 4.

## Statements
```lean
/-- The sequence `{2^k (n + i)}` is discrete. -/
theorem isDiscreteSeq_dyadicExample : IsDiscreteSeq dyadicExample

/-- The sequence `{2^k (n + i)}` satisfies condition (i) of Theorem B. -/
theorem conditionI_dyadicExample : ConditionI dyadicExample

/-- The sequence `{2^k (n + i)}` satisfies condition (ii) of Theorem B. -/
theorem conditionII_dyadicExample : ConditionII dyadicExample

/-- The example is an interpolation sequence for `𝓑` (p. 4). -/
theorem isInterpolation_dyadicExample : IsInterpolation dyadicExample

/-- `∑_{λ ∈ Λ ∩ D} |Im λ| ≃ r log r` for the discs `D` of radius `r ≥ r₀` centred on the real line
(p. 4). -/
theorem sum_abs_im_dyadicExample :
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < r₀ ∧ ∀ x r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (c * (r * Real.log r)) ≤
          ∑' w : ↥(dyadicExample ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ∧
        ∑' w : ↥(dyadicExample ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ≤
          ENNReal.ofReal (C * (r * Real.log r))

/-- The two-sided Carleson condition fails for the example (p. 4). -/
theorem not_isTwoSidedCarleson_dyadicExample : ¬ IsTwoSidedCarleson dyadicExample

/-- The example is not interpolating for any Bernstein space `B_σ` (p. 4). -/
theorem not_isBernsteinInterpolating_dyadicExample {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsBernsteinInterpolating σ dyadicExample

/-- There are interpolation sequences for `𝓑` that are not interpolating for any `B_σ` (p. 4). -/
theorem exists_isInterpolation_not_isBernsteinInterpolating :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ∀ σ : ℝ, 0 < σ → ¬ IsBernsteinInterpolating σ Λ
```

## Proofs
Points: `λ = 2^k(n + i)`, `k ∈ ℕ`, `n ∈ ℤ`; `Im λ = 2^k`, so `(k, n)` is determined by `λ`.

**Distances.** Let `λ` be in the row `k` and `μ ≠ λ` in the row `j`. If `j = k`, `|λ - μ| ≥ 2^k`. If `j ≠ k`, `|λ - μ| ≥ |2^k - 2^j| ≥ 2^{k-1}`. So `|λ - μ| ≥ 2^k/2`.

**Counting.** The row `j` has at most `2ρ/2^j + 1` points with `|Re μ - x| ≤ ρ`.

**`isDiscreteSeq`.** `|λ| ≤ r` forces `2^k ≤ r` and `|n| ≤ r`.

**`conditionI`.** `r = |Im λ| + 1 = 2^k + 1 ≤ 2^{k+1}`. In `N(λ, r) = ∑ log(r/|λ - μ|) + log r` each term is `≤ log 4`. If `|λ - μ| ≤ r` then `2^j ≤ 2^k + r ≤ 3 · 2^k`, so `j ≤ k + 1`; the number of points is at most
`∑_{j ≤ k+1} (4 · 2^k/2^j + 1) ≤ 8 · 2^k + k + 2 ≤ 11 · 2^k`. So `N(λ, r) ≤ 11 log 4 · 2^k + log r ≤ 17 r`.

**`conditionII`.** Only the rows `k ≥ 1` count (`Im λ > 1`). `∑_n 2^k/((2^k n - x)² + 4^k) = 2^{-k} ∑_n 1/((n - x/2^k)² + 1)`. For `y ∈ ℝ`, `n₀ = ⌊y⌋`: `(n - n₀)² + 1 ≤ 2(n - y)² + 3 ≤ 3((n - y)² + 1)`, so the inner sum is `≤ S := 3∑_n 1/(n² + 1) < ∞`.
The total is `≤ S`. The sum over the subset of `ℂ` is at most the sum over `(k, n)` by surjectivity of the parametrization.

**`isInterpolation`.** Theorem B.

**`sum_abs_im_dyadicExample`.** Let `r ≥ r₀ = 4`, `x ∈ ℝ`.
*Upper bound.* `λ ∈ D(x, r)` forces `2^k < r` and `|2^k n - x| < r`; the row `k` has at most `2r/2^k + 1 ≤ 3r/2^k` points, which contribute `≤ 3r`. There are at most `log₂ r + 1 ≤ 2 log₂ r` rows. So the sum is `≤ (6/log 2) r log r`.
*Lower bound.* If `2^k ≤ r/2` and `|2^k n - x| < r/2` then `|λ - x| < r`. The number of such `n` is `≥ r/2^k - 1 ≥ r/(2 · 2^k)`; so the row contributes `≥ r/2`. The number of rows with `2^k ≤ r/2` is `≥ log₂(r/2) ≥ ½ log₂ r` for `r ≥ 4`.
So the sum is `≥ (1/(4 log 2)) r log r`.

**`not_isTwoSidedCarleson`.** Otherwise the sum is `≤ C r`. With the lower bound, `c log r ≤ C` for all `r ≥ r₀`: false.

**`not_isBernsteinInterpolating`.** An interpolating sequence for `B_σ` satisfies the two-sided Carleson condition (`isBernsteinInterpolating_iff`, `isTwoSidedCarleson_iff`, `OCS.theorem1_necessity_separated_carleson`).

## Implementation notes
The written proofs are followed, with other explicit constants. Condition (i): at most `10 · 2^k` points, and `C = 10 log 4 + 1`
(instead of `11 · 2^k` and `17`). Condition (ii): the sum runs over all rows `k ≥ 0` (not only `k ≥ 1`), each bounded by
`S · 2^{-k}`, so the total is `2 S`.
The bound for the number of points is the private `card_le_of_norm_sub_le`; the two bounds of `sum_abs_im_dyadicExample` are the private
`le_tsum_indicator_ball` and `tsum_indicator_ball_le`.
