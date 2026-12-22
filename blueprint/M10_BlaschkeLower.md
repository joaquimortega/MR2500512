# M10 — Lower bound of the Blaschke product
File `BernsteinAlgebra/BlaschkeLower.lean`. Depends on: M06, M09 (`ConditionII.isBlaschkeSeq`); vendored `Products/Blaschke`. Paper: p. 9 ("the hypotheses imply that there exists `C > 0` such that `|B(z)| ≥ ε e^{-C|Im z|}`, `z ∈ ∂D_λ`"; the proof is not given).

## Statements
```lean
variable {Λ : Set ℂ}

/-- Points far from `λ`: condition (ii) bounds
`∑ Im λ' / |λ - λ'|²` over `|λ - λ'| > (Im λ + 1) / 2`. -/
theorem ConditionII.exists_sum_far_le (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ (a.im + 1) / 2 < ‖a - w‖) → ∑ w ∈ s, w.im / ‖a - w‖ ^ 2 ≤ K

/-- **Lower bound of `B`** (p. 9): for `λ ∈ Λ` and `z` with `|z - λ| ≤ 1/2` and
`|λ - λ'| ≤ 2 |z - λ'|` for the other points of `Λ`, `|B(z)| ≥ |z - λ| e^{-K Im λ}`. -/
theorem exists_norm_blaschkeProd_ge (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hi : ConditionI Λ) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, ∀ z : ℂ, ‖z - a‖ ≤ 1 / 2 →
      (∀ w ∈ Λ, w ≠ a → ‖a - w‖ ≤ 2 * ‖z - w‖) →
      ‖z - a‖ * Real.exp (-K * a.im) ≤ ‖OCS.blaschkeProd Λ z‖
```

## Proofs
Notation: `λ = a ∈ Λ`, `r = Im a + 1 ≤ 2 Im a`.

**`exists_sum_far_le`.** Let `x = Re a`. For `|a - w| > r/2`: `|x - w| ≤ |a - w| + Im a ≤ |a - w| + r ≤ 3|a - w|`. So `Im w/|a - w|² ≤ 9 Im w/|x - w|²`, and the sum is `≤ 9K` with `K` the constant of condition (ii).

**`exists_norm_blaschkeProd_ge`.** If `z = a` both sides are `0`. Otherwise `z ∉ Λ` (if `z = w ∈ Λ`, `w ≠ a`, then `|a - w| ≤ 2|z - w| = 0`), and `Im z ≥ Im a - 1/2 > 0`. `|B(z)| = ∏_w ρ(z, w)`, so
`log|B(z)| = ∑_w log ρ(z, w)` (`hasSum_log_pseudoHyp`). It is enough to bound `∑_{w ∈ s} (-log ρ(z, w)) ≤ C' r` for each finite `s ⊆ Λ ∖ {a}`, and to treat `w = a`.
* *`w = a`.* `|z - conj a| ≤ 2 Im a + 1/2 ≤ 3 Im a ≤ e^{3 Im a}`. So `ρ(z, a) ≥ |z - a| e^{-3 Im a}`.
* *Far points, `|a - w| > r/2`.* `|z - conj w|² = |z - w|² + 4 Im z Im w`, so `-log ρ(z, w) = ½ log(1 + 4 Im z Im w/|z - w|²) ≤ 2 Im z Im w/|z - w|² ≤ 8 Im z Im w/|a - w|²`, and `Im z ≤ r`. The sum is `≤ 8 r K₁`, `K₁` from `exists_sum_far_le`.
* *Near points, `|a - w| ≤ r/2`.* `Im w ≤ Im a + r/2 ≤ 3r/2` and `|z - conj w| ≤ |z - w| + 2 Im w ≤ (1/2 + r/2) + 3r ≤ 4.5 r`, so `|z - conj w|/|z - w| ≤ 9r/|a - w|`. Hence `-log ρ(z, w) ≤ log 9 + log(r/|a - w|)`. As `r/|a - w| ≥ 2` and
  `9 ≤ 2⁴`, `log 9 ≤ 4 log(r/|a - w|)`. So the sum is `≤ 5 ∑ log(r/|a - w|) ≤ 5 N_Λ(a, r) ≤ 5 C r` by `sum_log_le_integratedCountingFun` and condition (i).
Total: `log|B(z)| ≥ log|z - a| - 3 Im a - (8K₁ + 5C) · 2 Im a`.

## Implementation notes
* The three pointwise estimates (the factor of `a`, far points, near points) are private lemmas.
* The bound for the finite sums over the points other than `a` is the private `sum_neg_log_pseudoHyp_le`.
* `K = 3 + 2 (8 K₁ + 5 C)`. In the factor of `a`, `log x ≤ x` is used in place of `x ≤ eˣ`.
