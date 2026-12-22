# M02 — Lemma 1: weak separation
File `BernsteinAlgebra/WeakSeparation.lean`. Depends on: M01. Paper: p. 4, Lemma 1; p. 6, (d) ⇒ (a).

## Statements
```lean
variable {Λ : Set ℂ}

/-- A discrete sequence has finitely many points in each closed disc. -/
theorem IsDiscreteSeq.finite_inter_closedBall (h : IsDiscreteSeq Λ) (z : ℂ) (r : ℝ) :
    (Λ ∩ closedBall z r).Finite

/-- A discrete sequence is countable. -/
theorem IsDiscreteSeq.countable (h : IsDiscreteSeq Λ) : Λ.Countable

/-- A subset of a discrete sequence is discrete. -/
theorem IsDiscreteSeq.mono {Λ' : Set ℂ} (h : IsDiscreteSeq Λ) (hΛ : Λ' ⊆ Λ) :
    IsDiscreteSeq Λ'

/-- A discrete sequence is a closed set. -/
theorem IsDiscreteSeq.isClosed (h : IsDiscreteSeq Λ) : IsClosed Λ

/-- Weak separation in terms of distances: `|λ - λ'| ≥ c e^{-α |Im λ|}` for `λ ≠ λ'`. -/
theorem isWeaklySeparated_iff :
    IsWeaklySeparated Λ ↔ ∃ α c : ℝ, 0 < α ∧ 0 < c ∧
      ∀ w ∈ Λ, ∀ w' ∈ Λ, w' ≠ w → c * Real.exp (-α * |w.im|) ≤ ‖w - w'‖

/-- A subset of a weakly separated sequence is weakly separated. -/
theorem IsWeaklySeparated.mono {Λ' : Set ℂ} (h : IsWeaklySeparated Λ) (hΛ : Λ' ⊆ Λ) :
    IsWeaklySeparated Λ'

/-- A weakly separated sequence is discrete. -/
theorem IsWeaklySeparated.isDiscreteSeq (h : IsWeaklySeparated Λ) : IsDiscreteSeq Λ

/-- **Lemma 1 (i)** (p. 4): condition (c) of Theorem A implies weak separation. -/
theorem lemma1_i (h : HasPeakFunctions Λ) : IsWeaklySeparated Λ

/-- **Lemma 1 (ii)** (p. 4), for a weakly separated sequence: there is `C > 0` such that
`sup_z ∑_λ e^{-C |Im λ|} / (1 + |z - λ|^β) < ∞` for all `β > 2`. -/
theorem lemma1_ii (h : IsWeaklySeparated Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 2 < β → ∃ K : ℝ≥0, ∀ z : ℂ,
      ∑' w : Λ, ENNReal.ofReal (Real.exp (-C * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ β)) ≤ K

/-- For `F ∈ 𝓑` with `|F(z)| ≤ K e^{c |Im z|}` and `F(a) = 0`:
`|F(z) / (z - a)| ≤ K e^{2 c} e^{c |Im z|}`. -/
theorem norm_dslope_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {K c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (c * |z.im|)) {a : ℂ} (ha : F a = 0) (z : ℂ) :
    ‖dslope F a z‖ ≤ K * Real.exp (2 * c) * Real.exp (c * |z.im|)

/-- (d) implies (c) in Theorem A, with `f_λ(z) = F(z) / (F'(λ) (z - λ))`. -/
theorem HasGeneratingFunction.hasPeakFunctions (h : HasGeneratingFunction Λ) :
    HasPeakFunctions Λ
```

## Proofs
**Discrete sequences.** `Λ ∩ closedBall z r ⊆ Λ ∩ closedBall 0 (|z| + r)`; `Λ` is a countable union of finite sets; near each point `Λ` is finite, so it is closed.

**`isWeaklySeparated_iff`.** (⇒) If the discs of radii `δ_λ = ε e^{-α|Im λ|}` are disjoint, then `λ' ∉ D_λ`, so `|λ - λ'| ≥ δ_λ`. (⇐) Take `ε = c/2`. If `D_λ ∩ D_{λ'} ∋ ζ` with `λ ≠ λ'` then
`|λ - λ'| < (c/2)(e^{-α|Im λ|} + e^{-α|Im λ'|}) ≤ c max(…)`; but the hypothesis for `(λ, λ')` and for `(λ', λ)` gives `|λ - λ'| ≥ c max(…)`.

**`isDiscreteSeq`.** In `|z| ≤ r` the radii are `≥ ρ = ε e^{-αr}`, so the points of `Λ` there are at mutual distances `≥ ρ` and in a compact set: finitely many (for example, an infinite subset of a compact set has an accumulation point;
or packing of discs; the library and Mathlib have lemmas on separated sets: `Metric.IsSeparated`, `AnalysisToolkit.Sequences.Separated`).

**`lemma1_i`.** Let `A, B, C` and `f_λ` be as in (c). Let `λ' ∈ Λ`, `λ' ≠ λ`, `|λ - λ'| ≤ 1`. For `ζ ∈ closure D(λ, 1)` Cauchy's estimate on the circle `|η - ζ| = 1` gives
`|f_λ'(ζ)| ≤ sup_{|z - λ| ≤ 2} |f_λ(z)| ≤ A e^{B|Im λ|} e^{C(|Im λ| + 2)}`. So `1 = |f_λ(λ) - f_λ(λ')| ≤ A e^{2C} e^{(B+C)|Im λ|} |λ - λ'|` by the mean value inequality on the disc.
Hence `|λ - λ'| ≥ c e^{-α|Im λ|}` with `α = B + C`, `c = min(1, A⁻¹ e^{-2C})`; if `|λ - λ'| > 1` this is clear. (The exponent `Cα|Im z|` in the printed estimate is a misprint for `C|Im z|`.)

**`lemma1_ii`.** Let `D_λ` be the discs, radius `δ_λ = ε e^{-α|Im λ|}`, with `ε ≤ 1` (decrease `ε` if needed). Put `C = 2α`. For `ζ ∈ D_λ`, `|z - ζ| ≤ |z - λ| + 1`, so
`1 + |z - ζ|^β ≤ 1 + 2^β max(|z - λ|, 1)^β ≤ 2^{β+1} (1 + |z - λ|^β)`. The area of `D_λ` is `π ε² e^{-2α|Im λ|}`. Therefore
`e^{-C|Im λ|} / (1 + |z - λ|^β) = (π ε²)⁻¹ ∫_{D_λ} dm(ζ) / (1 + |z - λ|^β) ≤ 2^{β+1} (π ε²)⁻¹ ∫_{D_λ} dm(ζ) / (1 + |z - ζ|^β)`.
Sum over `λ` (the discs are disjoint, and `Λ` is countable because it is discrete): the sum is at most `2^{β+1} (π ε²)⁻¹ ∫_ℂ dm(ζ)/(1 + |ζ|^β) < ∞`, since `β > 2` (`integrable_one_add_norm` with `finrank ℝ ℂ = 2`, after
`(1+|ζ|)^β ≤ 2^{β}(1 + |ζ|^β)`; translation invariance removes `z`). `C` does not depend on `β`. Work with `lintegral` and `lintegral_iUnion`/`lintegral_biUnion`.

**`norm_dslope_le`.** For `|z - a| ≥ 1`: `|F(z)/(z - a)| ≤ |F(z)|`. For `|z - a| < 1`: `dslope F a` is entire, so the maximum principle in `D(a, 1)` gives `|dslope F a z| ≤ max_{|ζ - a| = 1} |F(ζ)| ≤ K e^{c(|Im z| + 2)}`, because
`|Im ζ| ≤ |Im z| + |ζ - z| ≤ |Im z| + 2`.

**`HasGeneratingFunction.hasPeakFunctions`.** `f_λ = dslope F λ / F'(λ)`: `f_λ(λ) = 1`, `f_λ(λ') = F(λ')/(…) = 0`, and `|f_λ(z)| ≤ ε⁻¹ e^{C|Im λ|} K e^{2c} e^{c|Im z|}`. This is needed because (d) ⇒ (a) uses Lemma 1, which assumes (c);
the paper does not say it (NOTEBOOK).

## Implementation notes

* In `lemma1_ii` the term is compared directly with `(1 + |z - ζ|)^(-β)`, with constant `3^β`,
  instead of first with `(1 + |z - ζ|^β)⁻¹`.
* SIMPLIFICATION: `lemma1_i` also follows from `norm_dslope_le` applied to `f_λ` at `λ'` and
  evaluated at `λ`, without Cauchy's estimate and the mean value inequality.
* NOTEBOOK: in the proof of Lemma 1 (i) the exponent `Cα|Im z|` in the printed estimate is a
  misprint for `C|Im z|`.
* NOTEBOOK: the paper proves (d) ⇒ (a) of Theorem A using Lemma 1, which assumes (c); the step
  (d) ⇒ (c) (`HasGeneratingFunction.hasPeakFunctions`) is not mentioned there.
* `IsWeaklySeparated.isDiscreteSeq` uses `AnalysisToolkit.IsSeparatedFor.finite_inter`: the points
  of `Λ` in a closed disc are uniformly separated.
