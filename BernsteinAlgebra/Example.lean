/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Sufficiency

/-!
# M12 — The example `{2^k (n + i)}`

See `blueprint/M12_Example.md`.  Page 4: this sequence is interpolating for `𝓑` and it is not
interpolating for any Bernstein space `B_σ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

theorem isDiscreteSeq_dyadicExample : IsDiscreteSeq dyadicExample := by
  sorry

theorem conditionI_dyadicExample : ConditionI dyadicExample := by
  sorry

theorem conditionII_dyadicExample : ConditionII dyadicExample := by
  sorry

/-- The example is an interpolation sequence for `𝓑` (p. 4). -/
theorem isInterpolation_dyadicExample : IsInterpolation dyadicExample := by
  sorry

/-- `∑_{λ ∈ Λ ∩ D} |Im λ| ≃ r log r` for the discs `D` of radius `r ≥ r₀` centred on the real line
(p. 4). -/
theorem sum_abs_im_dyadicExample :
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < r₀ ∧ ∀ x r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (c * (r * Real.log r)) ≤
          ∑' w : ↥(dyadicExample ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ∧
        ∑' w : ↥(dyadicExample ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ≤
          ENNReal.ofReal (C * (r * Real.log r)) := by
  sorry

/-- The two-sided Carleson condition fails for the example (p. 4). -/
theorem not_isTwoSidedCarleson_dyadicExample : ¬ IsTwoSidedCarleson dyadicExample := by
  sorry

/-- The example is not interpolating for any Bernstein space `B_σ` (p. 4). -/
theorem not_isBernsteinInterpolating_dyadicExample {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsBernsteinInterpolating σ dyadicExample := by
  sorry

/-- There are interpolation sequences for `𝓑` that are not interpolating for any `B_σ` (p. 4). -/
theorem exists_isInterpolation_not_isBernsteinInterpolating :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ∀ σ : ℝ, 0 < σ → ¬ IsBernsteinInterpolating σ Λ :=
  ⟨dyadicExample, isInterpolation_dyadicExample,
    fun _ hσ ↦ not_isBernsteinInterpolating_dyadicExample hσ⟩

end BernsteinAlgebra
