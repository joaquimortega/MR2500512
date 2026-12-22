/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Multiplier

/-!
# M10 — Lower bound of the Blaschke product near the points of `Λ`

See `blueprint/M10_BlaschkeLower.md`.  On p. 9 the paper says that conditions (i) and (ii) imply
`|B(z)| ≥ ε e^{-C |Im z|}` on the circles `∂D_λ`.  This is the proof.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- Points far from `λ`: condition (ii) bounds
`∑ Im λ' / |λ - λ'|²` over `|λ - λ'| > (Im λ + 1) / 2`. -/
theorem ConditionII.exists_sum_far_le (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ (a.im + 1) / 2 < ‖a - w‖) → ∑ w ∈ s, w.im / ‖a - w‖ ^ 2 ≤ K := by
  sorry

/-- **Lower bound of `B`** (p. 9): for `λ ∈ Λ` and `z` with `|z - λ| ≤ 1/2` and
`|λ - λ'| ≤ 2 |z - λ'|` for the other points of `Λ`, `|B(z)| ≥ |z - λ| e^{-K Im λ}`. -/
theorem exists_norm_blaschkeProd_ge (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hi : ConditionI Λ) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, ∀ z : ℂ, ‖z - a‖ ≤ 1 / 2 →
      (∀ w ∈ Λ, w ≠ a → ‖a - w‖ ≤ 2 * ‖z - w‖) →
      ‖z - a‖ * Real.exp (-K * a.im) ≤ ‖OCS.blaschkeProd Λ z‖ := by
  sorry

end BernsteinAlgebra
