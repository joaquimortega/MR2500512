/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Counting
public import BernsteinAlgebra.TheoremA
public import OrtegaCerdaSeip.Products.Blaschke

/-!
# M07 — Theorem B, necessity

See `blueprint/M07_Necessity.md`.  Section 3.1 of the paper (p. 8): (i) by Jensen's formula in the
discs `D(λ, |Im λ| + 1)`, (ii) by Jensen's formula in the half-planes.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- **Jensen's inequality** in a disc: if `f` is entire, `f(a) = 1`, `|f| ≤ K` on the closed disc
`D(a, r)` and `f` vanishes on the finite set `s ⊆ D(a, r) ∖ {a}`, then
`∑_{w ∈ s} log (r / |a - w|) ≤ log K`. -/
theorem sum_log_le_of_jensen {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : f a = 1) {r K : ℝ}
    (hr : 0 < r) (hK : ∀ z ∈ closedBall a r, ‖f z‖ ≤ K) {s : Finset ℂ}
    (hs : ∀ w ∈ s, f w = 0 ∧ ‖a - w‖ ≤ r) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) ≤ Real.log K := by
  sorry

/-- Necessity of condition (i). -/
theorem HasPeakFunctions.conditionI (h : HasPeakFunctions Λ) : ConditionI Λ := by
  sorry

/-- Peak functions for `-Λ`: the functions `f_λ(-z)`. -/
theorem HasPeakFunctions.neg (h : HasPeakFunctions Λ) : HasPeakFunctions (-Λ) := by
  sorry

/-- **Jensen's inequality in the upper half-plane** for the function `f_λ(z) e^{i C z}` (p. 8):
`∑_{λ' ≠ λ, Im λ' > 0} log |(λ - λ') / (λ - conj λ')|⁻¹ ≤ K (Im λ + 1)` for `λ ∈ Λ ∩ ℍ`. -/
theorem HasPeakFunctions.exists_sum_neg_log_pseudoHyp_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 0 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 0 < w.im) →
      ∑ w ∈ s, -Real.log (OCS.pseudoHyp a w) ≤ K * (a.im + 1) := by
  sorry

/-- `Λ ∩ ℍ` is a Blaschke sequence (p. 8). -/
theorem HasPeakFunctions.isBlaschkeSeq_upper (h : HasPeakFunctions Λ) :
    OCS.IsBlaschkeSeq (Λ ∩ {z : ℂ | 0 < z.im}) := by
  sorry

/-- Jensen's inequality in the upper half-plane, after the
estimate `1 - t ≤ log (1 / t)`: for `λ ∈ Λ`, `Im λ > 1`,
`∑_{λ' ≠ λ, Im λ' > 1} Im λ' / |λ - conj λ'|² ≤ K`, with `K` independent of `λ`. -/
theorem HasPeakFunctions.exists_sum_im_div_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 1 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 1 < w.im) → ∑ w ∈ s, w.im / ‖a - conj w‖ ^ 2 ≤ K := by
  sorry

/-- Necessity of condition (ii) for the points in the upper half-plane. -/
theorem HasPeakFunctions.exists_sum_upper_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, ∀ s : Finset ℂ, (∀ w ∈ s, w ∈ Λ ∧ 1 < w.im) →
      ∑ w ∈ s, w.im / ‖(x : ℂ) - w‖ ^ 2 ≤ K := by
  sorry

/-- Necessity of condition (ii). -/
theorem HasPeakFunctions.conditionII (h : HasPeakFunctions Λ) : ConditionII Λ := by
  sorry

end BernsteinAlgebra
