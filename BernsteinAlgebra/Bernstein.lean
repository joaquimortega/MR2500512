/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Basic
public import OrtegaCerdaSeip.Bernstein.PhragmenLindelof
public import OrtegaCerdaSeip.Necessity.SepCarleson
public import OrtegaCerdaSeip.Sufficiency.Theorem1

/-!
# M08 — The Bernstein spaces `B_σ` and the theorem of [OS99]

See `blueprint/M08_Bernstein.md`.  The definitions of this paper agree with those of the
formalization of J. Ortega-Cerdà, K. Seip, *Multipliers for entire functions and an interpolation
problem of Beurling* [OS99] (folder `OrtegaCerdaSeip`).  The quotation of its Theorem 1 on p. 3 uses
a distance with which the statement is false (`quoted_theorem_printed_false`): the distance of
[OS99] is `|z - ζ| / (1 + |z - conj ζ|)`.  From that theorem this project uses the sufficiency and
the necessity of the separation and of the Carleson condition; the necessity of the density
condition is not used, and is not vendored.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ} {f : ℂ → ℂ} {σ : ℝ}

/-- The two descriptions of `B_σ`: `sup |f| e^{-σ |Im z|} < ∞`, and exponential type at most `σ`
with `f` bounded on `ℝ`. -/
theorem memBernsteinSpace_iff (hσ : 0 ≤ σ) : MemBernsteinSpace σ f ↔ OCS.MemBernstein σ f := by
  sorry

theorem isBernsteinInterpolating_iff (hσ : 0 ≤ σ) :
    IsBernsteinInterpolating σ Λ ↔ OCS.IsInterpolating σ Λ := by
  sorry

theorem isTwoSidedCarleson_iff : IsTwoSidedCarleson Λ ↔ OCS.IsTwoSidedCarlesonSeq Λ := by
  sorry

theorem upperDensity_eq : upperDensity Λ = OCS.upperDensity Λ := by
  sorry

/-- `𝓑` is the space of the entire functions of exponential type that are bounded on the real line
(p. 1). -/
theorem memB_iff_exponentialType :
    MemB f ↔ Differentiable ℂ f ∧ (∃ K τ : ℝ, ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (τ * ‖z‖)) ∧
      ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
  sorry

/-- The statement quoted on pp. 2–3 is false with the distance `ρ(z, ζ) = |z - ζ| / (1 + |z - ζ|)`
printed there: there is a sequence that is `ρ`-separated, satisfies the two-sided Carleson
condition, has upper density `0`, and is not interpolating for any `B_σ` (the points `2^k i`,
`2^k i + 1`). -/
theorem quoted_theorem_printed_false :
    ∃ Λ : Set ℂ, (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ / (1 + ‖a - b‖)) ∧
      IsTwoSidedCarleson Λ ∧ upperDensity Λ = 0 ∧
      ∀ σ : ℝ, 0 < σ → ¬ IsBernsteinInterpolating σ Λ := by
  sorry

end BernsteinAlgebra
