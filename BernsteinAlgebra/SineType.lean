/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Basic
public import OrtegaCerdaSeip.Sufficiency.HA

/-!
# M04 — Lemma 4: a perturbation of the sine

See `blueprint/M04_SineType.md`.  A function of sine type that vanishes at `0` and whose other zeros
are at distance at least `δ` from `Λ` (p. 6 and p. 7), with bounds that show how they depend on the
separation `δ`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- Uniform form of the estimate of the perturbed product: if the zeros `k ∈ ℤ` of `sin (π z)` are
moved to `k + i η_k`, `|η_k| ≤ 1/2`, there is an entire function with these zeros and
`c e^{π |Im z|} min(1, dist(z, zeros)) ≤ |F(z)| ≤ K e^{π |Im z|}`, where `c` and `K` do not
depend on `η`. -/
theorem exists_perturbed_sine :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ η : ℤ → ℝ, (∀ k, |η k| ≤ 1 / 2) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ k : ℤ, F ((k : ℂ) + η k * I) = 0) ∧
        (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧
        ∀ z : ℂ, ∀ d : ℝ, 0 ≤ d → d ≤ 1 → (∀ k : ℤ, d ≤ ‖z - ((k : ℂ) + η k * I)‖) →
          c * d * Real.exp (Real.pi * |z.im|) ≤ ‖F z‖ := by
  sorry

/-- **Lemma 4** (p. 6), quantitative form.  There are absolute constants `c, K > 0` such that, if
the points of `Λ` in the strip `|Im z| < 1` are at mutual distances `≥ 10 δ`, `0 < δ ≤ 1/20`, then
some entire `F` satisfies `|F(z)| ≤ K e^{π |Im z|}`, `F(0) = 0`, `|F(λ)| ≥ c δ` if `|λ| ≥ δ` and
`|F(λ)| ≥ c |λ|` if `|λ| < δ`. -/
theorem lemma4 :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (Λ : Set ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 20 →
      (∀ a ∈ Λ, ∀ b ∈ Λ, |a.im| < 1 → |b.im| < 1 → a ≠ b → 10 * δ ≤ ‖a - b‖) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧
        F 0 = 0 ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → c * δ ≤ ‖F w‖) ∧ ∀ w ∈ Λ, ‖w‖ < δ → c * ‖w‖ ≤ ‖F w‖ := by
  sorry

end BernsteinAlgebra
