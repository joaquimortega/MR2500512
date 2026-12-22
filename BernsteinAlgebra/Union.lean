/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.TheoremA
public import BernsteinAlgebra.SineType

/-!
# M05 — Lemma 3 and Theorem 2: unions of interpolation sequences

See `blueprint/M05_Union.md`.  Pages 6 and 7.  The bound (ii) of Lemma 3 is corrected: the printed
one is false (`lemma3_printed_false`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- **Lemma 3** (p. 6), corrected.  Let `Λ ∈ Int 𝓑`.  There are `B, C > 0` such that for each
`z₀ ∉ Λ` some `f ∈ 𝓑` satisfies `f(z₀) = 1`, `f = 0` on `Λ` and
`sup_z |f(z)| e^{-C |Im z|} ≤ B e^{C |Im z₀|} / min(1, d(z₀, Λ))`.  The last bound is stated for all
lower bounds `d ≤ 1` of the distances, which includes the case `Λ = ∅`. -/
theorem lemma3 (h : IsInterpolation Λ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ → ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧
      (∀ w ∈ Λ, f w = 0) ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ w ∈ Λ, d ≤ ‖z₀ - w‖) →
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (C * |z₀.im|) / d := by
  sorry

/-- Lemma 3 as printed, with the bound `B e^{-C |Im z₀|} / d(z₀, Λ)`, is false: take `Λ = {0}` and
`z₀ → ∞` on the real line. -/
theorem lemma3_printed_false :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ¬ ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ →
      ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧ (∀ w ∈ Λ, f w = 0) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (-C * |z₀.im|) / infDist z₀ Λ := by
  sorry

/-- **Theorem 2** (p. 6): a weakly separated union of two interpolation sequences for `𝓑` is an
interpolation sequence for `𝓑`. -/
theorem theorem2 {Λ₁ Λ₂ : Set ℂ} (h₁ : IsInterpolation Λ₁) (h₂ : IsInterpolation Λ₂)
    (h : IsWeaklySeparated (Λ₁ ∪ Λ₂)) : IsInterpolation (Λ₁ ∪ Λ₂) := by
  sorry

end BernsteinAlgebra
