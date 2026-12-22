/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.WeakSeparation
public import OrtegaCerdaSeip.Bernstein.NormalFamily

/-!
# M03 — Theorem A

See `blueprint/M03_TheoremA.md`.  Proof of Theorem A (pp. 3, 5, 6) and the stability of the
interpolation (p. 2).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- The factor `w_λ(z) = (sin(z - λ) / (z - λ))³ e^{i σ_λ M (z - λ)}`, with `σ_λ = 1` if
`Im λ < 0` and `σ_λ = -1` otherwise (p. 5). -/
def decayFactor (M : ℝ) (a z : ℂ) : ℂ :=
  csinc (z - a) ^ 3 * Complex.exp (I * (if a.im < 0 then 1 else -1) * M * (z - a))

theorem decayFactor_self (M : ℝ) (a : ℂ) : decayFactor M a a = 1 := by
  sorry

theorem differentiable_decayFactor (M : ℝ) (a : ℂ) : Differentiable ℂ (decayFactor M a) := by
  sorry

/-- `|w_λ(z)| ≤ 2 e^{(M+3) |Im z|} e^{-(M-3) |Im λ|} / (1 + |z - λ|³)` (p. 5). -/
theorem norm_decayFactor_le {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) :
    ‖decayFactor M a z‖ ≤ 2 * Real.exp ((M + 3) * |z.im|) * Real.exp (-(M - 3) * |a.im|) /
      (1 + ‖z - a‖ ^ 3) := by
  sorry

/-- (b) implies (c) in Theorem A (Baire's theorem and normal families). -/
theorem IsFreeInterpolation.hasPeakFunctions (h : IsFreeInterpolation Λ) :
    HasPeakFunctions Λ := by
  sorry

/-- (c) implies (d) in Theorem A, with `F = ∑ w_λ g_λ`, `g_λ(z) = f_λ(z)² sin(z - λ)`; moreover
`F'(λ) = 1` on `Λ`. -/
theorem HasPeakFunctions.exists_generatingFunction (h : HasPeakFunctions Λ) :
    ∃ F : ℂ → ℂ, MemB F ∧ (∀ w ∈ Λ, F w = 0) ∧ ∀ w ∈ Λ, deriv F w = 1 := by
  sorry

/-- (d) implies (a) in Theorem A, with bounds: `f = ∑ v_λ w_λ F / (F'(λ) (· - λ))`. -/
theorem HasGeneratingFunction.exists_interpolation (h : HasGeneratingFunction Λ) {C : ℝ}
    (hC : 0 < C) :
    ∃ M σ : ℝ, 0 < M ∧ 0 < σ ∧ ∀ (v : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ K) →
      ∃ f : ℂ → ℂ, MemB f ∧ (∀ w ∈ Λ, f w = v w) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M * K := by
  sorry

/-- **Theorem A** (p. 3). -/
theorem theoremA (Λ : Set ℂ) :
    List.TFAE [IsInterpolation Λ, IsFreeInterpolation Λ, HasPeakFunctions Λ,
      HasGeneratingFunction Λ] := by
  sorry

/-- **Stability of the interpolation** (p. 2): for each `C > 0` there are `M, σ > 0` such that data
with `|v_λ| e^{-C |Im λ|} ≤ K` are interpolated by some `f ∈ 𝓑` with
`|f(z)| e^{-σ |Im z|} ≤ M K`. -/
theorem stable_interpolation (h : IsInterpolation Λ) {C : ℝ} (hC : 0 < C) :
    ∃ M σ : ℝ, 0 < M ∧ 0 < σ ∧ ∀ (v : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ K) →
      ∃ f : ℂ → ℂ, MemB f ∧ (∀ w ∈ Λ, f w = v w) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M * K := by
  sorry

/-- An interpolation sequence is weakly separated. -/
theorem IsInterpolation.isWeaklySeparated (h : IsInterpolation Λ) : IsWeaklySeparated Λ := by
  sorry

end BernsteinAlgebra
