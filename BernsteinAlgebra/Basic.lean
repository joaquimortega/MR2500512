/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Defs

/-!
# M01 — The algebra `𝓑`: first properties

See `blueprint/M01_Basic.md`.  Closure of `𝓑` under the algebra operations and translations, `𝓑` as
the union of the Bernstein spaces, the elementary bounds of `sin`, and the elementary facts on
interpolation (pp. 1–3).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {f g : ℂ → ℂ} {Λ : Set ℂ}

/-! ## Membership in `𝓑` -/

/-- An entire function with `|f(z)| ≤ K e^{c |Im z|}` is in `𝓑`. -/
theorem memB_of_norm_le {K c : ℝ} (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (c * |z.im|)) : MemB f := by
  sorry

/-- A function of `𝓑` satisfies `|f(z)| ≤ K e^{c |Im z|}` with `K, c > 0`. -/
theorem MemB.exists_norm_le (hf : MemB f) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (c * |z.im|) := by
  sorry

theorem memB_const (c : ℂ) : MemB fun _ ↦ c := by
  sorry

theorem MemB.add (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z + g z := by
  sorry

theorem MemB.sub (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z - g z := by
  sorry

theorem MemB.mul (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z * g z := by
  sorry

theorem MemB.comp_neg (hf : MemB f) : MemB fun z ↦ f (-z) := by
  sorry

theorem MemB.comp_sub (hf : MemB f) (a : ℂ) : MemB fun z ↦ f (z - a) := by
  sorry

/-- `𝓑` is the union of the Bernstein spaces `B_σ`, `σ > 0` (p. 1). -/
theorem memB_iff_exists_memBernsteinSpace :
    MemB f ↔ ∃ σ : ℝ, 0 < σ ∧ MemBernsteinSpace σ f := by
  sorry

/-- `𝓑` contains no polynomial that is not constant (p. 3). -/
theorem not_memB_polynomial {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    ¬ MemB fun z ↦ p.eval z := by
  sorry

/-! ## The function `sin ζ / ζ` -/

/-- `|sin ζ| ≤ e^{|Im ζ|}`. -/
theorem norm_sin_le_exp (ζ : ℂ) : ‖Complex.sin ζ‖ ≤ Real.exp |ζ.im| := by
  sorry

/-- The entire function `sin ζ / ζ`, with the value `1` at `0`. -/
def csinc (ζ : ℂ) : ℂ :=
  dslope Complex.sin 0 ζ

theorem csinc_zero : csinc 0 = 1 := by
  sorry

theorem differentiable_csinc : Differentiable ℂ csinc := by
  sorry

/-- `|sin ζ / ζ|³ ≤ 2 e^{3 |Im ζ|} / (1 + |ζ|³)`. -/
theorem norm_csinc_pow_three_le (ζ : ℂ) :
    ‖csinc ζ‖ ^ 3 ≤ 2 * Real.exp (3 * |ζ.im|) / (1 + ‖ζ‖ ^ 3) := by
  sorry

/-! ## Interpolation: elementary facts -/

/-- Since `𝓑` is an algebra with unit, `Λ` is a free interpolation sequence if and only if every
bounded sequence is the trace of a function of `𝓑` (p. 2). -/
theorem isFreeInterpolation_iff :
    IsFreeInterpolation Λ ↔ ∀ α : ℂ → ℂ, (∃ M : ℝ, ∀ w ∈ Λ, ‖α w‖ ≤ M) →
      ∃ f : ℂ → ℂ, MemB f ∧ ∀ w ∈ Λ, f w = α w := by
  sorry

/-- (a) implies (b) in Theorem A. -/
theorem IsInterpolation.isFreeInterpolation (h : IsInterpolation Λ) : IsFreeInterpolation Λ := by
  sorry

theorem IsInterpolation.mono {Λ' : Set ℂ} (h : IsInterpolation Λ) (hΛ : Λ' ⊆ Λ) :
    IsInterpolation Λ' := by
  sorry

/-- The symmetry `z ↦ -z`, which exchanges the two half-planes. -/
theorem IsInterpolation.neg (h : IsInterpolation Λ) : IsInterpolation (-Λ) := by
  sorry

end BernsteinAlgebra
