/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Union
public import BernsteinAlgebra.Bernstein
public import BernsteinAlgebra.BlaschkeLower
public import BernsteinAlgebra.Necessity

/-!
# M11 — Theorem B

See `blueprint/M11_Sufficiency.md`.  Section 3.2 of the paper, pp. 8–9: the sequence is split in
`Λ₊ = Λ ∩ {Im z > 1}`, `Λ₀ = Λ ∩ {|Im z| ≤ 1}` and `Λ₋ = Λ ∩ {Im z < -1}`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- The minimum principle, as it is used on p. 9: if `F` has a simple zero at `a`, no other zero in
the closed disc `D(a, δ)`, and `|F| ≥ m δ` on its boundary, then `|F'(a)| ≥ m`. -/
theorem le_norm_deriv_of_le_on_sphere {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} {δ m : ℝ}
    (hδ : 0 < δ) (ha : F a = 0) (ha' : deriv F a ≠ 0)
    (h0 : ∀ z ∈ closedBall a δ, F z = 0 → z = a) (hm : ∀ z ∈ sphere a δ, m * δ ≤ ‖F z‖) :
    m ≤ ‖deriv F a‖ := by
  sorry

/-- The sequence `Λ₊` is an interpolation sequence (p. 9). -/
theorem isInterpolation_of_one_lt_im (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hi : ConditionI Λ) (hii : ConditionII Λ) : IsInterpolation Λ := by
  sorry

/-- The sequence `Λ₀` has finite upper density (p. 8). -/
theorem upperDensity_ne_top_of_abs_im_le_one (hs : ∀ w ∈ Λ, |w.im| ≤ 1) (hi : ConditionI Λ) :
    upperDensity Λ ≠ ⊤ := by
  sorry

/-- The sequence `Λ₀` is interpolating for `B_σ` if `σ / π` is greater than its density (p. 8;
the paper compares the density with `σ`). -/
theorem isBernsteinInterpolating_of_abs_im_le_one (h : IsDiscreteSeq Λ)
    (hs : ∀ w ∈ Λ, |w.im| ≤ 1) (hi : ConditionI Λ) {σ : ℝ} (hσ : 0 < σ)
    (hd : upperDensity Λ < ENNReal.ofReal (σ / Real.pi)) : IsBernsteinInterpolating σ Λ := by
  sorry

/-- The sequence `Λ₀` is an interpolation sequence, by Theorem 1 of [OS99] (p. 8). -/
theorem isInterpolation_of_abs_im_le_one (h : IsDiscreteSeq Λ) (hs : ∀ w ∈ Λ, |w.im| ≤ 1)
    (hi : ConditionI Λ) : IsInterpolation Λ := by
  sorry

/-- **Theorem B** (p. 4).  A discrete sequence `Λ` is an interpolation sequence for `𝓑` if and only
if it satisfies conditions (i) and (ii).  The assumption `Λ ∩ ℝ = ∅` of the paper is not
needed.  Discreteness cannot be omitted: for `Λ = {1/n}` both conditions hold with the
conventions of Lean for integrals that diverge. -/
theorem theoremB (h : IsDiscreteSeq Λ) :
    IsInterpolation Λ ↔ ConditionI Λ ∧ ConditionII Λ := by
  sorry

end BernsteinAlgebra
