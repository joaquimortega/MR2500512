/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Counting
public import OrtegaCerdaSeip.Sufficiency.Potentials
public import OrtegaCerdaSeip.Lemma3.Main

/-!
# M09 — The function `F = h G` for a sequence in `{Im z > 1}`

See `blueprint/M09_Multiplier.md`.  Section 3.2 of the paper, p. 9.  `Λ ⊆ {Im z > 1}` satisfies
condition (ii).  `G` is a canonical product with zero set `Λ`, `B` the Blaschke product,
`φ = log |G / B|` in the upper half-plane and `φ = log |G|` in the lower one, `Ψ = N |Im z| - φ`, and
`h` is the multiplier of `Ψ` given by Lemma 3 of [OS99].
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- Condition (ii) for a sequence in `{Im z > 1}`, with real sums: the Poisson sums
`∑ P_{Im λ}(t - Re λ)` converge and are bounded in `t`. -/
theorem ConditionII.exists_tsum_poissonKer_le (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      Summable (fun w : Λ ↦ OCS.poissonKer (w : ℂ).im (w : ℂ).re t) ∧
        ∑' w : Λ, OCS.poissonKer (w : ℂ).im (w : ℂ).re t ≤ K := by
  sorry

/-- `Λ` is a Blaschke sequence. -/
theorem ConditionII.isBlaschkeSeq (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    OCS.IsBlaschkeSeq Λ := by
  sorry

/-- The convergence factors of `G`. -/
def upperConv (w : ℂ) : ℝ :=
  OCS.poissonConv w.im w.re

/-- The canonical product `G(z) = ∏ (1 - z / λ) e^{c_λ z}` converges. -/
theorem ConditionII.isGenusOneData (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    OCS.IsGenusOneData Λ (fun w ↦ (upperConv w : ℂ)) := by
  sorry

/-- The density `m(t) = N / π - ∑ P_{Im λ}(t - Re λ)` of `Ψ` on the real line, `2 π m = ΔΨ`. -/
def upperWeight (N : ℝ) (Λ : Set ℂ) (t : ℝ) : ℝ :=
  N / Real.pi - ∑' w : Λ, OCS.poissonKer (w : ℂ).im (w : ℂ).re t

/-- `ΔΨ ≃ dx` on the real line if `N` is large. -/
theorem ConditionII.exists_isMultWeight (hd : Λ.Countable) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hii : ConditionII Λ) :
    ∃ N : ℝ, 0 < N ∧ OCS.IsMultWeight (upperWeight N Λ) (N / (2 * Real.pi)) (N / Real.pi) := by
  sorry

/-- `Ψ = N |Im z| - φ` is the potential of its density: `φ(z) + U_m(z) = N |Im z|`, where
`φ(z) = ∑_λ (log |z - λ^*| - log |λ| + c_λ Re z)`, `λ^* = conj λ` if `Im z > 0` and `λ^* = λ`
otherwise. -/
theorem suffPhi_add_multU (hd : Λ.Countable) (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ)
    (N : ℝ) (z : ℂ) :
    OCS.suffPhi Λ upperConv z + OCS.multU (upperWeight N Λ) 0 z = N * |z.im| := by
  sorry

/-- `log |G| = φ + log |B|` in the upper half-plane. -/
theorem log_norm_canonicalProd_eq (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) {z : ℂ}
    (hz : 0 < z.im) (hzΛ : z ∉ Λ) :
    Real.log ‖OCS.canonicalProd Λ (fun w ↦ (upperConv w : ℂ)) z‖ =
      OCS.suffPhi Λ upperConv z + Real.log ‖OCS.blaschkeProd Λ z‖ := by
  sorry

/-- **The function `F = h G`** (p. 9): `|F(z)| ≤ K e^{N |Im z|}` on `ℂ`, `F` has simple zeros at the
points of `Λ`, no other zero in `{Im z > 0}`, and `|F(z)| ≥ c e^{N |Im z|} |B(z)|` for
`Im z ≥ 1/2`. -/
theorem exists_upper_generating (hd : Λ.Countable) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hii : ConditionII Λ) :
    ∃ (F : ℂ → ℂ) (N c K : ℝ), 0 < N ∧ 0 < c ∧ 0 < K ∧ Differentiable ℂ F ∧
      (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (N * |z.im|)) ∧
      (∀ w ∈ Λ, F w = 0 ∧ deriv F w ≠ 0) ∧ (∀ z : ℂ, 0 < z.im → F z = 0 → z ∈ Λ) ∧
      ∀ z : ℂ, 1 / 2 ≤ z.im → c * Real.exp (N * z.im) * ‖OCS.blaschkeProd Λ z‖ ≤ ‖F z‖ := by
  sorry

end BernsteinAlgebra
