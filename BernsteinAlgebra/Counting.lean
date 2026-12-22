/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.WeakSeparation

/-!
# M06 — The counting functions and condition (i)

See `blueprint/M06_Counting.md`.  The integrated counting function is the sum
`∑_{0 < |z - λ| ≤ r} log (r / |z - λ|)` plus `log r` at the points of `Λ`; condition (i) of
Theorem B implies weak separation (p. 8); both conditions pass to subsets.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

theorem IsDiscreteSeq.finite_inter_closedBall (h : IsDiscreteSeq Λ) (z : ℂ) (r : ℝ) :
    (Λ ∩ closedBall z r).Finite := by
  sorry

theorem IsDiscreteSeq.countable (h : IsDiscreteSeq Λ) : Λ.Countable := by
  sorry

theorem IsDiscreteSeq.mono {Λ' : Set ℂ} (h : IsDiscreteSeq Λ) (hΛ : Λ' ⊆ Λ) :
    IsDiscreteSeq Λ' := by
  sorry

/-- `N_Λ(λ, r) = ∑_{λ' ∈ Λ, 0 < |λ - λ'| ≤ r} log (r / |λ - λ'|) + log r` for `λ ∈ Λ`. -/
theorem integratedCountingFun_eq_sum (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ) {r : ℝ}
    (hr : 0 < r) :
    integratedCountingFun Λ a r =
      ∑ w ∈ (h.finite_inter_closedBall a r).toFinset.erase a, Real.log (r / ‖a - w‖) +
        Real.log r := by
  sorry

/-- For `r ≥ 1` a finite part of the sum is at most `N_Λ(λ, r)`. -/
theorem sum_log_le_integratedCountingFun (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ) {r : ℝ}
    (hr : 1 ≤ r) {s : Finset ℂ} (hs : ∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ ‖a - w‖ ≤ r) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) ≤ integratedCountingFun Λ a r := by
  sorry

/-- Condition (i) implies the weak separation (p. 8). -/
theorem ConditionI.isWeaklySeparated (h : IsDiscreteSeq Λ) (hi : ConditionI Λ) :
    IsWeaklySeparated Λ := by
  sorry

theorem ConditionI.mono {Λ' : Set ℂ} (h : IsDiscreteSeq Λ) (hi : ConditionI Λ) (hΛ : Λ' ⊆ Λ) :
    ConditionI Λ' := by
  sorry

theorem ConditionII.mono {Λ' : Set ℂ} (hii : ConditionII Λ) (hΛ : Λ' ⊆ Λ) : ConditionII Λ' := by
  sorry

theorem IsDiscreteSeq.neg (h : IsDiscreteSeq Λ) : IsDiscreteSeq (-Λ) := by
  sorry

theorem ConditionI.neg (hi : ConditionI Λ) : ConditionI (-Λ) := by
  sorry

theorem ConditionII.neg (hii : ConditionII Λ) : ConditionII (-Λ) := by
  sorry

end BernsteinAlgebra
