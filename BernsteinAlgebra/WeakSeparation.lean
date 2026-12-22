/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Basic

/-!
# M02 — Lemma 1: weak separation

See `blueprint/M02_WeakSeparation.md`.  Peak functions force weak separation (Lemma 1 (i)), and the
sums `∑ e^{-C |Im λ|} / (1 + |z - λ|^β)` over a weakly separated sequence are bounded
(Lemma 1 (ii)), p. 4.  The step (d) ⇒ (c) of Theorem A, which the paper needs in (d) ⇒ (a), is also
here.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

theorem IsDiscreteSeq.finite_inter_closedBall (h : IsDiscreteSeq Λ) (z : ℂ) (r : ℝ) :
    (Λ ∩ closedBall z r).Finite := by
  refine (h (‖z‖ + r)).subset fun w hw ↦ ⟨hw.1, ?_⟩
  have h1 := mem_closedBall_iff_norm.1 hw.2
  have h2 := norm_le_norm_add_norm_sub' w z
  rw [mem_closedBall_zero_iff]
  linarith

theorem IsDiscreteSeq.countable (h : IsDiscreteSeq Λ) : Λ.Countable := by
  have : Λ ⊆ ⋃ n : ℕ, Λ ∩ closedBall (0 : ℂ) n := fun w hw ↦ by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
    exact mem_iUnion.2 ⟨n, hw, mem_closedBall_zero_iff.2 hn⟩
  exact (countable_iUnion fun n : ℕ ↦ (h n).countable).mono this

theorem IsDiscreteSeq.mono {Λ' : Set ℂ} (h : IsDiscreteSeq Λ) (hΛ : Λ' ⊆ Λ) :
    IsDiscreteSeq Λ' := by
  exact fun r ↦ (h r).subset (inter_subset_inter_left _ hΛ)

/-- A discrete sequence is a closed set. -/
theorem IsDiscreteSeq.isClosed (h : IsDiscreteSeq Λ) : IsClosed Λ := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  have h1 : z ∈ closure (ball z 1 ∩ Λ) := isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hz⟩
  have h2 : ball z 1 ∩ Λ ⊆ Λ ∩ closedBall z 1 := fun w hw ↦ ⟨hw.2, ball_subset_closedBall hw.1⟩
  exact (closure_minimal h2 (h.finite_inter_closedBall z 1).isClosed h1).1

/-- Weak separation in terms of distances: `|λ - λ'| ≥ c e^{-α |Im λ|}` for `λ ≠ λ'`. -/
theorem isWeaklySeparated_iff :
    IsWeaklySeparated Λ ↔ ∃ α c : ℝ, 0 < α ∧ 0 < c ∧
      ∀ w ∈ Λ, ∀ w' ∈ Λ, w' ≠ w → c * Real.exp (-α * |w.im|) ≤ ‖w - w'‖ := by
  sorry

theorem IsWeaklySeparated.mono {Λ' : Set ℂ} (h : IsWeaklySeparated Λ) (hΛ : Λ' ⊆ Λ) :
    IsWeaklySeparated Λ' := by
  sorry

/-- A weakly separated sequence is discrete. -/
theorem IsWeaklySeparated.isDiscreteSeq (h : IsWeaklySeparated Λ) : IsDiscreteSeq Λ := by
  sorry

/-- **Lemma 1 (i)** (p. 4): condition (c) of Theorem A implies weak separation. -/
theorem lemma1_i (h : HasPeakFunctions Λ) : IsWeaklySeparated Λ := by
  sorry

/-- **Lemma 1 (ii)** (p. 4), for a weakly separated sequence: there is `C > 0` such that
`sup_z ∑_λ e^{-C |Im λ|} / (1 + |z - λ|^β) < ∞` for all `β > 2`. -/
theorem lemma1_ii (h : IsWeaklySeparated Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 2 < β → ∃ K : ℝ≥0, ∀ z : ℂ,
      ∑' w : Λ, ENNReal.ofReal (Real.exp (-C * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ β)) ≤ K := by
  sorry

/-- For `F ∈ 𝓑` with `|F(z)| ≤ K e^{c |Im z|}` and `F(a) = 0`:
`|F(z) / (z - a)| ≤ K e^{2 c} e^{c |Im z|}`. -/
theorem norm_dslope_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {K c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (c * |z.im|)) {a : ℂ} (ha : F a = 0) (z : ℂ) :
    ‖dslope F a z‖ ≤ K * Real.exp (2 * c) * Real.exp (c * |z.im|) := by
  sorry

/-- (d) implies (c) in Theorem A, with `f_λ(z) = F(z) / (F'(λ) (z - λ))`. -/
theorem HasGeneratingFunction.hasPeakFunctions (h : HasGeneratingFunction Λ) :
    HasPeakFunctions Λ := by
  sorry

end BernsteinAlgebra
