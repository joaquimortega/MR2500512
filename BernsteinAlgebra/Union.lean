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

/-- Lemma 3 with decay in `Im z₀`: the exponent `-C₂ |Im z₀|` is possible for every `C₂`, but the
constant `C₁` of the bound in `z` is then greater than `C₂`. -/
theorem lemma3_two_constants (h : IsInterpolation Λ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ B C₁ : ℝ, 0 < B ∧ 0 < C₁ ∧ ∀ z₀ : ℂ, z₀ ∉ Λ → ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧
      (∀ w ∈ Λ, f w = 0) ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ w ∈ Λ, d ≤ ‖z₀ - w‖) →
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C₁ * |z.im|) ≤ B * Real.exp (-C₂ * |z₀.im|) / d := by
  obtain ⟨B, C, hB, hC, H⟩ := lemma3 h
  refine ⟨B, 2 * C + C₂, hB, by positivity, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨f, hf, h1, h0, hb⟩ := H z₀ hz₀
  set s : ℝ := if 0 ≤ z₀.im then -1 else 1 with hs
  set e : ℂ → ℂ := fun z ↦ Complex.exp (I * s * (C + C₂ : ℝ) * (z - z₀)) with he
  have hen : ∀ z, ‖e z‖ ≤ Real.exp ((C + C₂) * |z.im|) * Real.exp (-(C + C₂) * |z₀.im|) := by
    intro z
    rw [he, Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 0 < C + C₂ := by positivity
    simp only [hs]
    split_ifs with h
    · rw [abs_of_nonneg h]; simp; nlinarith [le_abs_self z.im]
    · rw [abs_of_neg (not_le.1 h)]; simp; nlinarith [neg_abs_le z.im]
  have hed : Differentiable ℂ e := by fun_prop
  refine ⟨fun z ↦ f z * e z, hf.mul (memB_of_norm_le hed (K := Real.exp (-(C + C₂) * |z₀.im|))
    (c := C + C₂) fun z ↦ by rw [mul_comm]; exact hen z), by simp [h1, he],
    fun w hw ↦ by simp [h0 w hw], fun d hd hd1 hdw z ↦ ?_⟩
  have h2 := hb d hd hd1 hdw z
  calc ‖f z * e z‖ * Real.exp (-(2 * C + C₂) * |z.im|)
      ≤ ‖f z‖ * (Real.exp ((C + C₂) * |z.im|) * Real.exp (-(C + C₂) * |z₀.im|)) *
        Real.exp (-(2 * C + C₂) * |z.im|) := by rw [norm_mul]; gcongr; exact hen z
    _ = (‖f z‖ * Real.exp (-C * |z.im|)) * Real.exp (-(C + C₂) * |z₀.im|) := by
        rw [show -(2 * C + C₂) * |z.im| = -C * |z.im| + -((C + C₂) * |z.im|) by ring,
          Real.exp_add, Real.exp_neg ((C + C₂) * |z.im|)]
        field_simp
    _ ≤ (B * Real.exp (C * |z₀.im|) / d) * Real.exp (-(C + C₂) * |z₀.im|) := by gcongr
    _ = _ := by
        rw [show -(C + C₂) * |z₀.im| = -C₂ * |z₀.im| + -(C * |z₀.im|) by ring, Real.exp_add,
          Real.exp_neg (C * |z₀.im|)]
        field_simp

/-- Lemma 3 as printed, with the bound `B e^{-C |Im z₀|} / d(z₀, Λ)`, is false: take `Λ = {0}` and
`z₀ → ∞` on the real line.  This concerns the factor `d(z₀, Λ)`; for the exponent see
`lemma3_printed_sign_false`. -/
theorem lemma3_printed_false :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ¬ ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ →
      ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧ (∀ w ∈ Λ, f w = 0) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (-C * |z₀.im|) / infDist z₀ Λ := by
  sorry

/-- **Lemma 4** (p. 6) as printed, for all small `δ`; here `ε` may depend on `Λ` and `δ`. -/
theorem IsInterpolation.exists_lemma4 (h : IsInterpolation Λ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ F : ℂ → ℂ, MemB F ∧ F 0 = 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → ε ≤ ‖F w‖) ∧
        ∀ w ∈ Λ, ‖w‖ < δ → ε * ‖w‖ ≤ ‖F w‖ := by
  obtain ⟨α, c₀, hα, hc₀, hs⟩ := isWeaklySeparated_iff.1 h.isWeaklySeparated
  obtain ⟨c, K, hc, _, H⟩ := lemma4
  refine ⟨min (1 / 20) (c₀ * Real.exp (-α) / 10), by positivity, fun δ hδ hδ₀ ↦ ?_⟩
  have h1 := hδ₀.trans (min_le_left _ _)
  have h2 := hδ₀.trans (min_le_right _ _)
  obtain ⟨F, hF, hu, h0, ha, hb⟩ := H Λ δ hδ h1 (fun a ha b hb hai _ hab ↦ by
    refine le_trans ?_ (hs a ha b hb hab.symm)
    have : c₀ * Real.exp (-α) ≤ c₀ * Real.exp (-α * |a.im|) := by gcongr; nlinarith
    linarith)
  exact ⟨F, memB_of_norm_le hF hu, h0, c * δ, by positivity, ha, fun w hw h ↦
    le_trans (by gcongr; nlinarith) (hb w hw h)⟩

/-- **Theorem 2** (p. 6): a weakly separated union of two interpolation sequences for `𝓑` is an
interpolation sequence for `𝓑`. -/
theorem theorem2 {Λ₁ Λ₂ : Set ℂ} (h₁ : IsInterpolation Λ₁) (h₂ : IsInterpolation Λ₂)
    (h : IsWeaklySeparated (Λ₁ ∪ Λ₂)) : IsInterpolation (Λ₁ ∪ Λ₂) := by
  sorry

end BernsteinAlgebra
