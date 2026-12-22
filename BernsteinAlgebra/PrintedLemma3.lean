/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Example

/-!
# The sign of the exponent in Lemma 3

Lemma 3 (ii) of Massaneda and Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra*, is
printed (p. 6) with the same constant `C` in the two exponents,
`sup_z |f(z)| e^{-C |Im z|} ≤ B e^{-C |Im z₀|} / d(z₀, Λ)`. This is false also with
`min(1, d(z₀, Λ))` (`lemma3_printed_sign_false`): for `Λ = {2^k i}`, a part of the example of
p. 4, and `z₀ = 2^k i + 1`, Schwarz's lemma applied to `f(z) e^{i C (z - 2^k i)}` gives `2^k ≤ B`.

See `blueprint/M05_Union.md`.
-/

open Metric Set Complex

@[expose] public noncomputable section

namespace BernsteinAlgebra

/-- If an entire `f` vanishes at `i y`, is `1` at `i y + 1` and satisfies the printed bound with
`z₀` at height `y > 1`, then `y ≤ B` (Schwarz's lemma). -/
private theorem sign_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B C y : ℝ} (hy : 1 < y)
    (h0 : f (y * I) = 0) (h1 : f (y * I + 1) = 1)
    (h : ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (-C * y)) : y ≤ B := by
  set g : ℂ → ℂ := fun z ↦ f z * Complex.exp (I * C * (z - y * I)) with hgdef
  have hg : Differentiable ℂ g := by fun_prop
  have hgn : ∀ z : ℂ, ‖g z‖ = ‖f z‖ * Real.exp (-C * z.im) * Real.exp (C * y) := by
    intro z
    simp only [hgdef, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im]
    ring
  have hB : ∀ z ∈ ball ((y : ℂ) * I) y, ‖g z‖ ≤ B := by
    intro z hz
    have him : 0 < z.im := by
      rw [mem_ball, dist_eq_norm] at hz
      have := (Complex.abs_im_le_norm _).trans_lt hz
      rw [sub_im, im_ofReal_mul, I_im, mul_one] at this
      linarith [(abs_lt.mp this).1]
    have := h z
    rw [abs_of_pos him] at this
    rw [hgn]
    calc _ ≤ B * Real.exp (-C * y) * Real.exp (C * y) := by gcongr
      _ = B := by rw [mul_assoc, ← Real.exp_add]; simp
  have g0 : g (y * I) = 0 := by simp [hgdef, h0]
  have hmem : (y * I + 1 : ℂ) ∈ ball ((y : ℂ) * I) y := by simp [hy]
  have : 0 ≤ B := (norm_nonneg _).trans (hB _ hmem)
  have S := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := g) (c := y * I) (R₁ := y)
    (R₂ := B) hg.differentiableOn
    (fun z hz ↦ by rw [g0, mem_closedBall, dist_zero_right]; exact hB z hz) hmem
  have n1 : ‖g (y * I + 1)‖ = 1 := by
    rw [hgn, h1]; simp [← Real.exp_add]
  rw [g0, dist_zero_right, n1, dist_eq_norm] at S
  simp only [add_sub_cancel_left, norm_one, mul_one] at S
  rwa [le_div_iff₀ (by linarith), one_mul] at S

/-- The printed exponent in Lemma 3 (ii) is false also with `min (1, d(z₀, Λ))`: take
`Λ = {2^k i}` and `z₀ = 2^k i + 1`. -/
theorem lemma3_printed_sign_false :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ¬ ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ →
      ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧ (∀ w ∈ Λ, f w = 0) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤
          B * Real.exp (-C * |z₀.im|) / min 1 (infDist z₀ Λ) := by
  refine ⟨range fun k : ℕ ↦ (((2 : ℝ) ^ k : ℝ) : ℂ) * I, isInterpolation_dyadicExample.mono ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k, 0, by push_cast; ring⟩
  · rintro ⟨B, C, -, -, H⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max B 1) (one_lt_two (α := ℝ))
    set y : ℝ := 2 ^ k
    have hre : ∀ w ∈ range fun k : ℕ ↦ (((2 : ℝ) ^ k : ℝ) : ℂ) * I, 1 ≤ ‖(y * I + 1 : ℂ) - w‖ := by
      rintro _ ⟨j, rfl⟩
      have := Complex.abs_re_le_norm ((y * I + 1 : ℂ) - ((2 : ℝ) ^ j : ℝ) * I)
      simp only [sub_re, add_re, re_ofReal_mul, I_re, mul_zero, one_re, zero_add, sub_zero,
        abs_one] at this
      exact this
    have hd : 1 ≤ infDist (y * I + 1 : ℂ) (range fun k : ℕ ↦ (((2 : ℝ) ^ k : ℝ) : ℂ) * I) := by
      rw [le_infDist (range_nonempty _)]
      intro w hw; rw [dist_eq_norm]; exact hre w hw
    obtain ⟨f, hf, h1, h0, hb⟩ := H (y * I + 1) (fun h ↦ by
      have := hre _ h; rw [sub_self, norm_zero] at this; linarith)
    rw [min_eq_left hd] at hb
    have hy1 : 1 < y := (le_max_right _ _).trans_lt hk
    have := sign_bound hf.1 (B := B) (C := C) hy1 (h0 _ ⟨k, rfl⟩) h1 (fun z ↦ by
      have h := hb z
      simp only [add_im, im_ofReal_mul, I_im, mul_one, one_im, add_zero, div_one] at h
      rwa [abs_of_pos (by linarith : 0 < y)] at h)
    linarith [le_max_left B 1]

end BernsteinAlgebra
