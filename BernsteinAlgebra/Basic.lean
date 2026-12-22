/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Defs
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Bernstein algebra `𝓑`: first properties

This file proves the facts on `𝓑` that the rest of the project uses (pp. 1–3 of Massaneda and
Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra*).

* `𝓑` is closed under the algebra operations, translations and `z ↦ -z`, it is the union of the
  Bernstein spaces (`memB_iff_exists_memBernsteinSpace`) and it contains no nonconstant polynomial
  (`not_memB_polynomial`). The proofs compare the exponential bounds.
* Bounds for `csinc ζ = sin ζ / ζ`, which follow from the mean value inequality.
* Elementary facts on interpolation: free interpolation is interpolation of bounded data
  (`isFreeInterpolation_iff`), interpolation implies free interpolation, and interpolation is
  invariant under subsets, translations and `z ↦ -z`.

See `blueprint/M01_Basic.md`.
-/

open Metric Set Complex Filter Topology
open scoped Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {f g : ℂ → ℂ} {Λ : Set ℂ}

/-! ## Membership in `𝓑` -/

/-- An entire function with `|f(z)| ≤ K e^{c |Im z|}` is in `𝓑`. -/
theorem memB_of_norm_le {K c : ℝ} (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (c * |z.im|)) : MemB f := by
  refine ⟨hf, Real.log (max K 1) + 1, max c 1, ?_, by positivity, fun z ↦ (h z).trans ?_⟩
  · have := Real.log_nonneg (le_max_right K 1)
    linarith
  · have hK : (0 : ℝ) < max K 1 := by positivity
    rw [Real.exp_add, Real.exp_add, Real.exp_log hK]
    gcongr
    · calc K ≤ max K 1 * 1 := by rw [mul_one]; exact le_max_left _ _
        _ ≤ max K 1 * Real.exp 1 := by gcongr; exact Real.one_le_exp zero_le_one
    · exact le_max_left _ _

/-- A function of `𝓑` satisfies `|f(z)| ≤ K e^{c |Im z|}` with `K, c > 0`. -/
theorem MemB.exists_norm_le (hf : MemB f) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (c * |z.im|) := by
  obtain ⟨-, A, B, -, hB, h⟩ := hf
  refine ⟨Real.exp A, B, Real.exp_pos _, hB, fun z ↦ ?_⟩
  rw [← Real.exp_add]
  exact h z

/-- `x e^{-c t} ≤ M` if and only if `x ≤ M e^{c t}`. -/
theorem mul_exp_neg_mul_le_iff {x c t M : ℝ} :
    x * Real.exp (-c * t) ≤ M ↔ x ≤ M * Real.exp (c * t) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]

/-- If `ε e^{-c t} ≤ x` with `ε > 0`, then `x⁻¹ ≤ ε⁻¹ e^{c t}`. -/
theorem inv_le_inv_mul_exp {x ε c t : ℝ} (hε : 0 < ε) (h : ε * Real.exp (-c * t) ≤ x) :
    x⁻¹ ≤ ε⁻¹ * Real.exp (c * t) := by
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  rw [mul_inv, neg_mul, Real.exp_neg, inv_inv]

/-- The constants are in `𝓑`. -/
theorem memB_const (c : ℂ) : MemB fun _ ↦ c := by
  refine memB_of_norm_le (K := ‖c‖) (c := 0) (differentiable_const c) fun z ↦ ?_
  simp

/-- `𝓑` is closed under sums. -/
theorem MemB.add (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z + g z := by
  obtain ⟨K, c, hK, hc, h⟩ := hf.exists_norm_le
  obtain ⟨K', c', hK', hc', h'⟩ := hg.exists_norm_le
  refine memB_of_norm_le (K := K + K') (c := c + c') (hf.1.add hg.1) fun z ↦ ?_
  rw [add_mul K]
  refine (norm_add_le _ _).trans (add_le_add ((h z).trans ?_) ((h' z).trans ?_))
  · gcongr; linarith
  · gcongr; linarith

/-- `𝓑` is closed under differences. -/
theorem MemB.sub (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z - g z := by
  have hneg : MemB fun z ↦ -g z := by
    obtain ⟨K, c, -, -, h⟩ := hg.exists_norm_le
    exact memB_of_norm_le (K := K) (c := c) hg.1.neg fun z ↦ by simpa using h z
  simpa [← sub_eq_add_neg] using hf.add hneg

/-- `𝓑` is closed under products. -/
theorem MemB.mul (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z * g z := by
  obtain ⟨K, c, hK, -, h⟩ := hf.exists_norm_le
  obtain ⟨K', c', -, -, h'⟩ := hg.exists_norm_le
  refine memB_of_norm_le (K := K * K') (c := c + c') (hf.1.mul hg.1) fun z ↦ ?_
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h z) (h' z) (norm_nonneg _) (mul_nonneg hK.le (Real.exp_pos _).le)

/-- `𝓑` is closed under `z ↦ -z`. -/
theorem MemB.comp_neg (hf : MemB f) : MemB fun z ↦ f (-z) := by
  obtain ⟨K, c, -, -, h⟩ := hf.exists_norm_le
  refine memB_of_norm_le (K := K) (c := c) (hf.1.comp differentiable_neg) fun z ↦ ?_
  simpa using h (-z)

/-- `𝓑` is closed under translations. -/
theorem MemB.comp_sub (hf : MemB f) (a : ℂ) : MemB fun z ↦ f (z - a) := by
  obtain ⟨K, c, hK, hc, h⟩ := hf.exists_norm_le
  refine memB_of_norm_le (K := K * Real.exp (c * |a.im|)) (c := c)
    (hf.1.comp (differentiable_id.sub_const a)) fun z ↦ (h (z - a)).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  rw [sub_im, add_comm]
  exact abs_sub _ _

/-- `𝓑` is the union of the Bernstein spaces `B_σ`, `σ > 0` (p. 1). -/
theorem memB_iff_exists_memBernsteinSpace :
    MemB f ↔ ∃ σ : ℝ, 0 < σ ∧ MemBernsteinSpace σ f := by
  constructor
  · intro hf
    obtain ⟨K, c, -, hc, h⟩ := hf.exists_norm_le
    refine ⟨c, hc, hf.1, K, fun z ↦ ?_⟩
    exact mul_exp_neg_mul_le_iff.2 (h z)
  · rintro ⟨σ, -, hf, M, h⟩
    exact memB_of_norm_le (K := M) (c := σ) hf fun z ↦ mul_exp_neg_mul_le_iff.1 (h z)

/-- `𝓑` contains no polynomial that is not constant (p. 3). -/
theorem not_memB_polynomial {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    ¬ MemB fun z ↦ p.eval z := by
  intro h
  obtain ⟨K, c, -, -, h⟩ := h.exists_norm_le
  have h1 : Tendsto (fun x : ℝ ↦ ‖p.eval (x : ℂ)‖) atTop atTop :=
    p.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.1 hp)
      (by simpa only [Complex.norm_real] using tendsto_norm_atTop_atTop)
  obtain ⟨x, hx⟩ := (h1.eventually_gt_atTop K).exists
  have h2 := h (x : ℂ)
  simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at h2
  exact absurd h2 (not_le.2 hx)

/-! ## Entire functions -/

/-- The difference quotient `(f z - f a) / (z - a)` of an entire function is entire. -/
theorem differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn

/-- If `|y - w| ≤ r`, then `|Im y| ≤ |Im w| + r`. -/
theorem abs_im_le_add_of_norm_sub_le {y w : ℂ} {r : ℝ} (h : ‖y - w‖ ≤ r) :
    |y.im| ≤ |w.im| + r := by
  have h1 := (abs_im_le_norm (y - w)).trans h
  rw [sub_im] at h1
  linarith [abs_sub_abs_le_abs_sub y.im w.im]

/-! ## The function `sin ζ / ζ` -/

/-- The entire function `sin ζ / ζ`, with the value `1` at `0`. -/
def csinc (ζ : ℂ) : ℂ :=
  dslope Complex.sin 0 ζ

/-- The value of `sin ζ / ζ` at `0` is `1`. -/
theorem csinc_zero : csinc 0 = 1 := by
  rw [csinc, dslope_same, Complex.deriv_sin, Complex.cos_zero]

/-- The function `sin ζ / ζ` is entire. -/
theorem differentiable_csinc : Differentiable ℂ csinc :=
  differentiable_dslope Complex.differentiable_sin 0

private theorem norm_csinc_le_exp (ζ : ℂ) : ‖csinc ζ‖ ≤ Real.exp |ζ.im| := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [csinc_zero]
  have hs : Convex ℝ (Complex.imLm ⁻¹' Icc (-|ζ.im|) |ζ.im|) :=
    (convex_Icc _ _).linear_preimage _
  have h := hs.norm_image_sub_le_of_norm_deriv_le (f := Complex.sin) (C := Real.exp |ζ.im|)
    (x := 0) (y := ζ) (fun x _ ↦ Complex.differentiable_sin x)
    (fun x hx ↦ by
      rw [Complex.deriv_sin]
      exact (Complex.norm_cos_le_exp_abs_im x).trans (Real.exp_le_exp.2 (abs_le.2 hx)))
    (by simp) (by exact ⟨neg_abs_le _, le_abs_self _⟩)
  rw [Complex.sin_zero, sub_zero, sub_zero] at h
  rw [csinc, dslope_of_ne _ hζ, slope_def_field, Complex.sin_zero, sub_zero, sub_zero, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hζ)]
  exact h

/-- `|sin ζ / ζ|³ ≤ 2 e^{3 |Im ζ|} / (1 + |ζ|³)`. -/
theorem norm_csinc_pow_three_le (ζ : ℂ) :
    ‖csinc ζ‖ ^ 3 ≤ 2 * Real.exp (3 * |ζ.im|) / (1 + ‖ζ‖ ^ 3) := by
  have h1 := norm_csinc_le_exp ζ
  have h2 : ‖ζ‖ * ‖csinc ζ‖ ≤ Real.exp |ζ.im| := by
    have : ζ * csinc ζ = Complex.sin ζ := by
      simpa [csinc] using sub_smul_dslope Complex.sin 0 ζ
    rw [← norm_mul, this]
    exact Complex.norm_sin_le_exp_abs_im ζ
  have h3 : Real.exp (3 * |ζ.im|) = Real.exp |ζ.im| ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [le_div_iff₀ (by positivity), h3, mul_add, mul_one, two_mul, ← mul_pow, mul_comm ‖csinc ζ‖]
  gcongr

/-! ## Interpolation: elementary facts -/

/-- Since `𝓑` is an algebra with unit, `Λ` is a free interpolation sequence if and only if every
bounded sequence is the trace of a function of `𝓑` (p. 2). -/
theorem isFreeInterpolation_iff :
    IsFreeInterpolation Λ ↔ ∀ α : ℂ → ℂ, (∃ M : ℝ, ∀ w ∈ Λ, ‖α w‖ ≤ M) →
      ∃ f : ℂ → ℂ, MemB f ∧ ∀ w ∈ Λ, f w = α w := by
  constructor
  · intro h α hα
    obtain ⟨g, hg, h'⟩ := h _ (memB_const 1) α hα
    exact ⟨g, hg, fun w hw ↦ by rw [h' w hw, mul_one]⟩
  · intro h f hf α hα
    obtain ⟨g, hg, h'⟩ := h α hα
    exact ⟨_, hg.mul hf, fun w hw ↦ by rw [h' w hw]⟩

/-- (a) implies (b) in Theorem A. -/
theorem IsInterpolation.isFreeInterpolation (h : IsInterpolation Λ) : IsFreeInterpolation Λ := by
  refine isFreeInterpolation_iff.2 fun α ⟨M, hM⟩ ↦ h α ⟨1, one_pos, M, fun w hw ↦ ?_⟩
  have h1 : Real.exp (-1 * |w.im|) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [abs_nonneg w.im])
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hM w hw)

/-- A subset of an interpolation sequence is an interpolation sequence. -/
theorem IsInterpolation.mono {Λ' : Set ℂ} (h : IsInterpolation Λ) (hΛ : Λ' ⊆ Λ) :
    IsInterpolation Λ' := by
  rintro v ⟨C, hC, M, hM⟩
  obtain ⟨f, hf, hv⟩ := h (Λ'.indicator v) ⟨C, hC, max M 0, fun w _ ↦ by
    by_cases hw : w ∈ Λ'
    · rw [indicator_of_mem hw]
      exact (hM w hw).trans (le_max_left _ _)
    · simp [indicator_of_notMem hw]⟩
  exact ⟨f, hf, fun w hw ↦ by rw [hv w (hΛ hw), indicator_of_mem hw]⟩

/-- The restriction to `Λ` maps `𝓑` into the space of admissible values (p. 2). -/
theorem MemB.isAdmissible (hf : MemB f) (Λ : Set ℂ) : IsAdmissible Λ f := by
  obtain ⟨-, A, B, -, hB, h⟩ := hf
  refine ⟨B, hB, Real.exp A, fun w _ ↦ ?_⟩
  calc _ ≤ Real.exp (A + B * |w.im|) * Real.exp (-B * |w.im|) := by gcongr; exact h w
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Interpolation is invariant under translations (p. 6). -/
theorem IsInterpolation.image_add (h : IsInterpolation Λ) (a : ℂ) :
    IsInterpolation ((fun w ↦ w + a) '' Λ) := by
  rintro v ⟨C, hC, M, hM⟩
  obtain ⟨f, hf, hv⟩ := h (fun w ↦ v (w + a)) ⟨C, hC, M * Real.exp (C * |a.im|), fun w hw ↦ by
    have h1 := hM _ ⟨w, hw, rfl⟩
    have h2 : |(w + a).im| ≤ |w.im| + |a.im| := by rw [add_im]; exact abs_add_le _ _
    calc ‖v (w + a)‖ * Real.exp (-C * |w.im|)
        ≤ ‖v (w + a)‖ * (Real.exp (-C * |(w + a).im|) * Real.exp (C * |a.im|)) := by
          rw [← Real.exp_add]; gcongr; nlinarith
      _ ≤ _ := by rw [← mul_assoc]; gcongr⟩
  refine ⟨_, hf.comp_sub a, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  simpa using hv w hw

/-- The symmetry `z ↦ -z`, which exchanges the two half-planes. -/
theorem IsInterpolation.neg (h : IsInterpolation Λ) : IsInterpolation (-Λ) := by
  rintro v ⟨C, hC, M, hM⟩
  obtain ⟨f, hf, hv⟩ := h (fun w ↦ v (-w)) ⟨C, hC, M, fun w hw ↦ by
    simpa using hM (-w) (by simpa using hw)⟩
  exact ⟨_, hf.comp_neg, fun w hw ↦ by simpa using hv (-w) (Set.mem_neg.1 hw)⟩

end BernsteinAlgebra
