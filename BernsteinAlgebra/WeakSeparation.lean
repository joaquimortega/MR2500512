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
  constructor
  · rintro ⟨α, ε, hα, hε, h⟩
    refine ⟨α, ε, hα, hε, fun w hw w' hw' hne ↦ le_of_not_gt fun hlt ↦ ?_⟩
    have hmem : w' ∈ ball w (ε * Real.exp (-α * |w.im|)) := by rwa [mem_ball_iff_norm']
    exact disjoint_left.1 (h hw hw' hne.symm) hmem (mem_ball_self (by positivity))
  · rintro ⟨α, c, hα, hc, h⟩
    refine ⟨α, c / 2, hα, half_pos hc, fun w hw w' hw' hne ↦ disjoint_left.2 fun x hx hx' ↦ ?_⟩
    have h1 := h w hw w' hw' hne.symm
    have h2 := h w' hw' w hw hne
    rw [norm_sub_rev] at h2
    rw [mem_ball_iff_norm'] at hx hx'
    have h3 := norm_sub_le_norm_sub_add_norm_sub w x w'
    rw [norm_sub_rev x w'] at h3
    linarith

theorem IsWeaklySeparated.mono {Λ' : Set ℂ} (h : IsWeaklySeparated Λ) (hΛ : Λ' ⊆ Λ) :
    IsWeaklySeparated Λ' := by
  obtain ⟨α, ε, hα, hε, h⟩ := h
  exact ⟨α, ε, hα, hε, h.subset hΛ⟩

/-- A weakly separated sequence is discrete. -/
theorem IsWeaklySeparated.isDiscreteSeq (h : IsWeaklySeparated Λ) : IsDiscreteSeq Λ := by
  obtain ⟨α, c, hα, hc, h⟩ := isWeaklySeparated_iff.1 h
  intro r
  set ρ := c * Real.exp (-α * r) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨t, -, ht, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) r) (half_pos hρ0)
  refine (ht.biUnion (t := fun x ↦ Λ ∩ closedBall (0 : ℂ) r ∩ ball x (ρ / 2))
    fun x _ ↦ Set.Subsingleton.finite ?_).subset fun w hw ↦ ?_
  · rintro w ⟨⟨hw, hwr⟩, hwx⟩ w' ⟨⟨hw', -⟩, hwx'⟩
    by_contra hne
    have h1 := h w hw w' hw' (Ne.symm hne)
    have h2 : ρ ≤ c * Real.exp (-α * |w.im|) := by
      have h3 : |w.im| ≤ r := (abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hwr)
      rw [hρ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le
      exact mul_le_mul_of_nonpos_left h3 (neg_nonpos.2 hα.le)
    rw [mem_ball, dist_eq_norm] at hwx hwx'
    have h4 := norm_sub_le_norm_sub_add_norm_sub w x w'
    rw [norm_sub_rev x w'] at h4
    linarith
  · obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcov hw.2)
    exact mem_iUnion₂.2 ⟨x, hx, hw, hwx⟩

/-- **Lemma 1 (i)** (p. 4): condition (c) of Theorem A implies weak separation. -/
theorem lemma1_i (h : HasPeakFunctions Λ) : IsWeaklySeparated Λ := by
  obtain ⟨A, B, C, hA, hB, hC, h⟩ := h
  refine isWeaklySeparated_iff.2 ⟨B + C, min 1 (A⁻¹ * Real.exp (-(2 * C))), add_pos hB hC,
    lt_min one_pos (by positivity), fun w hw w' hw' hne ↦ ?_⟩
  obtain ⟨f, hf, hfw, hf0, hfb⟩ := h w hw
  rcases le_or_gt ‖w - w'‖ 1 with hle | hlt
  swap
  · refine ((mul_le_of_le_one_left (Real.exp_pos _).le (min_le_left _ _)).trans ?_).trans hlt.le
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  set M := A * Real.exp (B * |w.im|) * Real.exp (C * (|w.im| + 2)) with hM
  have hderiv : ∀ x ∈ closedBall w 1, ‖deriv f x‖ ≤ M := fun x hx ↦ by
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (c := x) (R := 1) (C := M)
      one_pos hf.1.diffContOnCl fun y hy ↦ by
        have h1 : |y.im| ≤ |w.im| + 2 := by
          have h2 : ‖y - w‖ ≤ 2 := by
            have := norm_sub_le_norm_sub_add_norm_sub y x w
            rw [mem_sphere_iff_norm] at hy
            rw [mem_closedBall_iff_norm] at hx
            linarith
          have h3 := (abs_im_le_norm (y - w)).trans h2
          rw [sub_im] at h3
          linarith [abs_sub_abs_le_abs_sub y.im w.im]
        have h4 := hfb y
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h4
        refine h4.trans ?_
        rw [hM]
        gcongr
    rwa [div_one] at this
  have hmv := (convex_closedBall w 1).norm_image_sub_le_of_norm_deriv_le (f := f) (C := M)
    (x := w') (y := w) (fun x _ ↦ hf.1 x) hderiv
    (by rwa [mem_closedBall_iff_norm']) (mem_closedBall_self zero_le_one)
  rw [hfw, hf0 w' hw' hne, sub_zero, norm_one] at hmv
  have hM' : M = A * Real.exp (2 * C) * Real.exp ((B + C) * |w.im|) := by
    rw [hM, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans ?_
  have hi : A⁻¹ * Real.exp (-(2 * C)) * Real.exp (-(B + C) * |w.im|) = M⁻¹ := by
    rw [hM', neg_mul, Real.exp_neg, Real.exp_neg, mul_inv, mul_inv]
  rw [hi, inv_le_iff_one_le_mul₀' (by positivity)]
  exact hmv

private theorem inv_one_add_rpow_le {a b β : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : b ≤ a + 1) : 1 / (1 + a ^ β) / 3 ^ β ≤ (1 + b) ^ (-β) := by
  rw [Real.rpow_neg (by positivity), div_div, one_div]
  refine inv_anti₀ (by positivity) ?_
  have : (1 : ℝ) ≤ 3 ^ β := Real.one_le_rpow (by norm_num) hβ
  rcases le_total a 1 with h1 | h1
  · calc (1 + b) ^ β ≤ 3 ^ β := by gcongr; linarith
      _ ≤ (1 + a ^ β) * 3 ^ β :=
        le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · calc (1 + b) ^ β ≤ (a * 3) ^ β := by gcongr; linarith
      _ = a ^ β * 3 ^ β := Real.mul_rpow ha (by norm_num)
      _ ≤ (1 + a ^ β) * 3 ^ β := by gcongr; linarith

/-- **Lemma 1 (ii)** (p. 4), for a weakly separated sequence: there is `C > 0` such that
`sup_z ∑_λ e^{-C |Im λ|} / (1 + |z - λ|^β) < ∞` for all `β > 2`. -/
theorem lemma1_ii (h : IsWeaklySeparated Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 2 < β → ∃ K : ℝ≥0, ∀ z : ℂ,
      ∑' w : Λ, ENNReal.ofReal (Real.exp (-C * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ β)) ≤ K := by
  have := h.isDiscreteSeq.countable.to_subtype
  obtain ⟨α, ε₀, hα, hε₀, hdis⟩ := h
  set ε := min ε₀ 1
  have hε0 : 0 < ε := lt_min hε₀ one_pos
  set δ : Λ → ℝ := fun w ↦ ε * Real.exp (-α * |(w : ℂ).im|) with hδ
  have hδ0 : ∀ w, 0 < δ w := fun w ↦ by positivity
  have hδ1 : ∀ w, δ w ≤ 1 := fun w ↦
    (mul_le_of_le_one_left (Real.exp_pos _).le (min_le_right _ _)).trans
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))
  have hpd : Pairwise (Function.onFun Disjoint fun w : Λ ↦ ball (w : ℂ) (δ w)) := by
    intro w w' hne
    refine (hdis w.property w'.property (Subtype.coe_injective.ne hne)).mono ?_ ?_ <;>
      exact ball_subset_ball (by simp only [hδ]; gcongr; exact min_le_left _ _)
  refine ⟨2 * α, by positivity, fun β hβ ↦ ?_⟩
  set g : ℂ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 + ‖x‖) ^ (-β))
  have hI : ∫⁻ x, g x ≠ ∞ := (finite_integral_one_add_norm (μ := (volume : Measure ℂ)) (r := β)
    (by rw [Complex.finrank_real_complex]; exact_mod_cast hβ)).ne
  set D : ℝ≥0∞ := ENNReal.ofReal (3 ^ β / (Real.pi * ε ^ 2)) with hD
  refine ⟨(D * ∫⁻ x, g x).toNNReal, fun z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)]
  have hterm : ∀ w : Λ, ENNReal.ofReal
      (Real.exp (-(2 * α) * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ β)) ≤
      D * ∫⁻ ζ in ball (w : ℂ) (δ w), g (z - ζ) := fun w ↦ by
    set t := Real.exp (-(2 * α) * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ β) with ht
    have hpt : ∀ ζ ∈ ball (w : ℂ) (δ w),
        ENNReal.ofReal (1 / (1 + ‖z - w‖ ^ β) / 3 ^ β) ≤ g (z - ζ) := fun ζ hζ ↦ by
      refine ENNReal.ofReal_le_ofReal (inv_one_add_rpow_le (by linarith) (norm_nonneg _)
        (norm_nonneg _) ?_)
      have h1 := norm_sub_le_norm_sub_add_norm_sub z w ζ
      rw [mem_ball_iff_norm'] at hζ
      linarith [hδ1 w]
    have hint := setLIntegral_mono' (μ := volume) measurableSet_ball hpt
    rw [setLIntegral_const, Complex.volume_ball] at hint
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hint D)
    have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hD, hpi, ← ENNReal.ofReal_pow (hδ0 w).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsq : δ w ^ 2 = ε ^ 2 * Real.exp (-(2 * α) * |(w : ℂ).im|) := by
      simp only [hδ]
      rw [mul_pow, ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [ht, hsq]
    field_simp
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun _ ↦ measurableSet_ball) hpd]
  refine mul_le_mul_right ?_ D
  exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_sub_left_eq_self (μ := volume) g z)

/-- For `F ∈ 𝓑` with `|F(z)| ≤ K e^{c |Im z|}` and `F(a) = 0`:
`|F(z) / (z - a)| ≤ K e^{2 c} e^{c |Im z|}`. -/
theorem norm_dslope_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {K c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (c * |z.im|)) {a : ℂ} (ha : F a = 0) (z : ℂ) :
    ‖dslope F a z‖ ≤ K * Real.exp (2 * c) * Real.exp (c * |z.im|) := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hd : Differentiable ℂ (dslope F a) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2 hF.differentiableOn
  have hfar : ∀ y : ℂ, 1 ≤ ‖y - a‖ → ‖dslope F a y‖ ≤ ‖F y‖ := fun y hy ↦ by
    have hne : y ≠ a := by
      rintro rfl
      norm_num at hy
    rw [dslope_of_ne _ hne, slope_def_field, ha, sub_zero, norm_div]
    exact div_le_self (norm_nonneg _) hy
  rw [mul_assoc, ← Real.exp_add]
  rcases le_or_gt 1 ‖z - a‖ with hz | hz
  · refine (hfar z hz).trans ((h z).trans ?_)
    gcongr
    linarith
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball a 1) isBounded_ball
    hd.diffContOnCl (fun y hy ↦ ?_) (subset_closure (mem_ball_iff_norm.2 hz))
  rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm] at hy
  refine (hfar y hy.ge).trans ((h y).trans ?_)
  have h1 : ‖y - z‖ ≤ 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub y a z
    rw [norm_sub_rev a z] at this
    linarith
  have h2 := (abs_im_le_norm (y - z)).trans h1
  rw [sub_im] at h2
  have h3 : |y.im| ≤ 2 + |z.im| := by linarith [abs_sub_abs_le_abs_sub y.im z.im]
  gcongr
  calc c * |y.im| ≤ c * (2 + |z.im|) := by gcongr
    _ = 2 * c + c * |z.im| := by ring

/-- (d) implies (c) in Theorem A, with `f_λ(z) = F(z) / (F'(λ) (z - λ))`. -/
theorem HasGeneratingFunction.hasPeakFunctions (h : HasGeneratingFunction Λ) :
    HasPeakFunctions Λ := by
  obtain ⟨F, hF, ε, C, hε, hC, h0, hd⟩ := h
  obtain ⟨K, c, hK, hc, h⟩ := hF.exists_norm_le
  refine ⟨ε⁻¹ * K * Real.exp (2 * c), C, c, by positivity, hC, hc, fun w hw ↦ ?_⟩
  have hlow : 0 < ε * Real.exp (-C * |w.im|) := by positivity
  have hder : deriv F w ≠ 0 := norm_pos_iff.1 (hlow.trans_le (hd w hw))
  have hinv : ‖(deriv F w)⁻¹‖ ≤ ε⁻¹ * Real.exp (C * |w.im|) := by
    rw [norm_inv]
    refine (inv_anti₀ hlow (hd w hw)).trans_eq ?_
    rw [mul_inv, neg_mul, Real.exp_neg, inv_inv]
  have hbound : ∀ z : ℂ, ‖(deriv F w)⁻¹ * dslope F w z‖ ≤
      ε⁻¹ * K * Real.exp (2 * c) * Real.exp (C * |w.im|) * Real.exp (c * |z.im|) := fun z ↦ by
    rw [norm_mul]
    refine (mul_le_mul hinv (norm_dslope_le hF.1 hc.le h (h0 w hw) z) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have hds : Differentiable ℂ (dslope F w) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope univ_mem).2 hF.1.differentiableOn
  refine ⟨fun z ↦ (deriv F w)⁻¹ * dslope F w z,
    memB_of_norm_le (hds.const_mul _) hbound, ?_, fun w' hw' hne ↦ ?_, fun z ↦ ?_⟩
  · simp only [dslope_same]
    exact inv_mul_cancel₀ hder
  · simp only [dslope_of_ne _ hne, slope_def_field, h0 w' hw', h0 w hw, sub_zero, zero_div,
      mul_zero]
  · rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hbound z

end BernsteinAlgebra
