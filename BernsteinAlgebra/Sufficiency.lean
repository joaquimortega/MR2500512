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

## Implementation notes

* NOTEBOOK. The paper takes `Λ₀ = Λ ∩ {|Im z| < 1}` (p. 8) and loses the points with
  `|Im λ| = 1`; here `|Im z| ≤ 1`.  It compares the upper density with the type `σ`; the condition
  of [OS99, Theorem 1] is `D⁺(Λ) < σ / π`.  On p. 9, `|F'(λ)| = |g(0)|` should read `|g(λ)|`.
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
  rcases le_or_gt m 0 with hm0 | hm0
  · exact hm0.trans (norm_nonneg _)
  set g := dslope F a with hgdef
  have hg : Differentiable ℂ g := differentiableOn_univ.1
    ((differentiableOn_dslope univ_mem).2 hF.differentiableOn)
  have hga : g a = deriv F a := dslope_same F a
  have hgz : ∀ z, z ≠ a → g z = F z / (z - a) := fun z hz ↦ by
    rw [hgdef, dslope_of_ne F hz, slope_def_field, ha, sub_zero]
  have hgne : ∀ z ∈ closedBall a δ, g z ≠ 0 := fun z hz ↦ by
    rcases eq_or_ne z a with rfl | hza
    · rwa [hga]
    · rw [hgz z hza]
      exact div_ne_zero (fun h ↦ hza (h0 z hz h)) (sub_ne_zero.2 hza)
  have hinv : DiffContOnCl ℂ g⁻¹ (ball a δ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball a hδ.ne']
    exact hg.differentiableOn.inv hgne
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz ↦ by
      rw [frontier_ball a hδ.ne'] at hz
      have hzn : ‖z - a‖ = δ := mem_sphere_iff_norm.1 hz
      have hza : z ≠ a := by
        rintro rfl
        simp [hδ.ne] at hzn
      rw [Pi.inv_apply, norm_inv]
      refine inv_anti₀ hm0 ?_
      rw [hgz z hza, norm_div, hzn, le_div_iff₀ hδ]
      exact hm z hz) (subset_closure (mem_ball_self hδ))
  rw [Pi.inv_apply, norm_inv, hga] at key
  exact (inv_le_inv₀ (norm_pos_iff.2 ha') hm0).1 key

/-- The sequence `Λ₊` is an interpolation sequence (p. 9). -/
theorem isInterpolation_of_one_lt_im (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hi : ConditionI Λ) (hii : ConditionII Λ) : IsInterpolation Λ := by
  refine ((theoremA Λ).out 4 1).1 ?_
  obtain ⟨F, N, c, K', hN, hc, _, hF, hFb, hF0, hFz, hFl⟩ := exists_upper_generating hup hii
  obtain ⟨K, hK, hBl⟩ := exists_norm_blaschkeProd_ge h hup hi hii
  obtain ⟨α, c₀, hα, hc₀, hs⟩ := isWeaklySeparated_iff.1 (hi.isWeaklySeparated h)
  refine ⟨F, memB_of_norm_le hF hFb, c, K, hc, hK, fun w hw ↦ (hF0 w hw).1, fun a haΛ ↦ ?_⟩
  have haim : 1 < a.im := hup a haΛ
  have habs : |a.im| = a.im := abs_of_pos (one_pos.trans haim)
  rw [habs]
  set δ := 1 / 2 * (min 1 c₀ * Real.exp (-α * a.im)) with hδdef
  have hδ : 0 < δ := by
    have : 0 < min 1 c₀ := lt_min one_pos hc₀
    positivity
  have hδ2 : δ ≤ 1 / 2 := by
    have : min 1 c₀ * Real.exp (-α * a.im) ≤ 1 := (mul_le_of_le_one_right
      (lt_min one_pos hc₀).le (Real.exp_le_one_iff.2 (by nlinarith))).trans (min_le_left _ _)
    linarith
  have hfar : ∀ z ∈ closedBall a δ, ∀ w ∈ Λ, w ≠ a → ‖a - w‖ ≤ 2 * ‖z - w‖ := by
    intro z hz w hw hne
    have h1 := hs a haΛ w hw hne
    rw [habs] at h1
    have h2 : min 1 c₀ * Real.exp (-α * a.im) ≤ c₀ * Real.exp (-α * a.im) := by
      gcongr; exact min_le_right _ _
    have h3 : ‖a - z‖ ≤ δ := by rw [norm_sub_rev]; exact mem_closedBall_iff_norm.1 hz
    linarith [norm_sub_le_norm_sub_add_norm_sub a z w]
  have him : ∀ z ∈ closedBall a δ, 1 / 2 ≤ z.im := by
    intro z hz
    have h1 := (abs_im_le_norm (z - a)).trans ((mem_closedBall_iff_norm.1 hz).trans hδ2)
    rw [sub_im] at h1
    linarith [(abs_le.1 h1).1]
  have low : ∀ z ∈ closedBall a δ, c * Real.exp (-K * a.im) * ‖z - a‖ ≤ ‖F z‖ := by
    intro z hz
    have h1 := hBl a haΛ z ((mem_closedBall_iff_norm.1 hz).trans hδ2) (hfar z hz)
    have h2 : 1 ≤ Real.exp (N * z.im) := Real.one_le_exp (by nlinarith [him z hz])
    refine le_trans ?_ (hFl z (him z hz))
    calc c * Real.exp (-K * a.im) * ‖z - a‖ = c * 1 * (‖z - a‖ * Real.exp (-K * a.im)) := by
          ring
      _ ≤ _ := by gcongr
  refine le_norm_deriv_of_le_on_sphere hF hδ (hF0 a haΛ).1 (hF0 a haΛ).2 (fun z hz h0 ↦ ?_)
    (fun z hz ↦ ?_)
  · have hzΛ : z ∈ Λ := hFz z (by linarith [him z hz]) h0
    by_contra hne
    have h1 := hfar z hz z hzΛ hne
    rw [sub_self, norm_zero, mul_zero] at h1
    exact hne (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  · have h1 := low z (sphere_subset_closedBall hz)
    rwa [mem_sphere_iff_norm.1 hz] at h1

/-- A sequence in the strip `|Im z| ≤ 1` satisfying condition (i) is uniformly separated. -/
private lemma exists_separation (h : IsDiscreteSeq Λ) (hs : ∀ w ∈ Λ, |w.im| ≤ 1)
    (hi : ConditionI Λ) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ := by
  obtain ⟨C, hC, H⟩ := hi
  refine ⟨Real.exp (-(2 * C)), Real.exp_pos _, fun a ha b hb hab ↦ ?_⟩
  have hr : 1 ≤ |a.im| + 1 := le_add_of_nonneg_left (abs_nonneg _)
  have hδ1 : Real.exp (-(2 * C)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hab0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  rcases le_or_gt ‖a - b‖ (|a.im| + 1) with hle | hlt
  · have h1 := sum_log_le_integratedCountingFun h ha hr (s := {b}) (by
      simpa using ⟨hb, hab.symm, hle⟩)
    rw [Finset.sum_singleton] at h1
    have h2 : Real.log ((|a.im| + 1) / ‖a - b‖) ≤ 2 * C :=
      (h1.trans (H a ha)).trans (by nlinarith [hs a ha])
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hab0] at h2
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    exact hr.trans h2
  · linarith

/-- A sequence in the strip `|Im z| ≤ 1` satisfying condition (i) has at most `T r` points in a
rectangle of length `r ≥ 1`. -/
private lemma exists_count (h : IsDiscreteSeq Λ) (hs : ∀ w ∈ Λ, |w.im| ≤ 1)
    (hi : ConditionI Λ) : ∃ T : ℝ, 0 < T ∧ ∀ t r A : ℝ, 1 ≤ r →
      ((Λ ∩ OCS.rect t r A).encard : ℝ≥0∞) ≤ ENNReal.ofReal (T * r) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_separation h hs hi
  have := Real.pi_pos
  refine ⟨4 * (1 + δ) * (4 + δ) / (Real.pi * δ ^ 2), by positivity, fun t r A hr ↦ ?_⟩
  have hsub : Λ ∩ OCS.rect t r A ⊆ Λ ∩ OCS.rect t r 2 := fun w hw ↦
    ⟨hw.1, hw.2.1, hw.2.2.1, (hs w hw.1).trans_lt one_lt_two⟩
  refine (ENat.toENNReal_mono (encard_le_encard hsub)).trans
    ((OCS.encard_inter_rect_le hδ hsep t r 2).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : r + δ ≤ (1 + δ) * r := by nlinarith
  calc 4 * (r + δ) * (2 * 2 + δ) ≤ 4 * ((1 + δ) * r) * (2 * 2 + δ) := by gcongr
    _ = _ := by ring

/-- The bound for the upper density of a sequence in the strip `|Im z| ≤ 1`. -/
private lemma exists_upperDensity_le (h : IsDiscreteSeq Λ) (hs : ∀ w ∈ Λ, |w.im| ≤ 1)
    (hi : ConditionI Λ) : ∃ T : ℝ, 0 < T ∧ upperDensity Λ ≤ ENNReal.ofReal T := by
  obtain ⟨T, hT, H⟩ := exists_count h hs hi
  refine ⟨T, hT, iSup_le fun A ↦ limsup_le_of_le (h := eventually_atTop.2 ⟨1, fun r hr ↦ ?_⟩)⟩
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hT.le]
  exact iSup_le fun t ↦ H t r A hr

/-- The sequence `Λ₀` has finite upper density (p. 8). -/
theorem upperDensity_ne_top_of_abs_im_le_one (h : IsDiscreteSeq Λ)
    (hs : ∀ w ∈ Λ, |w.im| ≤ 1) (hi : ConditionI Λ) : upperDensity Λ ≠ ⊤ := by
  obtain ⟨T, -, hT⟩ := exists_upperDensity_le h hs hi
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT

/-- The sequence `Λ₀` is interpolating for `B_σ` if `σ / π` is greater than its density (p. 8;
the paper compares the density with `σ`). -/
theorem isBernsteinInterpolating_of_abs_im_le_one (h : IsDiscreteSeq Λ)
    (hs : ∀ w ∈ Λ, |w.im| ≤ 1) (hi : ConditionI Λ) {σ : ℝ} (hσ : 0 < σ)
    (hd : upperDensity Λ < ENNReal.ofReal (σ / Real.pi)) : IsBernsteinInterpolating σ Λ := by
  obtain ⟨δ, hδ, hsep⟩ := exists_separation h hs hi
  obtain ⟨T, _, hcount⟩ := exists_count h hs hi
  rw [isBernsteinInterpolating_iff hσ.le]
  refine OCS.theorem1_sufficiency hσ Λ ⟨δ / (3 + δ), by positivity, fun a ha b hb hab ↦ ?_⟩
    ⟨(max ((2 / δ + 1) ^ 2) (2 * T)).toNNReal, fun x r hr ↦ ?_⟩ (upperDensity_eq ▸ hd)
  · have ht := hsep a ha b hb hab
    have hb2 : ‖b - conj b‖ ≤ 2 := by
      rw [sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul,
        abs_two]
      linarith [hs b hb]
    have h1 : ‖a - conj b‖ ≤ ‖a - b‖ + 2 :=
      (norm_sub_le_norm_sub_add_norm_sub a b (conj b)).trans (by linarith)
    rw [OCS.sigmaDist, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le]
  · have hterm : ∀ w : ↥(Λ ∩ ball (x : ℂ) r),
        ENNReal.ofReal |(w : ℂ).im| ≤ ENNReal.ofReal (min r 1) := fun w ↦ by
      refine ENNReal.ofReal_le_ofReal (le_min ?_ (hs w w.property.1))
      have h1 := (abs_im_le_norm ((w : ℂ) - x)).trans_lt (mem_ball_iff_norm.1 w.property.2)
      rw [sub_im, ofReal_im, sub_zero] at h1
      exact h1.le
    refine (tsum_le_tsum hterm).trans ?_
    have hconst : ∑' _ : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal (min r 1) =
        ((Λ ∩ ball (x : ℂ) r).encard : ℝ≥0∞) * ENNReal.ofReal (min r 1) :=
      ENNReal.tsum_set_const _ _
    rw [hconst, ← ENNReal.ofReal.eq_def]
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [min_eq_left hr1]
      refine mul_le_mul_left ((OCS.encard_inter_ball_le hδ hsep _ _).trans
        (ENNReal.ofReal_le_ofReal ?_)) _
      refine le_trans ?_ (le_max_left _ _)
      gcongr
      linarith
    · rw [min_eq_right hr1.le, ENNReal.ofReal_one, mul_one]
      have hsub : Λ ∩ ball (x : ℂ) r ⊆ Λ ∩ OCS.rect (x - r) (2 * r) 2 := by
        intro w hw
        have h1 := mem_ball_iff_norm.1 hw.2
        have h2 := (abs_re_le_norm (w - x)).trans_lt h1
        rw [sub_re, ofReal_re, abs_lt] at h2
        exact ⟨hw.1, by linarith, by linarith, (hs w hw.1).trans_lt one_lt_two⟩
      refine (ENat.toENNReal_mono (encard_le_encard hsub)).trans
        ((hcount (x - r) (2 * r) 2 (by linarith)).trans ?_)
      change _ ≤ ENNReal.ofReal (max ((2 / δ + 1) ^ 2) (2 * T)) * ENNReal.ofReal r
      rw [← ENNReal.ofReal_mul (le_max_of_le_left (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, mul_comm T 2]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

/-- The sequence `Λ₀` is an interpolation sequence, by Theorem 1 of [OS99] (p. 8). -/
theorem isInterpolation_of_abs_im_le_one (h : IsDiscreteSeq Λ) (hs : ∀ w ∈ Λ, |w.im| ≤ 1)
    (hi : ConditionI Λ) : IsInterpolation Λ := by
  obtain ⟨T, hT, hd⟩ := exists_upperDensity_le h hs hi
  have hπ := Real.pi_pos
  set σ := Real.pi * (T + 1) with hσdef
  have hσ : 0 < σ := by positivity
  have hB := isBernsteinInterpolating_of_abs_im_le_one h hs hi hσ (hd.trans_lt (by
    rw [hσdef, mul_div_cancel_left₀ _ hπ.ne']
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one T)))
  rintro v ⟨C, hC, M, hM⟩
  obtain ⟨f, hf, hfv⟩ := hB v ⟨max M 0 * Real.exp C, fun w hw ↦ by
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg w.im]))).trans ?_
    have h1 := (hM w hw).trans (le_max_left M 0)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_right _ _))
    exact mul_le_of_le_one_right hC.le (hs w hw)⟩
  exact ⟨f, memB_iff_exists_memBernsteinSpace.2 ⟨σ, hσ, hf⟩, hfv⟩

/-- **Theorem B** (p. 4).  A discrete sequence `Λ` is an interpolation sequence for `𝓑` if and only
if it satisfies conditions (i) and (ii).  The assumption `Λ ∩ ℝ = ∅` of the paper is not
needed.  Discreteness cannot be omitted: for `Λ = {1/n}` both conditions hold with the
conventions of Lean for integrals that diverge. -/
theorem theoremB (h : IsDiscreteSeq Λ) :
    IsInterpolation Λ ↔ ConditionI Λ ∧ ConditionII Λ := by
  constructor
  · intro hI
    have hp := ((theoremA Λ).out 1 3).1 hI
    exact ⟨hp.conditionI, hp.conditionII⟩
  rintro ⟨hi, hii⟩
  set P := Λ ∩ {z : ℂ | 1 < z.im} with hP
  set Z := Λ ∩ {z : ℂ | |z.im| ≤ 1} with hZ
  set Q := (-Λ) ∩ {z : ℂ | 1 < z.im} with hQ
  have hPi : IsInterpolation P := isInterpolation_of_one_lt_im (h.mono inter_subset_left)
    (fun w hw ↦ hw.2) (hi.mono h inter_subset_left) (hii.mono inter_subset_left)
  have hZi : IsInterpolation Z := isInterpolation_of_abs_im_le_one (h.mono inter_subset_left)
    (fun w hw ↦ hw.2) (hi.mono h inter_subset_left)
  have hQi : IsInterpolation Q := isInterpolation_of_one_lt_im (h.neg.mono inter_subset_left)
    (fun w hw ↦ hw.2) (hi.neg.mono h.neg inter_subset_left) (hii.neg.mono inter_subset_left)
  have hws := hi.isWeaklySeparated h
  have hsplit : Λ = P ∪ Z ∪ -Q := by
    ext w
    simp only [hP, hZ, hQ, mem_union, mem_inter_iff, Set.mem_neg, neg_neg, mem_ofPred_eq, neg_im]
    constructor
    · intro hw
      rcases lt_or_ge 1 w.im with h1 | h1
      · exact Or.inl (Or.inl ⟨hw, h1⟩)
      rcases le_or_gt (-1) w.im with h2 | h2
      · exact Or.inl (Or.inr ⟨hw, abs_le.2 ⟨h2, h1⟩⟩)
      · exact Or.inr ⟨hw, by linarith⟩
    · rintro ((h | h) | h) <;> exact h.1
  rw [hsplit] at hws ⊢
  exact theorem2 (theorem2 hPi hZi (hws.mono subset_union_left)) hQi.neg hws

end BernsteinAlgebra
