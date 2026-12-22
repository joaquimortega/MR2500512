/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Basic
public import OrtegaCerdaSeip.Bernstein.PhragmenLindelof
public import OrtegaCerdaSeip.Necessity.SepCarleson
public import OrtegaCerdaSeip.Interpolation.Basic

/-!
# The Bernstein spaces `B_σ` and the theorem of [OS99]

The definitions of Massaneda and Ortega-Cerdà agree with those of the formalization of
J. Ortega-Cerdà, K. Seip, *Multipliers for entire functions and an interpolation problem of
Beurling* [OS99] (folder `OrtegaCerdaSeip`): the space `B_σ`, interpolation for `B_σ`, the two-sided
Carleson condition and the upper density.  Also, `𝓑` is the space of the entire functions of
exponential type that are bounded on `ℝ` (p. 1, `memB_iff_exponentialType`).

The quotation of Theorem 1 of [OS99] on pp. 2–3 uses a distance with which the statement is false
(`quoted_theorem_printed_false`): the distance of [OS99] is `|z - ζ| / (1 + |z - conj ζ|)`.  From
that theorem this project uses the sufficiency and the necessity of the separation and of the
Carleson condition; the necessity of the density condition is not used, and is not vendored.
See `blueprint/M08_Bernstein.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ} {f : ℂ → ℂ} {σ : ℝ}

/-- The two descriptions of `B_σ`: `sup |f| e^{-σ |Im z|} < ∞`, and exponential type at most `σ`
with `f` bounded on `ℝ`. -/
theorem memBernsteinSpace_iff (hσ : 0 ≤ σ) : MemBernsteinSpace σ f ↔ OCS.MemBernstein σ f := by
  constructor
  · rintro ⟨hd, M, hM⟩
    refine OCS.memBernstein_of_norm_le hd hσ (M := M) fun z ↦ ?_
    have h := mul_le_mul_of_nonneg_right (hM z) (Real.exp_pos (σ * |z.im|)).le
    rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h
  · intro h
    obtain ⟨M, hM⟩ := h.2.2
    exact ⟨h.1, M, h.norm_mul_exp_le hσ hM⟩

/-- Interpolation for `B_σ` in the sense of this paper and in the sense of [OS99] are the same. -/
theorem isBernsteinInterpolating_iff (hσ : 0 ≤ σ) :
    IsBernsteinInterpolating σ Λ ↔ OCS.IsInterpolating σ Λ := by
  simp only [IsBernsteinInterpolating, OCS.IsInterpolating, memBernsteinSpace_iff hσ]

/-- The two-sided Carleson condition of this paper is that of [OS99]. -/
theorem isTwoSidedCarleson_iff : IsTwoSidedCarleson Λ ↔ OCS.IsTwoSidedCarlesonSeq Λ :=
  Iff.rfl

/-- The upper density `D⁺(Λ)` of this paper is that of [OS99]. -/
theorem upperDensity_eq : upperDensity Λ = OCS.upperDensity Λ := by
  rfl

/-- `𝓑` is the space of the entire functions of exponential type that are bounded on the real line
(p. 1). -/
theorem memB_iff_exponentialType :
    MemB f ↔ Differentiable ℂ f ∧ (∃ K τ : ℝ, ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (τ * ‖z‖)) ∧
      ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
  constructor
  · intro h
    obtain ⟨K, c, hK, hc, hb⟩ := h.exists_norm_le
    refine ⟨h.1, ⟨K, c, fun z ↦ (hb z).trans ?_⟩, K, fun x ↦ by simpa using hb x⟩
    gcongr
    exact Complex.abs_im_le_norm z
  · rintro ⟨hd, ⟨K, τ, hb⟩, M, hM⟩
    set τ' := max τ 0
    have hτ0 : 0 ≤ τ' := le_max_right _ _
    have hb' : ∀ z, ‖f z‖ ≤ max K 0 * Real.exp (τ' * ‖z‖) := fun z ↦
      (hb z).trans (mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (Real.exp_pos _).le (le_max_right _ _))
    have hf : OCS.MemBernstein τ' f := ⟨hd, OCS.IsExpTypeLE.of_bound hb', M, hM⟩
    exact memB_of_norm_le hd fun z ↦ hf.norm_le hτ0 hM z

/-! ### The counterexample to the quoted statement -/

/-- The points `2^k i + e`, `e ∈ {0, 1}`. -/
private def pt (p : ℕ × Bool) : ℂ := ⟨if p.2 then 1 else 0, 2 ^ p.1⟩

private lemma one_le_norm_pt_sub {p q : ℕ × Bool} (h : pt p ≠ pt q) : 1 ≤ ‖pt p - pt q‖ := by
  obtain ⟨k, e⟩ := p
  obtain ⟨j, e'⟩ := q
  by_cases hkj : k = j
  · subst hkj
    have he : e ≠ e' := fun he ↦ h (by rw [he])
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    cases e <;> cases e' <;> simp [pt] at he ⊢
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have key : ∀ a b : ℕ, a < b → (1 : ℝ) ≤ 2 ^ b - 2 ^ a := by
      intro a b hab
      have h1 : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ one_le_two hab
      have h2 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
      rw [pow_succ] at h1
      linarith
    simp only [pt, sub_im]
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · rw [abs_sub_comm]
      exact (key _ _ hlt).trans (le_abs_self _)
    · exact (key _ _ hlt).trans (le_abs_self _)

private lemma isTwoSidedCarleson_range_pt : IsTwoSidedCarleson (range pt) := by
  refine ⟨4, fun x r _ ↦ ?_⟩
  let g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal |w.im|
  have hmem : ∀ p, pt p ∈ ball (x : ℂ) r → (2 : ℝ) ^ p.1 < r := by
    intro p hp
    rw [mem_ball, Complex.dist_eq] at hp
    have h := (Complex.abs_im_le_norm (pt p - x)).trans_lt hp
    simpa [pt] using h
  rcases le_or_gt r 1 with hr1 | hr1
  · have : IsEmpty ↥(range pt ∩ ball (x : ℂ) r) := by
      refine ⟨fun ⟨w, ⟨p, hp⟩, hw⟩ ↦ ?_⟩
      subst hp
      have h1 := hmem p hw
      have h2 : (1 : ℝ) ≤ 2 ^ p.1 := one_le_pow₀ one_le_two
      linarith
    rw [tsum_empty]
    exact zero_le
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hr1.le one_lt_two
  let s : Finset (ℕ × Bool) := Finset.range (n + 1) ×ˢ Finset.univ
  have hsub : range pt ∩ ball (x : ℂ) r ⊆ (s.image pt : Set ℂ) := by
    rintro w ⟨⟨p, rfl⟩, hw⟩
    have h1 : (2 : ℝ) ^ p.1 < 2 ^ (n + 1) := (hmem p hw).trans hn'
    have h2 := (pow_lt_pow_iff_right₀ one_lt_two).1 h1
    exact Finset.mem_image_of_mem _ (by simp [s, h2])
  calc ∑' w : ↥(range pt ∩ ball (x : ℂ) r), g w
      ≤ ∑' w : (s.image pt : Set ℂ), g w := tsum_mono_subtype g hsub
    _ = ∑ w ∈ s.image pt, g w := Finset.tsum_subtype' _ g
    _ ≤ ∑ p ∈ s, g (pt p) := Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), 2 * (2 : ℝ) ^ k) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [g, pt, two_mul, ENNReal.ofReal_add]
    _ ≤ ENNReal.ofReal (4 * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num), pow_succ]
        linarith
    _ = 4 * ENNReal.ofReal r := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private lemma upperDensity_range_pt : upperDensity (range pt) = 0 := by
  refine ENNReal.iSup_eq_zero.2 fun A ↦ ?_
  have hfin : (range pt ∩ {z : ℂ | |z.im| < A}).Finite := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt A (one_lt_two (α := ℝ))
    refine (((Finset.range n ×ˢ (Finset.univ : Finset Bool)).finite_toSet).image pt).subset ?_
    rintro w ⟨⟨p, rfl⟩, hw⟩
    have h1 : (2 : ℝ) ^ p.1 < 2 ^ n := by
      have : |(pt p).im| < A := hw
      exact lt_trans (by simpa [pt] using this) hn
    have h2 := (pow_lt_pow_iff_right₀ one_lt_two).1 h1
    exact ⟨p, by simp [h2], rfl⟩
  set N : ℝ≥0∞ := ((range pt ∩ {z : ℂ | |z.im| < A}).encard : ℝ≥0∞) with hN
  have hNtop : N ≠ ⊤ := by
    rw [hN, ne_eq, ENat.toENNReal_eq_top, encard_eq_top_iff]
    exact fun h ↦ h hfin
  have hle : ∀ r, maxCount (range pt) A r ≤ N := fun r ↦ iSup_le fun t ↦
    ENat.toENNReal_le.2 (encard_le_encard (inter_subset_inter_right _ fun z hz ↦ hz.2.2))
  have ht : Tendsto (fun r : ℝ ↦ N / ENNReal.ofReal r) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_div (a := N) ENNReal.tendsto_ofReal_atTop (Or.inr hNtop)
    rwa [ENNReal.div_top] at h
  have h0 : Tendsto (fun r : ℝ ↦ maxCount (range pt) A r / ENNReal.ofReal r) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
      fun r ↦ ENNReal.div_le_div_right (hle r) _
  exact h0.limsup_eq

private lemma not_isSeparated_range_pt : ¬ OCS.IsSeparated (range pt) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt δ⁻¹ (one_lt_two (α := ℝ))
  have hne : pt (n, false) ≠ pt (n, true) := fun he ↦ by
    simpa [pt] using congrArg Complex.re he
  have h1 := h _ (mem_range_self (n, false)) _ (mem_range_self (n, true)) hne
  have h2 : ‖pt (n, false) - pt (n, true)‖ = 1 := by
    have : pt (n, false) - pt (n, true) = -1 := by
      apply Complex.ext <;> simp [pt]
    rw [this, norm_neg, norm_one]
  have h3 : (2 : ℝ) ^ n ≤ ‖pt (n, false) - conj (pt (n, true))‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : (pt (n, false) - conj (pt (n, true))).im = 2 ^ n + 2 ^ n := by simp [pt]
    rw [this, abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  rw [OCS.sigmaDist, h2] at h1
  have h4 : 1 / (1 + ‖pt (n, false) - conj (pt (n, true))‖) < δ := by
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ (by linarith)
  linarith

/-- The statement quoted on pp. 2–3 is false with the distance `ρ(z, ζ) = |z - ζ| / (1 + |z - ζ|)`
printed there: there is a sequence that is `ρ`-separated, satisfies the two-sided Carleson
condition, has upper density `0`, and is not interpolating for any `B_σ` (the points `2^k i`,
`2^k i + 1`). -/
theorem quoted_theorem_printed_false :
    ∃ Λ : Set ℂ, (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ / (1 + ‖a - b‖)) ∧
      IsTwoSidedCarleson Λ ∧ upperDensity Λ = 0 ∧
      ∀ σ : ℝ, 0 < σ → ¬ IsBernsteinInterpolating σ Λ := by
  refine ⟨range pt, ⟨1 / 2, by norm_num, ?_⟩, isTwoSidedCarleson_range_pt,
    upperDensity_range_pt, fun σ hσ h ↦ ?_⟩
  · rintro a ⟨p, rfl⟩ b ⟨q, rfl⟩ hab
    have h1 := one_le_norm_pt_sub hab
    rw [le_div_iff₀ (by positivity)]
    linarith
  · exact not_isSeparated_range_pt (OCS.theorem1_necessity_separated_carleson hσ _
      ((isBernsteinInterpolating_iff hσ.le).1 h)).1

end BernsteinAlgebra
