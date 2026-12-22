/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Counting
public import OrtegaCerdaSeip.Products.Blaschke

/-!
# Theorem B, necessity

If `Λ` has peak functions (condition (c) of Theorem A), then it satisfies conditions (i) and (ii)
of Theorem B: Section 3.1 of Massaneda and Ortega-Cerdà (p. 8).

* (i) is Jensen's inequality for the peak function `f_λ` in the disc `D(λ, |Im λ| + 1)`.
* (ii): in the upper half-plane, `f_λ(z) e^{iCz}` is bounded, so it is dominated by a finite
  Blaschke product with zeros in `Λ`; at `λ` this gives Jensen's inequality in the half-plane.
  It shows that `∑ Im λ' / |λ - conj λ'|²` over the `λ' ≠ λ` with `Im λ' > 1` is bounded uniformly
  in the `λ` with `Im λ > 1`, and then so is the sum of condition (ii) at any real point.  The
  lower half-plane follows by `z ↦ -z`.

See `blueprint/M07_Necessity.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- Jensen's inequality, one zero at a time: if `f` is entire, `|f| ≤ K` on the circle and `f`
vanishes on `s`, then `|f a| ∏_{w ∈ s} r / |a - w| ≤ K`. -/
private theorem norm_mul_prod_div_le {a : ℂ} {r K : ℝ} (hr : 0 < r) (s : Finset ℂ) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → (∀ z ∈ sphere a r, ‖f z‖ ≤ K) → (∀ w ∈ s, f w = 0) →
      a ∉ s → ‖f a‖ * ∏ w ∈ s, r / ‖a - w‖ ≤ K := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hK _ _
    rw [Finset.prod_empty, mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball a r) isBounded_ball
      hf.diffContOnCl (fun z hz ↦ hK z ?_) (subset_closure (mem_ball_self hr))
    rwa [frontier_ball a hr.ne'] at hz
  | insert w t hwt ih =>
    intro f hf hK h0 ha
    rw [Finset.mem_insert, not_or] at ha
    have hfw : f w = 0 := h0 w (Finset.mem_insert_self w t)
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    set g : ℂ → ℂ := fun z ↦ dslope f w z * ((r : ℂ) ^ 2 - conj (w - a) * (z - a)) / r with hg
    have hfd : ∀ z, ‖f z‖ = ‖z - w‖ * ‖dslope f w z‖ := fun z ↦ by
      rw [← norm_smul, sub_smul_dslope, hfw, sub_zero]
    have hgd : Differentiable ℂ g := by
      have hd : Differentiable ℂ (dslope f w) := differentiableOn_univ.1
        ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
      exact (hd.mul (by fun_prop)).div_const _
    have hgK : ∀ z ∈ sphere a r, ‖g z‖ ≤ K := by
      intro z hz
      refine le_of_eq_of_le ?_ (hK z hz)
      have hu : ‖z - a‖ = r := mem_sphere_iff_norm.1 hz
      have e : (r : ℂ) ^ 2 - conj (w - a) * (z - a) = (z - a) * conj (z - w) := by
        have h1 := Complex.mul_conj' (z - a)
        rw [hu] at h1
        rw [← h1, show z - w = (z - a) - (w - a) by ring, map_sub (starRingEnd ℂ) (z - a) (w - a)]
        ring
      simp only [hg]
      rw [e, norm_div, norm_mul, norm_mul, Complex.norm_conj, hu, Complex.norm_real,
        Real.norm_of_nonneg hr.le, hfd]
      field_simp
    have hg0 : ∀ v ∈ t, g v = 0 := by
      intro v hv
      have hvw : v ≠ w := fun e ↦ hwt (e ▸ hv)
      simp [hg, dslope_of_ne f hvw, slope_def_field, hfw, h0 v (Finset.mem_insert_of_mem hv)]
    have hga : ‖g a‖ = ‖f a‖ * (r / ‖a - w‖) := by
      have haw : ‖a - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 ha.1)
      simp only [hg, sub_self, mul_zero, sub_zero]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, hfd]
      field_simp
    rw [Finset.prod_insert hwt, ← mul_assoc, ← hga]
    exact ih g hgd hgK hg0 ha.2

/-- **Jensen's inequality** in a disc: if `f` is entire, `f(a) = 1`, `|f| ≤ K` on the closed disc
`D(a, r)` and `f` vanishes on the finite set `s`, then `∑_{w ∈ s} log (r / |a - w|) ≤ log K`.
(The zeros outside the disc contribute negative terms.) -/
theorem sum_log_le_of_jensen {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : f a = 1) {r K : ℝ}
    (hr : 0 < r) (hK : ∀ z ∈ closedBall a r, ‖f z‖ ≤ K) {s : Finset ℂ}
    (hs : ∀ w ∈ s, f w = 0) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) ≤ Real.log K := by
  have has : a ∉ s := fun h ↦ one_ne_zero (ha.symm.trans (hs a h))
  have hpos : ∀ w ∈ s, 0 < r / ‖a - w‖ := fun w hw ↦
    div_pos hr (norm_pos_iff.2 (sub_ne_zero.2 fun e ↦ has (e ▸ hw)))
  have h := norm_mul_prod_div_le hr s f hf (fun z hz ↦ hK z (sphere_subset_closedBall hz))
    hs has
  rw [ha, norm_one, one_mul] at h
  rw [← Real.log_prod fun w hw ↦ (hpos w hw).ne']
  exact Real.log_le_log (Finset.prod_pos hpos) h

/-- Necessity of condition (i). -/
theorem HasPeakFunctions.conditionI (h : HasPeakFunctions Λ) : ConditionI Λ := by
  obtain ⟨A, B, C, hA, hB, hC, hf⟩ := h
  have hd : IsDiscreteSeq Λ := (lemma1_i ⟨A, B, C, hA, hB, hC, hf⟩).isDiscreteSeq
  refine ⟨|Real.log A| + B + 2 * C + 1, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨f, hfB, hfw, hf0, hfle⟩ := hf w hw
  set r := |w.im| + 1
  have hr0 : 0 < r := by positivity
  rw [integratedCountingFun_eq_sum hd hw hr0]
  have hK : ∀ z ∈ closedBall w r,
      ‖f z‖ ≤ A * Real.exp (B * |w.im|) * Real.exp (C * (2 * |w.im| + 1)) := by
    intro z hz
    have h1 : |z.im| ≤ 2 * |w.im| + 1 := by
      have h2 := (Complex.abs_im_le_norm (z - w)).trans (mem_closedBall_iff_norm.1 hz)
      rw [Complex.sub_im] at h2
      linarith [abs_sub_abs_le_abs_sub z.im w.im]
    have h3 := hfle z
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h3
    exact h3.trans (by gcongr)
  have hJ := sum_log_le_of_jensen hfB.1 hfw hr0 hK
    (s := (hd.finite_inter_closedBall w r).toFinset.erase w) fun v hv ↦ by
      rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hv
      exact hf0 v hv.2.1 hv.1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hA.ne' (by positivity),
    Real.log_exp, Real.log_exp] at hJ
  have hy := abs_nonneg w.im
  have h1 : Real.log A ≤ |Real.log A| * r :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have h2 : Real.log r ≤ r := Real.log_le_self hr0.le
  nlinarith

/-- Peak functions for `-Λ`: the functions `f_λ(-z)`. -/
theorem HasPeakFunctions.neg (h : HasPeakFunctions Λ) : HasPeakFunctions (-Λ) := by
  obtain ⟨A, B, C, hA, hB, hC, hf⟩ := h
  refine ⟨A, B, C, hA, hB, hC, fun w hw ↦ ?_⟩
  obtain ⟨f, ⟨hfd, A', B', hA', hB', hfb⟩, hfw, hf0, hfle⟩ := hf (-w) hw
  refine ⟨fun z ↦ f (-z), ⟨hfd.comp differentiable_neg, A', B', hA', hB', fun z ↦ ?_⟩, hfw,
    fun w' hw' hne ↦ hf0 (-w') hw' (neg_injective.ne hne), fun z ↦ ?_⟩
  · simpa using hfb (-z)
  · simpa using hfle (-z)

/-- **Jensen's inequality in the upper half-plane** for the function `f_λ(z) e^{i C z}` (p. 8):
`∑_{λ' ≠ λ, Im λ' > 0} log |(λ - λ') / (λ - conj λ')|⁻¹ ≤ K (Im λ + 1)` for `λ ∈ Λ ∩ ℍ`. -/
theorem HasPeakFunctions.exists_sum_neg_log_pseudoHyp_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 0 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 0 < w.im) →
      ∑ w ∈ s, -Real.log (OCS.pseudoHyp a w) ≤ K * (a.im + 1) := by
  obtain ⟨A, B, C, hA, hB, hC, hf⟩ := h
  refine ⟨|Real.log A| + B + C + 1, by positivity, fun a ha ha0 s hs ↦ ?_⟩
  obtain ⟨f, hfB, hfa, hf0, hfle⟩ := hf a ha
  have hsim : ∀ w ∈ s, 0 < w.im := fun w hw ↦ (hs w hw).2.2
  set g : ℂ → ℂ := fun z ↦ f z * Complex.exp (I * C * z) with hg
  have hexp : ∀ z : ℂ, ‖Complex.exp (I * C * z)‖ = Real.exp (-C * z.im) := fun z ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  have hgd : Differentiable ℂ g := hfB.1.mul (by fun_prop)
  have hgM : ∀ z : ℂ, 0 < z.im → ‖g z‖ ≤ A * Real.exp (B * a.im) := fun z hz ↦ by
    have h1 := hfle z
    rw [abs_of_pos hz, abs_of_pos ha0] at h1
    simpa only [hg, norm_mul, hexp] using h1
  have key := OCS.norm_le_mul_norm_finBlaschke hsim hgd.differentiableOn hgM
    (fun w hw ↦ by simp [hg, hf0 w (hs w hw).1 (hs w hw).2.1]) ha0
  rw [OCS.norm_finBlaschke hsim] at key
  have hga : ‖g a‖ = Real.exp (-C * a.im) := by simp only [hg, hfa, one_mul, hexp]
  rw [hga] at key
  have hρ : ∀ w ∈ s, 0 < OCS.pseudoHyp a w := fun w hw ↦
    div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hs w hw).2.1.symm))
      (norm_pos_iff.2 (OCS.sub_conj_ne_zero_of_im_pos ha0 (hsim w hw).le))
  have hP := Finset.prod_pos hρ
  have hlog := Real.log_le_log (Real.exp_pos _) key
  rw [Real.log_mul (by positivity) hP.ne', Real.log_mul hA.ne' (by positivity), Real.log_exp,
    Real.log_exp, Real.log_prod fun w hw ↦ (hρ w hw).ne'] at hlog
  rw [Finset.sum_neg_distrib]
  have h1 := le_abs_self (Real.log A)
  have h2 : 0 ≤ |Real.log A| * a.im := mul_nonneg (abs_nonneg _) ha0.le
  nlinarith

/-- Jensen's inequality in the upper half-plane after `1 - t ≤ log (1 / t)`, with `t = ρ²`:
`4 Im λ ∑ Im λ' / |λ - conj λ'|² ≤ 2 K (Im λ + 1)`. -/
private theorem HasPeakFunctions.exists_sum_im_mul_div_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 0 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 0 < w.im) →
      4 * a.im * ∑ w ∈ s, w.im / ‖a - conj w‖ ^ 2 ≤ 2 * K * (a.im + 1) := by
  obtain ⟨K, hK, hle⟩ := h.exists_sum_neg_log_pseudoHyp_le
  refine ⟨K, hK, fun a ha ha0 s hs ↦ ?_⟩
  have h1 : ∀ w ∈ s,
      4 * a.im * (w.im / ‖a - conj w‖ ^ 2) ≤ 2 * -Real.log (OCS.pseudoHyp a w) := by
    intro w hw
    have hw0 := (hs w hw).2.2
    have hρ : 0 < OCS.pseudoHyp a w :=
      div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hs w hw).2.1.symm))
        (norm_pos_iff.2 (OCS.sub_conj_ne_zero_of_im_pos ha0 hw0.le))
    have h3 := Real.log_le_sub_one_of_pos (pow_pos hρ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at h3
    have h4 := OCS.one_sub_pseudoHyp_sq ha0 hw0
    rw [mul_div_assoc']
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle a ha ha0 s hs) zero_le_two

/-- `Λ ∩ ℍ` is a Blaschke sequence (p. 8). -/
theorem HasPeakFunctions.isBlaschkeSeq_upper (h : HasPeakFunctions Λ) :
    OCS.IsBlaschkeSeq (Λ ∩ {z : ℂ | 0 < z.im}) := by
  have hd : IsDiscreteSeq Λ := (lemma1_i h).isDiscreteSeq
  obtain ⟨K, -, hle⟩ := h.exists_sum_im_mul_div_le
  set S : Set ℂ := Λ ∩ {z : ℂ | 0 < z.im}
  refine ⟨fun w hw ↦ hw.2.ne', ?_⟩
  have hsum : Summable fun w : S ↦ (w : ℂ).im / (1 + ‖(w : ℂ)‖ ^ 2) := by
    have hnn : ∀ w : S, 0 ≤ (w : ℂ).im / (1 + ‖(w : ℂ)‖ ^ 2) := fun w ↦
      div_nonneg w.property.2.le (by positivity)
    rcases isEmpty_or_nonempty S with hE | ⟨⟨a⟩⟩
    · exact summable_empty
    have ha0 : 0 < (a : ℂ).im := a.property.2
    refine summable_of_sum_le (c := (a : ℂ).im / (1 + ‖(a : ℂ)‖ ^ 2) +
      2 * (1 + ‖(a : ℂ)‖ ^ 2) * (2 * K * ((a : ℂ).im + 1) / (4 * (a : ℂ).im))) hnn fun u ↦ ?_
    set t : Finset ℂ := (u.map (Function.Embedding.subtype _)).erase (a : ℂ) with ht
    have htS : ∀ w ∈ t, w ∈ Λ ∧ w ≠ a ∧ 0 < w.im := by
      intro w hw
      rw [ht, Finset.mem_erase, Finset.mem_map] at hw
      obtain ⟨hne, v, -, rfl⟩ := hw
      exact ⟨v.property.1, hne, v.property.2⟩
    have h1 : ∑ w ∈ t, w.im / ‖(a : ℂ) - conj w‖ ^ 2 ≤
        2 * K * ((a : ℂ).im + 1) / (4 * (a : ℂ).im) := by
      rw [le_div_iff₀' (by positivity)]
      exact hle a a.property.1 ha0 t htS
    have h2 : ∑ w ∈ t, w.im / (1 + ‖w‖ ^ 2) ≤
        2 * (1 + ‖(a : ℂ)‖ ^ 2) * ∑ w ∈ t, w.im / ‖(a : ℂ) - conj w‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw0 := (htS w hw).2.2
      have hn : 0 < ‖(a : ℂ) - conj w‖ :=
        norm_pos_iff.2 (OCS.sub_conj_ne_zero_of_im_pos ha0 hw0.le)
      have h3 : ‖(a : ℂ) - conj w‖ ≤ ‖(a : ℂ)‖ + ‖w‖ :=
        (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj])
      have h4 : ‖(a : ℂ) - conj w‖ ^ 2 ≤ 2 * (1 + ‖(a : ℂ)‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) h3 2
        nlinarith [sq_nonneg (‖(a : ℂ)‖ - ‖w‖), mul_nonneg (sq_nonneg ‖(a : ℂ)‖) (sq_nonneg ‖w‖)]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hw0.le]
    have h5 : ∑ w ∈ u, (w : ℂ).im / (1 + ‖(w : ℂ)‖ ^ 2) ≤
        (a : ℂ).im / (1 + ‖(a : ℂ)‖ ^ 2) + ∑ w ∈ t, w.im / (1 + ‖w‖ ^ 2) := by
      have e : ∑ w ∈ u, (w : ℂ).im / (1 + ‖(w : ℂ)‖ ^ 2) =
          ∑ w ∈ u.map (Function.Embedding.subtype _), w.im / (1 + ‖w‖ ^ 2) := by
        rw [Finset.sum_map]
        rfl
      rw [e, ht]
      by_cases ha : (a : ℂ) ∈ u.map (Function.Embedding.subtype _)
      · rw [Finset.add_sum_erase _ (fun w : ℂ ↦ w.im / (1 + ‖w‖ ^ 2)) ha]
      · rw [Finset.erase_eq_of_notMem ha]
        exact le_add_of_nonneg_left (hnn a)
    exact h5.trans (add_le_add_right (h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) _)
  refine (hsum.mul_left 2).of_norm_bounded_eventually ?_
  have hfin : {w : S | ‖(w : ℂ)‖ < 1}.Finite := by
    refine ((hd 1).preimage Subtype.val_injective.injOn).subset fun w hw ↦ ?_
    exact ⟨w.property.1, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩
  refine hfin.eventually_cofinite_notMem.mono fun w hw ↦ ?_
  have h1 : 1 ≤ ‖(w : ℂ)‖ := not_lt.1 hw
  have hw0 : 0 < (w : ℂ).im := w.property.2
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos hw0, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 : 1 ≤ ‖(w : ℂ)‖ ^ 2) hw0.le]

/-- Jensen's inequality in the upper half-plane, after the
estimate `1 - t ≤ log (1 / t)`: for `λ ∈ Λ`, `Im λ > 1`,
`∑_{λ' ≠ λ, Im λ' > 1} Im λ' / |λ - conj λ'|² ≤ K`, with `K` independent of `λ`. -/
theorem HasPeakFunctions.exists_sum_im_div_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, 1 < a.im → ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ 1 < w.im) → ∑ w ∈ s, w.im / ‖a - conj w‖ ^ 2 ≤ K := by
  obtain ⟨K, hK, hle⟩ := h.exists_sum_im_mul_div_le
  refine ⟨K, hK, fun a ha ha1 s hs ↦ ?_⟩
  have h1 := hle a ha (one_pos.trans ha1) s fun w hw ↦
    ⟨(hs w hw).1, (hs w hw).2.1, one_pos.trans (hs w hw).2.2⟩
  refine le_of_mul_le_mul_left (h1.trans ?_) (by linarith : (0 : ℝ) < 4 * a.im)
  nlinarith

/-- Necessity of condition (ii) for the points in the upper half-plane. -/
theorem HasPeakFunctions.exists_sum_upper_le (h : HasPeakFunctions Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, ∀ s : Finset ℂ, (∀ w ∈ s, w ∈ Λ ∧ 1 < w.im) →
      ∑ w ∈ s, w.im / ‖(x : ℂ) - w‖ ^ 2 ≤ K := by
  obtain ⟨K, hK, hle⟩ := h.exists_sum_im_div_le
  refine ⟨4 * K + 1, by positivity, fun x s hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    positivity
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun w ↦ ‖(x : ℂ) - w‖) hne
  have ha1 := (hs a ha).2
  have h1 : a.im / ‖(x : ℂ) - a‖ ^ 2 ≤ 1 := by
    have h2 : a.im ≤ ‖(x : ℂ) - a‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) - a)
      rwa [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos (one_pos.trans ha1)] at this
    have h3 : a.im ≤ ‖(x : ℂ) - a‖ ^ 2 := by nlinarith
    exact div_le_one_of_le₀ h3 (sq_nonneg _)
  have h2 : ∀ w ∈ s.erase a,
      w.im / ‖(x : ℂ) - w‖ ^ 2 ≤ 4 * (w.im / ‖a - conj w‖ ^ 2) := by
    intro w hw
    have hws := Finset.mem_of_mem_erase hw
    have hw1 := (hs w hws).2
    have h3 : 0 < ‖a - conj w‖ := norm_pos_iff.2
      (OCS.sub_conj_ne_zero_of_im_pos (one_pos.trans ha1) (one_pos.trans hw1).le)
    have h4 : 0 < ‖(x : ℂ) - w‖ := norm_pos_iff.2 fun e ↦ by
      have := congrArg Complex.im e
      simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at this
      linarith
    have h5 : ‖a - conj w‖ ≤ 2 * ‖(x : ℂ) - w‖ := by
      have h6 : ‖(x : ℂ) - conj w‖ = ‖(x : ℂ) - w‖ := by
        rw [← Complex.norm_conj, map_sub, conj_ofReal, conj_conj]
      have h7 := norm_sub_le_norm_sub_add_norm_sub a (x : ℂ) (conj w)
      rw [norm_sub_rev a (x : ℂ), h6] at h7
      linarith [hmin w hws]
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h8 (one_pos.trans hw1).le]
  have h3 := hle a (hs a ha).1 ha1 (s.erase a) fun w hw ↦
    ⟨(hs w (Finset.mem_of_mem_erase hw)).1, Finset.ne_of_mem_erase hw,
      (hs w (Finset.mem_of_mem_erase hw)).2⟩
  have h4 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at h4
  rw [← Finset.add_sum_erase _ _ ha]
  linarith

/-- Necessity of condition (ii). -/
theorem HasPeakFunctions.conditionII (h : HasPeakFunctions Λ) : ConditionII Λ := by
  obtain ⟨K₁, -, h₁⟩ := h.exists_sum_upper_le
  obtain ⟨K₂, -, h₂⟩ := h.neg.exists_sum_upper_le
  refine ⟨(K₁ + K₂).toNNReal, fun x ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun u ↦ ?_
  set t : Finset ℂ := u.map (Function.Embedding.subtype _) with ht
  have htS : ∀ w ∈ t, w ∈ Λ ∧ 1 < |w.im| := by
    intro w hw
    rw [ht, Finset.mem_map] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact v.property
  have e : ∑ w ∈ u, ENNReal.ofReal (|(w : ℂ).im| / ‖(x : ℂ) - w‖ ^ 2) =
      ∑ w ∈ t, ENNReal.ofReal (|w.im| / ‖(x : ℂ) - w‖ ^ 2) := by
    rw [ht, Finset.sum_map]
    rfl
  rw [e, ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_filter_add_sum_filter_not t fun w ↦ 0 < w.im]
  refine add_le_add ?_ ?_
  · have hmem : ∀ w ∈ t.filter fun w ↦ 0 < w.im, w ∈ Λ ∧ 1 < w.im := fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      have h3 := htS w hw.1
      rw [abs_of_pos hw.2] at h3
      exact h3
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw ↦ ?_) (h₁ x _ hmem)
    rw [abs_of_pos (one_pos.trans (hmem w hw).2)]
  · set s := t.filter fun w ↦ ¬0 < w.im with hs
    have hmem : ∀ w ∈ s, w ∈ Λ ∧ 1 < -w.im := fun w hw ↦ by
      rw [hs, Finset.mem_filter] at hw
      have h3 := htS w hw.1
      rw [abs_of_nonpos (not_lt.1 hw.2)] at h3
      exact h3
    have h3 := h₂ (-x) (s.image Neg.neg) fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨Set.neg_mem_neg.2 (hmem w hw).1, (hmem w hw).2⟩
    rw [Finset.sum_image neg_injective.injOn] at h3
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw ↦ ?_) h3
    rw [abs_of_neg (by linarith [(hmem w hw).2]), neg_im, ofReal_neg, neg_sub_neg,
      norm_sub_rev w]

end BernsteinAlgebra
