/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.WeakSeparation

/-!
# The counting functions and condition (i)

Properties of conditions (i) and (ii) of Theorem B of Massaneda and Ortega-Cerdà.  For a point
`λ` of a discrete sequence `Λ`, the integrated counting function `N_Λ(λ, r)` is the sum of
`log (r / |λ - λ'|)` over the `λ' ∈ Λ` with `0 < |λ - λ'| ≤ r`, plus `log r`
(`integratedCountingFun_eq_sum`); this follows by integrating, term by term, the number of points
in the discs.  With this formula, condition (i) implies the weak separation (p. 8).  Conditions (i)
and (ii) pass to subsets and are invariant under `z ↦ -z`.
See `blueprint/M06_Counting.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- The integrand of a point at distance `ρ`, `t ↦ 1_{ρ ≤ t} / t`, is integrable on `[0, r]`. -/
private theorem intervalIntegrable_indicator_inv {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) :
    IntervalIntegrable ((Icc ρ r).indicator (·⁻¹)) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).integrableOn
  exact ContinuousOn.integrableOn_Icc
    (continuousOn_inv₀.mono fun t ht ↦ (hρ.trans_le ht.1).ne')

/-- `∫_0^r 1_{ρ ≤ t} dt / t = log (r / ρ)`. -/
private theorem integral_indicator_inv {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ ≤ r) :
    ∫ t in (0 : ℝ)..r, (Icc ρ r).indicator (·⁻¹) t = Real.log (r / ρ) := by
  have e : Ioc 0 r ∩ Icc ρ r = Icc ρ r :=
    inter_eq_right.2 fun t ht ↦ ⟨hρ.trans_le ht.1, ht.2⟩
  rw [intervalIntegral.integral_of_le (hρ.le.trans h), setIntegral_indicator measurableSet_Icc, e,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    integral_inv_of_pos hρ (hρ.trans_le h)]

private theorem countingFun_neg (z : ℂ) (t : ℝ) :
    countingFun (-Λ) z t = countingFun Λ (-z) t := by
  have : -Λ ∩ closedBall z t = -(Λ ∩ closedBall (-z) t) := by
    rw [inter_neg, neg_closedBall, neg_neg]
  rw [countingFun, countingFun, this, ← image_neg_eq_neg,
    ncard_image_of_injective _ neg_injective]

/-- `N_Λ(λ, r) = ∑_{λ' ∈ Λ, 0 < |λ - λ'| ≤ r} log (r / |λ - λ'|) + log r` for `λ ∈ Λ`. -/
theorem integratedCountingFun_eq_sum (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ) {r : ℝ}
    (hr : 0 < r) :
    integratedCountingFun Λ a r =
      ∑ w ∈ (h.finite_inter_closedBall a r).toFinset.erase a, Real.log (r / ‖a - w‖) +
        Real.log r := by
  set S := (h.finite_inter_closedBall a r).toFinset with hS
  have hmem : ∀ w, w ∈ S ↔ w ∈ Λ ∧ ‖a - w‖ ≤ r := fun w ↦ by
    rw [hS, Finite.mem_toFinset, mem_inter_iff, mem_closedBall_iff_norm']
  have h0 : countingFun Λ a 0 = 1 := by
    have : Λ ∩ closedBall a 0 = {a} := by
      rw [closedBall_zero]
      exact inter_eq_right.2 (singleton_subset_iff.2 ha)
    rw [countingFun, this, ncard_singleton, Nat.cast_one]
  have hcount : ∀ t ∈ uIcc 0 r, (countingFun Λ a t - countingFun Λ a 0) / t =
      ∑ w ∈ S.erase a, (Icc ‖a - w‖ r).indicator (·⁻¹) t := by
    intro t ht
    rw [uIcc_of_le hr.le] at ht
    have e : Λ ∩ closedBall a t = (S.filter fun w ↦ ‖a - w‖ ≤ t : Set ℂ) := by
      ext w
      rw [Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_closedBall_iff_norm', hmem]
      exact ⟨fun hw ↦ ⟨⟨hw.1, hw.2.trans ht.2⟩, hw.2⟩, fun hw ↦ ⟨hw.1.1, hw.2⟩⟩
    have haS : a ∈ S.filter fun w ↦ ‖a - w‖ ≤ t := by
      rw [Finset.mem_filter, hmem, sub_self, norm_zero]
      exact ⟨⟨ha, hr.le⟩, ht.1⟩
    have hn : countingFun Λ a t - 1 = ∑ w ∈ S.erase a, if ‖a - w‖ ≤ t then (1 : ℝ) else 0 := by
      rw [countingFun, e, ncard_coe_finset, Finset.sum_boole, Finset.filter_erase,
        Finset.cast_card_erase_of_mem haS]
    rw [h0, hn, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : ‖a - w‖ ≤ t
    · rw [ite_eq_left hw, indicator_of_mem (show t ∈ Icc ‖a - w‖ r from ⟨hw, ht.2⟩), one_div]
    · rw [ite_eq_right hw, indicator_of_notMem (fun h' : t ∈ Icc ‖a - w‖ r ↦ hw h'.1), zero_div]
  have hpos : ∀ w ∈ S.erase a, 0 < ‖a - w‖ ∧ ‖a - w‖ ≤ r := fun w hw ↦ by
    rw [Finset.mem_erase, hmem] at hw
    exact ⟨norm_pos_iff.2 (sub_ne_zero.2 hw.1.symm), hw.2.2⟩
  rw [integratedCountingFun, intervalIntegral.integral_congr hcount, h0, one_mul,
    intervalIntegral.integral_finsetSum
      fun w hw ↦ intervalIntegrable_indicator_inv (hpos w hw).1 hr.le]
  congr 1
  exact Finset.sum_congr rfl fun w hw ↦ integral_indicator_inv (hpos w hw).1 (hpos w hw).2

/-- Finitely many of the terms of `N_Λ(λ, r)`, together with `log r`, are at most `N_Λ(λ, r)`. -/
private theorem sum_log_add_log_le_integratedCountingFun (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ)
    {r : ℝ} (hr : 0 < r) {s : Finset ℂ} (hs : ∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ ‖a - w‖ ≤ r) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) + Real.log r ≤ integratedCountingFun Λ a r := by
  rw [integratedCountingFun_eq_sum h ha hr]
  refine add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
    fun w hw _ ↦ ?_) _
  · rw [Finset.mem_erase, Finite.mem_toFinset, mem_inter_iff, mem_closedBall_iff_norm']
    exact ⟨(hs w hw).2.1, (hs w hw).1, (hs w hw).2.2⟩
  · rw [Finset.mem_erase, Finite.mem_toFinset, mem_inter_iff, mem_closedBall_iff_norm'] at hw
    have : 0 < ‖a - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.1.symm)
    exact Real.log_nonneg ((one_le_div this).2 hw.2.2)

/-- For `r ≥ 1` a finite part of the sum is at most `N_Λ(λ, r)`. -/
theorem sum_log_le_integratedCountingFun (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ) {r : ℝ}
    (hr : 1 ≤ r) {s : Finset ℂ} (hs : ∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ ‖a - w‖ ≤ r) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) ≤ integratedCountingFun Λ a r :=
  (le_add_of_nonneg_right (Real.log_nonneg hr)).trans
    (sum_log_add_log_le_integratedCountingFun h ha (one_pos.trans_le hr) hs)

/-- Condition (i) implies the weak separation (p. 8). -/
theorem ConditionI.isWeaklySeparated (h : IsDiscreteSeq Λ) (hi : ConditionI Λ) :
    IsWeaklySeparated Λ := by
  obtain ⟨C, hC, hN⟩ := hi
  rw [isWeaklySeparated_iff]
  refine ⟨C, Real.exp (-C), hC, Real.exp_pos _, fun a ha b hb hab ↦ ?_⟩
  rw [← Real.exp_add]
  have hexp : -C + -C * |a.im| = -(C * (|a.im| + 1)) := by ring
  rw [hexp]
  have hr : 1 ≤ |a.im| + 1 := by linarith [abs_nonneg a.im]
  have hd : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  rcases le_or_gt ‖a - b‖ 1 with h1 | h1
  · have hsum := sum_log_le_integratedCountingFun h ha hr (s := {b}) fun w hw ↦ by
      rw [Finset.mem_singleton] at hw
      subst hw
      exact ⟨hb, hab, h1.trans hr⟩
    rw [Finset.sum_singleton] at hsum
    have hlog : -Real.log ‖a - b‖ ≤ Real.log ((|a.im| + 1) / ‖a - b‖) := by
      rw [Real.log_div (by positivity) hd.ne']
      linarith [Real.log_nonneg hr]
    rw [← Real.le_log_iff_exp_le hd]
    linarith [hN a ha]
  · refine le_trans (Real.exp_le_one_iff.2 ?_) h1.le
    have : 0 ≤ C * (|a.im| + 1) := by positivity
    linarith

/-- Condition (i) passes to subsets of a discrete sequence. -/
theorem ConditionI.mono {Λ' : Set ℂ} (h : IsDiscreteSeq Λ) (hi : ConditionI Λ) (hΛ : Λ' ⊆ Λ) :
    ConditionI Λ' := by
  obtain ⟨C, hC, hN⟩ := hi
  refine ⟨C, hC, fun a ha ↦ le_trans ?_ (hN a (hΛ ha))⟩
  have h' := h.mono hΛ
  have hr : 0 < |a.im| + 1 := by positivity
  rw [integratedCountingFun_eq_sum h' ha hr]
  refine sum_log_add_log_le_integratedCountingFun h (hΛ ha) hr fun w hw ↦ ?_
  rw [Finset.mem_erase, Finite.mem_toFinset, mem_inter_iff, mem_closedBall_iff_norm'] at hw
  exact ⟨hΛ hw.2.1, hw.1, hw.2.2⟩

/-- Condition (ii) passes to subsets. -/
theorem ConditionII.mono {Λ' : Set ℂ} (hii : ConditionII Λ) (hΛ : Λ' ⊆ Λ) : ConditionII Λ' := by
  obtain ⟨K, hK⟩ := hii
  refine ⟨K, fun x ↦ le_trans ?_ (hK x)⟩
  exact tsum_mono_subtype (fun w : ℂ ↦ ENNReal.ofReal (|w.im| / ‖(x : ℂ) - w‖ ^ 2))
    (s := {w : ℂ | w ∈ Λ' ∧ 1 < |w.im|}) (t := {w : ℂ | w ∈ Λ ∧ 1 < |w.im|})
    fun w hw ↦ ⟨hΛ hw.1, hw.2⟩

/-- If `Λ` is discrete, then so is `-Λ`. -/
theorem IsDiscreteSeq.neg (h : IsDiscreteSeq Λ) : IsDiscreteSeq (-Λ) := by
  intro r
  refine ((h r).preimage neg_injective.injOn).subset fun w hw ↦ ⟨hw.1, ?_⟩
  simpa using hw.2

/-- Condition (i) is invariant under `z ↦ -z`. -/
theorem ConditionI.neg (hi : ConditionI Λ) : ConditionI (-Λ) := by
  obtain ⟨C, hC, hN⟩ := hi
  refine ⟨C, hC, fun a ha ↦ ?_⟩
  have := hN (-a) ha
  rw [neg_im, abs_neg] at this
  simpa only [integratedCountingFun, countingFun_neg] using this

/-- Condition (ii) is invariant under `z ↦ -z`. -/
theorem ConditionII.neg (hii : ConditionII Λ) : ConditionII (-Λ) := by
  obtain ⟨K, hK⟩ := hii
  refine ⟨K, fun x ↦ ?_⟩
  let e : {w : ℂ | w ∈ -Λ ∧ 1 < |w.im|} ≃ {w : ℂ | w ∈ Λ ∧ 1 < |w.im|} :=
    (Equiv.neg ℂ).subtypeEquiv fun w ↦ by simp
  refine le_of_eq_of_le ?_ (hK (-x))
  rw [← e.tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have : ‖((-x : ℝ) : ℂ) - -(w : ℂ)‖ = ‖(x : ℂ) - w‖ := by
    rw [← norm_neg]
    push_cast
    ring_nf
  change _ = ENNReal.ofReal (|(-(w : ℂ)).im| / ‖((-x : ℝ) : ℂ) - -(w : ℂ)‖ ^ 2)
  rw [this, neg_im, abs_neg]

end BernsteinAlgebra
