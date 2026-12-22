/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Counting
public import BernsteinAlgebra.Multiplier

/-!
# Lower bound of the Blaschke product near the points of `Λ`

On p. 9, Massaneda and Ortega-Cerdà state that conditions (i) and (ii) imply
`|B(z)| ≥ ε e^{-C |Im z|}` on the circles `∂D_λ`.  This is proved here
(`exists_norm_blaschkeProd_ge`) for `Λ ⊆ {Im z > 1}`.  In the sum
`log |B(z)| = ∑ log ρ(z, λ')`, `ρ` the pseudo-hyperbolic distance, the points `λ'` far from `λ` are
controlled by condition (ii), the near ones by condition (i), and the factor of `λ` itself gives
`|z - λ|`.  See `blueprint/M10_BlaschkeLower.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- The factor of `a` itself: `ρ(z, a) ≥ |z - a| e^{-3 Im a}`. -/
private theorem le_log_pseudoHyp_self {a z : ℂ} (ha : 1 < a.im) (hz : ‖z - a‖ ≤ 1 / 2)
    (hz0 : 0 < z.im) (hza : z ≠ a) :
    Real.log ‖z - a‖ - 3 * a.im ≤ Real.log (OCS.pseudoHyp z a) := by
  have hd : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hD : 0 < ‖z - conj a‖ :=
    norm_pos_iff.2 (OCS.sub_conj_ne_zero_of_im_pos hz0 (by linarith))
  have hconj : ‖a - conj a‖ = 2 * a.im := by
    rw [← dist_eq_norm, Complex.dist_self_conj, abs_of_pos (one_pos.trans ha)]
  have hle : ‖z - conj a‖ ≤ 3 * a.im := by
    have := norm_sub_le_norm_sub_add_norm_sub z a (conj a)
    linarith
  have hlog : Real.log ‖z - conj a‖ ≤ 3 * a.im :=
    (Real.log_le_self hD.le).trans hle
  rw [OCS.pseudoHyp, Real.log_div hd.ne' hD.ne']
  linarith

/-- A far point `w`: `-log ρ(z, w) ≤ 8 r Im w / |a - w|²`. -/
private theorem neg_log_pseudoHyp_le_of_far {a w z : ℂ} {r : ℝ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hzw : z ≠ w) (hzr : z.im ≤ r) (haw : 0 < ‖a - w‖) (hsep : ‖a - w‖ ≤ 2 * ‖z - w‖) :
    -Real.log (OCS.pseudoHyp z w) ≤ 8 * r * (w.im / ‖a - w‖ ^ 2) := by
  have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hD : 0 < ‖z - conj w‖ :=
    norm_pos_iff.2 (OCS.sub_conj_ne_zero_of_im_pos hz hw.le)
  have hρ : 0 < OCS.pseudoHyp z w := div_pos hd hD
  have hid := OCS.sq_norm_sub_conj_sub_sq_norm_sub z w
  have h1 := Real.one_sub_inv_le_log_of_pos (pow_pos hρ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  have h2 : (OCS.pseudoHyp z w ^ 2)⁻¹ - 1 = 4 * z.im * w.im / ‖z - w‖ ^ 2 := by
    rw [OCS.pseudoHyp, div_pow, inv_div, div_sub_one (by positivity), hid]
  have h3 : 4 * z.im * w.im / ‖z - w‖ ^ 2 ≤ 16 * r * w.im / ‖a - w‖ ^ 2 := by
    have hsq : ‖a - w‖ ^ 2 ≤ 4 * ‖z - w‖ ^ 2 := by
      have := pow_le_pow_left₀ haw.le hsep 2
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * z.im * w.im * ‖a - w‖ ^ 2 ≤ 4 * r * w.im * (4 * ‖z - w‖ ^ 2) := by
          have : 0 ≤ r := hz.le.trans hzr
          gcongr
      _ = 16 * r * w.im * ‖z - w‖ ^ 2 := by ring
  have h4 : 16 * r * w.im / ‖a - w‖ ^ 2 = 2 * (8 * r * (w.im / ‖a - w‖ ^ 2)) := by ring
  linarith

/-- A near point `w`: `-log ρ(z, w) ≤ 5 log (r / |a - w|)`, `r = Im a + 1`. -/
private theorem neg_log_pseudoHyp_le_of_near {a w z : ℂ} (ha : 1 < a.im) (hz : ‖z - a‖ ≤ 1 / 2)
    (hz0 : 0 < z.im) (hw : 0 < w.im) (hzw : z ≠ w) (haw : a ≠ w)
    (hnear : ‖a - w‖ ≤ (a.im + 1) / 2) (hsep : ‖a - w‖ ≤ 2 * ‖z - w‖) :
    -Real.log (OCS.pseudoHyp z w) ≤ 5 * Real.log ((a.im + 1) / ‖a - w‖) := by
  have hd : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hD : 0 < ‖z - conj w‖ :=
    norm_pos_iff.2 (OCS.sub_conj_ne_zero_of_im_pos hz0 hw.le)
  have he : 0 < ‖a - w‖ := norm_pos_iff.2 (sub_ne_zero.2 haw)
  have hwim : w.im ≤ 3 * (a.im + 1) / 2 := by
    have h1 := (abs_le.1 ((abs_im_le_norm (a - w)).trans hnear)).1
    rw [sub_im] at h1
    linarith
  have hconj : ‖w - conj w‖ = 2 * w.im := by
    rw [← dist_eq_norm, Complex.dist_self_conj, abs_of_pos hw]
  have hzw' : ‖z - w‖ ≤ 1 / 2 + (a.im + 1) / 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub z a w
    linarith
  have hDle : ‖z - conj w‖ ≤ 9 / 2 * (a.im + 1) := by
    have := norm_sub_le_norm_sub_add_norm_sub z w (conj w)
    linarith
  set x := (a.im + 1) / ‖a - w‖ with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ he]
    linarith
  have hquot : ‖z - conj w‖ / ‖z - w‖ ≤ 9 * x := by
    rw [hx, mul_div_assoc', div_le_div_iff₀ hd he]
    calc ‖z - conj w‖ * ‖a - w‖ ≤ 9 / 2 * (a.im + 1) * (2 * ‖z - w‖) := by
          gcongr
      _ = 9 * (a.im + 1) * ‖z - w‖ := by ring
  have h9 : 9 * x ≤ x ^ 5 := by
    have : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx2 4
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : (5 : ℝ) * Real.log x = Real.log (x ^ 5) := by
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [OCS.pseudoHyp, ← Real.log_inv, inv_div, h5]
  exact Real.log_le_log (div_pos hD hd) (hquot.trans h9)

/-- Points far from `λ`: condition (ii) bounds
`∑ Im λ' / |λ - λ'|²` over `|λ - λ'| > (Im λ + 1) / 2`. -/
theorem ConditionII.exists_sum_far_le (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, ∀ s : Finset ℂ,
      (∀ w ∈ s, w ∈ Λ ∧ (a.im + 1) / 2 < ‖a - w‖) → ∑ w ∈ s, w.im / ‖a - w‖ ^ 2 ≤ K := by
  obtain ⟨K, hK⟩ := hii
  refine ⟨9 * K + 1, by positivity, fun a ha s hs ↦ ?_⟩
  set x : ℝ := a.re with hx
  have hterm : ∀ w ∈ s, w.im / ‖a - w‖ ^ 2 ≤ 9 * (|w.im| / ‖(x : ℂ) - w‖ ^ 2) := by
    intro w hw
    obtain ⟨hwΛ, hfar⟩ := hs w hw
    have hwim := hup w hwΛ
    have haim := hup a ha
    have hd : 0 < ‖a - w‖ := lt_trans (by linarith) hfar
    have hxa : ‖(x : ℂ) - a‖ = a.im := by
      have : (x : ℂ) - a = -(a.im * I) := by
        conv_lhs => rw [← re_add_im a]
        rw [hx]
        ring
      rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hxw : ‖(x : ℂ) - w‖ ≤ 3 * ‖a - w‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) a w
      linarith
    have hxw0 : 0 < ‖(x : ℂ) - w‖ := by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      have := congrArg Complex.im h0
      simp only [sub_im, ofReal_im, zero_im] at this
      linarith
    have hsq : ‖(x : ℂ) - w‖ ^ 2 ≤ 9 * ‖a - w‖ ^ 2 := by
      have := pow_le_pow_left₀ hxw0.le hxw 2
      linarith
    rw [abs_of_pos (by linarith : 0 < w.im), mul_div_assoc', div_le_div_iff₀ (by positivity)
      (by positivity)]
    have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ w.im)
    linarith
  have hsum : ∑ w ∈ s, |w.im| / ‖(x : ℂ) - w‖ ^ 2 ≤ K := by
    have hsub : (s : Set ℂ) ⊆ {w : ℂ | w ∈ Λ ∧ 1 < |w.im|} := fun w hw ↦
      ⟨(hs w hw).1, (hup w (hs w hw).1).trans_le (le_abs_self _)⟩
    have h1 := (tsum_mono_subtype
      (fun w : ℂ ↦ ENNReal.ofReal (|w.im| / ‖(x : ℂ) - w‖ ^ 2)) hsub).trans (hK x)
    rw [Finset.tsum_subtype' s fun w : ℂ ↦ ENNReal.ofReal (|w.im| / ‖(x : ℂ) - w‖ ^ 2),
      ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ by positivity,
      ← ENNReal.ofReal_coe_nnreal] at h1
    exact (ENNReal.ofReal_le_ofReal_iff K.coe_nonneg).1 h1
  calc ∑ w ∈ s, w.im / ‖a - w‖ ^ 2
      ≤ ∑ w ∈ s, 9 * (|w.im| / ‖(x : ℂ) - w‖ ^ 2) := Finset.sum_le_sum hterm
    _ ≤ 9 * K + 1 := by
      rw [← Finset.mul_sum]
      linarith

/-- The points other than `λ`: `∑ -log ρ(z, λ') ≤ (8 K + 5 C) (Im λ + 1)`, where `K` bounds the
sum over the far points and `C` is the constant of condition (i). -/
private theorem sum_neg_log_pseudoHyp_le (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    {K₁ C : ℝ}
    (hfar : ∀ a ∈ Λ, ∀ s : Finset ℂ, (∀ w ∈ s, w ∈ Λ ∧ (a.im + 1) / 2 < ‖a - w‖) →
      ∑ w ∈ s, w.im / ‖a - w‖ ^ 2 ≤ K₁)
    (hN : ∀ w ∈ Λ, integratedCountingFun Λ w (|w.im| + 1) ≤ C * (|w.im| + 1))
    {a z : ℂ} (ha : a ∈ Λ) (hz : ‖z - a‖ ≤ 1 / 2) (hzΛ : z ∉ Λ)
    (hsep : ∀ w ∈ Λ, w ≠ a → ‖a - w‖ ≤ 2 * ‖z - w‖) {T : Finset ℂ}
    (hT : ∀ w ∈ T, w ∈ Λ ∧ w ≠ a) :
    ∑ w ∈ T, -Real.log (OCS.pseudoHyp z w) ≤ (8 * K₁ + 5 * C) * (a.im + 1) := by
  have haim := hup a ha
  have hup0 : ∀ w ∈ Λ, 0 < w.im := fun w hw ↦ one_pos.trans (hup w hw)
  have hz' := abs_le.1 ((abs_im_le_norm (z - a)).trans hz)
  rw [sub_im] at hz'
  have hzpos : 0 < z.im := by linarith [hz'.1]
  rw [← Finset.sum_filter_add_sum_filter_not T fun w ↦ (a.im + 1) / 2 < ‖a - w‖, add_mul]
  gcongr ?_ + ?_
  · have hF := hfar a ha (T.filter fun w ↦ (a.im + 1) / 2 < ‖a - w‖) fun w hw ↦ by
      rw [Finset.mem_filter] at hw
      exact ⟨(hT w hw.1).1, hw.2⟩
    calc ∑ w ∈ T with (a.im + 1) / 2 < ‖a - w‖, -Real.log (OCS.pseudoHyp z w)
        ≤ ∑ w ∈ T with (a.im + 1) / 2 < ‖a - w‖,
            8 * (a.im + 1) * (w.im / ‖a - w‖ ^ 2) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          rw [Finset.mem_filter] at hw
          obtain ⟨hwΛ, hwa⟩ := hT w hw.1
          exact neg_log_pseudoHyp_le_of_far hzpos (hup0 w hwΛ)
            (ne_of_mem_of_not_mem hwΛ hzΛ).symm (by linarith [(abs_le.1
              ((abs_im_le_norm (z - a)).trans hz)).2, sub_im z a])
            (lt_trans (by linarith) hw.2) (hsep w hwΛ hwa)
      _ ≤ 8 * K₁ * (a.im + 1) := by
          rw [← Finset.mul_sum, mul_right_comm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hF (by norm_num)) (by linarith)
  · have hr : 1 ≤ a.im + 1 := by linarith
    have hnear : ∀ w ∈ T.filter (fun w ↦ ¬(a.im + 1) / 2 < ‖a - w‖),
        w ∈ Λ ∧ w ≠ a ∧ ‖a - w‖ ≤ a.im + 1 := fun w hw ↦ by
      rw [Finset.mem_filter, not_lt] at hw
      exact ⟨(hT w hw.1).1, (hT w hw.1).2, by linarith⟩
    have hS := sum_log_le_integratedCountingFun h ha hr hnear
    have hNa := hN a ha
    rw [abs_of_pos (hup0 a ha)] at hNa
    calc ∑ w ∈ T with ¬(a.im + 1) / 2 < ‖a - w‖, -Real.log (OCS.pseudoHyp z w)
        ≤ ∑ w ∈ T with ¬(a.im + 1) / 2 < ‖a - w‖, 5 * Real.log ((a.im + 1) / ‖a - w‖) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          rw [Finset.mem_filter, not_lt] at hw
          obtain ⟨hwΛ, hwa⟩ := hT w hw.1
          exact neg_log_pseudoHyp_le_of_near haim hz hzpos (hup0 w hwΛ)
            (ne_of_mem_of_not_mem hwΛ hzΛ).symm hwa.symm hw.2 (hsep w hwΛ hwa)
      _ ≤ 5 * C * (a.im + 1) := by
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hS.trans hNa) (by norm_num)

/-- **Lower bound of `B`** (p. 9): for `λ ∈ Λ` and `z` with `|z - λ| ≤ 1/2` and
`|λ - λ'| ≤ 2 |z - λ'|` for the other points of `Λ`, `|B(z)| ≥ |z - λ| e^{-K Im λ}`. -/
theorem exists_norm_blaschkeProd_ge (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hi : ConditionI Λ) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Λ, ∀ z : ℂ, ‖z - a‖ ≤ 1 / 2 →
      (∀ w ∈ Λ, w ≠ a → ‖a - w‖ ≤ 2 * ‖z - w‖) →
      ‖z - a‖ * Real.exp (-K * a.im) ≤ ‖OCS.blaschkeProd Λ z‖ := by
  obtain ⟨K₁, hK₁, hfar⟩ := hii.exists_sum_far_le hup
  obtain ⟨C, hC, hN⟩ := hi
  have hup0 : ∀ w ∈ Λ, 0 < w.im := fun w hw ↦ one_pos.trans (hup w hw)
  have hB := hii.isBlaschkeSeq hup
  refine ⟨3 + 2 * (8 * K₁ + 5 * C), by positivity, fun a ha z hz hsep ↦ ?_⟩
  rcases eq_or_ne z a with rfl | hza
  · rw [sub_self, norm_zero, zero_mul]
    exact norm_nonneg _
  have haim := hup a ha
  have hzim : 1 / 2 ≤ z.im := by
    have h1 := (abs_le.1 ((abs_im_le_norm (z - a)).trans hz)).1
    rw [sub_im] at h1
    linarith
  have hzpos : 0 < z.im := by linarith
  have hzΛ : z ∉ Λ := fun hzm ↦ by
    have h1 := hsep z hzm hza
    rw [sub_self, norm_zero, mul_zero] at h1
    exact hza (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  have hd : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza)
  have hBpos : 0 < ‖OCS.blaschkeProd Λ z‖ :=
    norm_pos_iff.2 fun h0 ↦ hzΛ ((OCS.blaschkeProd_eq_zero_iff hup0 hB hzpos).1 h0)
  have hrest : ∀ T : Finset ℂ, (∀ w ∈ T, w ∈ Λ ∧ w ≠ a) →
      ∑ w ∈ T, -Real.log (OCS.pseudoHyp z w) ≤ (8 * K₁ + 5 * C) * (a.im + 1) :=
    fun T hT ↦ sum_neg_log_pseudoHyp_le h hup hfar hN ha hz hzΛ hsep hT
  -- The factor of `a` itself.
  have hself : Real.log ‖z - a‖ - 3 * a.im ≤ Real.log (OCS.pseudoHyp z a) :=
    le_log_pseudoHyp_self haim hz hzpos hza
  have hlog : Real.log ‖z - a‖ - 3 * a.im - (8 * K₁ + 5 * C) * (a.im + 1) ≤
      Real.log ‖OCS.blaschkeProd Λ z‖ := by
    have hs := OCS.hasSum_log_pseudoHyp hup0 hB hzpos hzΛ
    refine ge_of_tendsto hs (Filter.eventually_atTop.2 ⟨{⟨a, ha⟩}, fun u hu ↦ ?_⟩)
    have hau : (⟨a, ha⟩ : Λ) ∈ u := hu (Finset.mem_singleton_self _)
    have h1 := hrest ((u.erase ⟨a, ha⟩).map (Function.Embedding.subtype _)) fun w hw ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
      exact ⟨v.property, fun e ↦ (Finset.mem_erase.1 hv).1 (Subtype.ext e)⟩
    rw [Finset.sum_map, Finset.sum_neg_distrib] at h1
    simp only [Function.Embedding.subtype_apply] at h1
    rw [← Finset.add_sum_erase u _ hau]
    linarith
  have hfinal : -(3 + 2 * (8 * K₁ + 5 * C)) * a.im ≤
      -3 * a.im - (8 * K₁ + 5 * C) * (a.im + 1) := by
    have : (8 * K₁ + 5 * C) * (a.im + 1) ≤ (8 * K₁ + 5 * C) * (2 * a.im) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [← Real.log_le_log_iff (by positivity) hBpos, Real.log_mul hd.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  linarith

end BernsteinAlgebra
