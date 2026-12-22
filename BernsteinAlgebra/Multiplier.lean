/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Defs
public import OrtegaCerdaSeip.Sufficiency.Potentials
public import OrtegaCerdaSeip.Lemma3.Main

/-!
# The function `F = h G` for a sequence in `{Im z > 1}`

Section 3.2 of Massaneda and Ortega-Cerdà, p. 9.  Let `Λ ⊆ {Im z > 1}` satisfy condition (ii).
We take the canonical product `G` with zero set `Λ`, the Blaschke product `B`,
`φ = log |G / B|` in the upper half-plane and `φ = log |G|` in the lower one, `Ψ = N |Im z| - φ`,
and the multiplier `h` of `Ψ` of Lemma 3 of [OS99].  Then `F = h G` satisfies
`|F| ≤ K e^{N |Im z|}`, has simple zeros at the points of `Λ`, and
`|F| ≥ c e^{N |Im z|} |B|` for `Im z ≥ 1/2` (`exists_upper_generating`).

## Implementation notes

* The paper takes any entire function `G` with zero set `Λ₊`.  Here the convergence factors are the
  real numbers `c_λ = upperConv λ`, so no harmonic correction is needed.
* `OCS.lemma3` is existential and does not locate the zeros of the multiplier, so
  `h = OCS.multF m 0` is used directly.  `Λ` need not satisfy the two-sided Carleson condition,
  hence only the lemmas of the vendored files without that hypothesis are used.

See `blueprint/M09_Multiplier.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- Condition (ii) for a sequence in `{Im z > 1}`, with real sums: the Poisson sums
`∑ P_{Im λ}(t - Re λ)` converge and are bounded in `t`. -/
theorem ConditionII.exists_tsum_poissonKer_le (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      Summable (fun w : Λ ↦ OCS.poissonKer (w : ℂ).im (w : ℂ).re t) ∧
        ∑' w : Λ, OCS.poissonKer (w : ℂ).im (w : ℂ).re t ≤ K := by
  obtain ⟨K, hK⟩ := hii
  refine ⟨K / Real.pi + 1, by positivity, fun t ↦ ?_⟩
  have hS : {w : ℂ | w ∈ Λ ∧ 1 < |w.im|} = Λ := by
    ext w
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hup w h).trans_le (le_abs_self _)⟩⟩
  have hnn : ∀ w : Λ, 0 ≤ OCS.poissonKer (w : ℂ).im (w : ℂ).re t := fun w ↦
    OCS.poissonKer_nonneg (zero_le_one.trans (hup w w.property).le) _ _
  have he : ∀ w : Λ, ENNReal.ofReal (OCS.poissonKer (w : ℂ).im (w : ℂ).re t) =
      ENNReal.ofReal Real.pi⁻¹ *
        ENNReal.ofReal (|(w : ℂ).im| / ‖(t : ℂ) - w‖ ^ 2) := fun w ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), abs_of_pos (one_pos.trans (hup w w.property)),
      OCS.norm_sub_sq_eq, OCS.poissonKer]
    simp only [ofReal_re, ofReal_im, zero_sub, neg_sq]
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul _ Real.pi]
  have h := hK t
  rw [tsum_congr_set_coe (fun w : ℂ ↦ ENNReal.ofReal (|w.im| / ‖(t : ℂ) - w‖ ^ 2)) hS] at h
  have h' : ∑' w : Λ, ENNReal.ofReal (OCS.poissonKer (w : ℂ).im (w : ℂ).re t) ≤
      ENNReal.ofReal (K / Real.pi) := by
    rw [tsum_congr he, ENNReal.tsum_mul_left, div_eq_inv_mul,
      ENNReal.ofReal_mul (p := Real.pi⁻¹) (by positivity), ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right h _
  obtain ⟨h1, h2⟩ := OCS.summable_and_tsum_le_of_ofReal hnn (by positivity) h'
  exact ⟨h1, h2.trans (le_add_of_nonneg_right zero_le_one)⟩

/-- A sequence in `{Im z > 1}` that satisfies condition (ii) is a Blaschke sequence of the upper
half-plane. -/
theorem ConditionII.isBlaschkeSeq (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    OCS.IsBlaschkeSeq Λ := by
  refine ⟨fun w hw ↦ (one_pos.trans (hup w hw)).ne', ?_⟩
  obtain ⟨K, -, hK⟩ := hii.exists_tsum_poissonKer_le hup
  refine ((hK 0).1.mul_left Real.pi).congr fun w ↦ ?_
  rw [abs_of_pos (one_pos.trans (hup w w.property)), OCS.norm_sq_eq_re_im, OCS.poissonKer]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The convergence factor `c_λ` of the canonical product `G`: the real number
`OCS.poissonConv (Im λ) (Re λ)`. -/
def upperConv (w : ℂ) : ℝ :=
  OCS.poissonConv w.im w.re

/-- The canonical product `G(z) = ∏ (1 - z / λ) e^{c_λ z}` converges. -/
theorem ConditionII.isGenusOneData (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    OCS.IsGenusOneData Λ (fun w ↦ (upperConv w : ℂ)) := by
  have hB := (hii.isBlaschkeSeq hup).2
  have h0 : (0 : ℂ) ∉ Λ := fun h ↦ by
    have := hup 0 h
    norm_num at this
  have hsq : Summable fun w : Λ ↦ ‖(w : ℂ)‖⁻¹ ^ 2 := by
    refine hB.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun w ↦ ?_
    rw [inv_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right ((hup w w.property).le.trans (le_abs_self _)) (sq_nonneg _)
  refine ⟨h0, hsq, ?_⟩
  refine Summable.of_norm_bounded_eventually (hB.mul_left (13 / 2)) ?_
  filter_upwards [hsq.tendsto_cofinite_zero.eventually_lt_const
    (show (0 : ℝ) < 1 / 4 by norm_num)] with w hw
  have him : 0 < (w : ℂ).im := one_pos.trans (hup w w.property)
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr fun h ↦ h0 (h ▸ w.property)
  have h2 : 2 < ‖(w : ℂ)‖ := by
    have h : ‖(w : ℂ)‖⁻¹ < 2⁻¹ :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hw.trans_eq (by norm_num))
    exact (inv_lt_inv₀ hn two_pos).mp h
  have hsqn := OCS.norm_sq_eq_re_im (w : ℂ)
  have hc := OCS.abs_poissonConv_sub_le him (ξ := (w : ℂ).re)
    (by rw [← hsqn]; nlinarith)
  rw [← hsqn, Real.sqrt_sq hn.le] at hc
  have hre : ((w : ℂ)⁻¹).re = (w : ℂ).re / ‖(w : ℂ)‖ ^ 2 := by
    rw [inv_re, normSq_eq_norm_sq]
  have hi : |((w : ℂ)⁻¹).im| = (w : ℂ).im / ‖(w : ℂ)‖ ^ 2 := by
    rw [inv_im, normSq_eq_norm_sq, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have h3 : 11 * (w : ℂ).im / ‖(w : ℂ)‖ ^ 3 ≤ 11 / 2 * ((w : ℂ).im / ‖(w : ℂ)‖ ^ 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 11 * (w : ℂ).im * ‖(w : ℂ)‖ ^ 2 * (‖(w : ℂ)‖ - 2) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  rw [norm_norm, abs_of_pos him]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, abs_neg, hi, hre, upperConv]
  linarith

/-- The density `m(t) = N / π - ∑ P_{Im λ}(t - Re λ)` of `Ψ` on the real line, `2 π m = ΔΨ`. -/
def upperWeight (N : ℝ) (Λ : Set ℂ) (t : ℝ) : ℝ :=
  N / Real.pi - ∑' w : Λ, OCS.poissonKer (w : ℂ).im (w : ℂ).re t

/-- `ΔΨ ≃ dx` on the real line if `N` is large. -/
theorem ConditionII.exists_isMultWeight (hup : ∀ w ∈ Λ, 1 < w.im)
    (hii : ConditionII Λ) :
    ∃ N : ℝ, 0 < N ∧ OCS.IsMultWeight (upperWeight N Λ) (N / (2 * Real.pi)) (N / Real.pi) := by
  have : Countable Λ := (hii.isGenusOneData hup).countable.to_subtype
  obtain ⟨K, hK0, hK⟩ := hii.exists_tsum_poissonKer_le hup
  have hpos : ∀ w : Λ, 0 < (w : ℂ).im := fun w ↦ one_pos.trans (hup w w.property)
  have ha : 2 * Real.pi * K / (2 * Real.pi) = K := by field_simp
  have hb : 2 * Real.pi * K / Real.pi = 2 * K := by field_simp
  refine ⟨2 * Real.pi * K, by positivity, ?_, by rw [ha]; exact hK0, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact measurable_const.sub
      (Measurable.tsum fun w : Λ ↦ (OCS.continuous_poissonKer (hpos w) _).measurable)
  · rw [ha, upperWeight, hb]
    linarith [(hK t).2]
  · rw [upperWeight]
    exact sub_le_self _ (tsum_nonneg fun w : Λ ↦ OCS.poissonKer_nonneg (hpos w).le _ _)

section

open OCS

/-- `Ψ = N |Im z| - φ` is the potential of its density: `φ(z) + U_m(z) = N |Im z|`, where
`φ(z) = ∑_λ (log |z - λ^*| - log |λ| + c_λ Re z)`, `λ^* = conj λ` if `Im z > 0` and `λ^* = λ`
otherwise. -/
theorem suffPhi_add_multU (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ)
    (N : ℝ) (z : ℂ) :
    OCS.suffPhi Λ upperConv z + OCS.multU (upperWeight N Λ) 0 z = N * |z.im| := by
  have : Countable Λ := (hii.isGenusOneData hup).countable.to_subtype
  obtain ⟨B, -, hB⟩ := hii.exists_tsum_poissonKer_le hup
  have hw : IsMultWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hk := integrable_multUIntegrand hw z
  set k := multUIntegrand (fun _ ↦ (1 : ℝ)) z with hk_def
  set q : Λ → ℝ → ℝ := fun w t ↦ poissonKer (w : ℂ).im (w : ℂ).re t with hq
  set Q : ℝ → ℝ := fun t ↦ ∑' w : Λ, q w t with hQ
  have hpos : ∀ w : Λ, 0 < (w : ℂ).im := fun w ↦ one_pos.trans (hup w w.property)
  have hqnn : ∀ w t, 0 ≤ q w t := fun w t ↦ poissonKer_nonneg (hpos w).le _ _
  have hqmeas : ∀ w, Measurable (q w) := fun w ↦ (continuous_poissonKer (hpos w) _).measurable
  have hQmeas : Measurable Q := Measurable.tsum hqmeas
  have hQnn : ∀ t, 0 ≤ Q t := fun t ↦ tsum_nonneg (hqnn · t)
  have hmU : ∀ w : Λ, multU (q w) 0 z = ∫ t, k t * q w t := fun w ↦ by
    rw [multU_eq, add_zero]
    congr 1
    funext t
    simp only [multUIntegrand, hk_def, mul_one]
  have hkQ : Integrable fun t ↦ k t * Q t := by
    refine (hk.norm.mul_const B).mono' (hk.aestronglyMeasurable.mul hQmeas.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (hQnn t)]
    exact mul_le_mul_of_nonneg_left (hB t).2 (norm_nonneg _)
  have hsum : HasSum (fun w : Λ ↦ ∫ t, k t * q w t) (∫ t, k t * Q t) := by
    refine hasSum_integral_of_dominated_convergence (fun w t ↦ ‖k t‖ * q w t)
      (fun w ↦ hk.aestronglyMeasurable.mul (hqmeas w).aestronglyMeasurable)
      (fun w ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ (hB t).1.mul_left _) ?_
      (ae_of_all _ fun t ↦ (hB t).1.hasSum.mul_left (k t))
    · rw [norm_mul, Real.norm_of_nonneg (hqnn w t)]
    · simp_rw [tsum_mul_left]
      refine hkQ.norm.congr (ae_of_all _ fun t ↦ ?_)
      simp only [hQ]
      rw [norm_mul, Real.norm_of_nonneg (hQnn t)]
  have hU : multU (upperWeight N Λ) 0 z = N * |z.im| - ∫ t, k t * Q t := by
    rw [multU_eq, add_zero]
    have e : ∀ t, multUIntegrand (upperWeight N Λ) z t = N / Real.pi * k t - k t * Q t := by
      intro t
      simp only [multUIntegrand, upperWeight, hk_def, hQ, hq]
      ring
    simp_rw [e]
    rw [integral_sub (hk.const_mul _) hkQ, integral_const_mul]
    have h1 : ∫ t, k t = Real.pi * |z.im| := by
      rw [← multU_one z, multU_eq, add_zero]
    rw [h1]
    field_simp
  have hphi : suffPhi Λ upperConv z = ∫ t, k t * Q t := by
    rw [← hsum.tsum_eq, suffPhi]
    refine tsum_congr fun w ↦ ?_
    rw [← hmU w, hq]
    simp only
    rw [multU_poissonKer (hpos w), abs_of_pos (hpos w), upperConv, Complex.re_add_im]
  rw [hU, hphi]; ring

end

/-- `log |G| = φ + log |B|` in the upper half-plane. -/
theorem log_norm_canonicalProd_eq (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) {z : ℂ}
    (hz : 0 < z.im) (hzΛ : z ∉ Λ) :
    Real.log ‖OCS.canonicalProd Λ (fun w ↦ (upperConv w : ℂ)) z‖ =
      OCS.suffPhi Λ upperConv z + Real.log ‖OCS.blaschkeProd Λ z‖ := by
  have hG := hii.isGenusOneData hup
  have h1 := OCS.hasSum_log_norm_canonicalProd hG hzΛ
  have h2 := OCS.hasSum_log_pseudoHyp (fun w hw ↦ one_pos.trans (hup w hw))
    (hii.isBlaschkeSeq hup) hz hzΛ
  have h3 : OCS.suffPhi Λ upperConv z =
      Real.log ‖OCS.canonicalProd Λ (fun w ↦ (upperConv w : ℂ)) z‖ -
        Real.log ‖OCS.blaschkeProd Λ z‖ := by
    refine ((h1.sub h2).congr_fun fun w ↦ ?_).tsum_eq
    have hne : z ≠ (w : ℂ) := fun h ↦ hzΛ (h ▸ w.property)
    rw [OCS.phiTerm_eq (hG.ne_zero w.property) hne,
      OCS.phiDefect_sameSide hne.symm
        (mul_pos (one_pos.trans (hup w w.property)) hz), ← sub_eq_add_neg]
  rw [h3, sub_add_cancel]

section Bounds

open OCS

/-- The multiplier of [OS99, Lemma 3] satisfies `|h| ≤ K e^U` on the whole plane. -/
private theorem norm_multF_le_exp {m : ℝ → ℝ} {a b : ℝ} (hw : OCS.IsMultWeight m a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, ‖multF m 0 z‖ ≤ K * Real.exp (multU m 0 z) := by
  obtain ⟨c₁, c₂, -, h2, h⟩ := multF_estimate_two hw 0
  have ha := hw.pos
  refine ⟨max (c₂ * (3 / a + 1)) (Real.exp (Real.pi / (2 * a))), by positivity, fun z ↦ ?_⟩
  by_cases hz : |z.im| ≤ 1
  · obtain ⟨i, hi, -, hd⟩ := exists_infDist_multGammaC_eq hw z
    have hb := multBary_mem hw i
    have hp : 0 < a / (2 * b ^ 2) := by have := hw.b_pos; positivity
    have h3 := norm_ofReal_sub_le_of_near hw hz hi (t := multBary m i)
      ⟨by linarith [hb.1], by linarith [hb.2]⟩
    rw [norm_sub_rev, ← hd] at h3
    have h4 := (h z hz).2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left h3 h2.le).trans (le_max_left _ _)
  · push Not at hz
    have hz0 : z.im ≠ 0 := fun h ↦ by norm_num [h] at hz
    have h1 := log_norm_multF_sub_multU_eq_multG hw 0 hz0
    have h5 := (Complex.abs_re_le_norm _).trans (norm_multG_le hw hz0)
    have h6 : Real.pi / (2 * a) / |z.im| ≤ Real.pi / (2 * a) :=
      div_le_self (by positivity) hz.le
    have h7 : multF m 0 z ≠ 0 := by
      rw [← exp_multL hw 0 hz0]; exact Complex.exp_ne_zero _
    rw [← Real.exp_log (norm_pos_iff.mpr h7)]
    have h8 : Real.log ‖multF m 0 z‖ ≤ Real.pi / (2 * a) + multU m 0 z := by
      have := abs_le.mp (h5.trans h6); linarith [this.1]
    refine (Real.exp_le_exp.mpr h8).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- `log |h| ≥ U - π / a` for `Im z ≥ 1/2`. -/
private theorem le_log_norm_multF {m : ℝ → ℝ} {a b : ℝ} (hw : OCS.IsMultWeight m a b)
    {z : ℂ} (hz : 1 / 2 ≤ z.im) :
    multU m 0 z - Real.pi / a ≤ Real.log ‖multF m 0 z‖ := by
  have ha := hw.pos
  have hz0 : z.im ≠ 0 := by linarith
  have h1 := log_norm_multF_sub_multU_eq_multG hw 0 hz0
  have h5 := (Complex.abs_re_le_norm _).trans (norm_multG_le hw hz0)
  have h6 : Real.pi / (2 * a) / |z.im| ≤ Real.pi / a := by
    rw [abs_of_pos (by linarith), div_div, div_le_div_iff₀ (by positivity) ha]
    have : a * 1 ≤ a * (2 * z.im) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    nlinarith [Real.pi_pos]
  have := abs_le.mp (h5.trans h6); linarith [this.2]

end Bounds

/-- **The function `F = h G`** (p. 9): `|F(z)| ≤ K e^{N |Im z|}` on `ℂ`, `F` has simple zeros at the
points of `Λ`, no other zero in `{Im z > 0}`, and `|F(z)| ≥ c e^{N |Im z|} |B(z)|` for
`Im z ≥ 1/2`. -/
theorem exists_upper_generating (hup : ∀ w ∈ Λ, 1 < w.im)
    (hii : ConditionII Λ) :
    ∃ (F : ℂ → ℂ) (N c K : ℝ), 0 < N ∧ 0 < c ∧ 0 < K ∧ Differentiable ℂ F ∧
      (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (N * |z.im|)) ∧
      (∀ w ∈ Λ, F w = 0 ∧ deriv F w ≠ 0) ∧ (∀ z : ℂ, 0 < z.im → F z = 0 → z ∈ Λ) ∧
      ∀ z : ℂ, 1 / 2 ≤ z.im → c * Real.exp (N * z.im) * ‖OCS.blaschkeProd Λ z‖ ≤ ‖F z‖ := by
  obtain ⟨N, hN, hw⟩ := hii.exists_isMultWeight hup
  set m := upperWeight N Λ
  set a := N / (2 * Real.pi)
  obtain ⟨K, hK, hup_h⟩ := norm_multF_le_exp hw
  have hG := hii.isGenusOneData hup
  have hB := hii.isBlaschkeSeq hup
  have hup0 : ∀ w ∈ Λ, 0 < w.im := fun w hw ↦ one_pos.trans (hup w hw)
  set h := OCS.multF m 0
  set G := OCS.canonicalProd Λ (fun w ↦ (upperConv w : ℂ))
  have hh : Differentiable ℂ h := OCS.differentiable_multF hw 0
  have hGd : Differentiable ℂ G := OCS.differentiable_canonicalProd hG
  have hh0 : ∀ z : ℂ, 0 < z.im → h z ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨γ, -, rfl⟩ := (OCS.multF_eq_zero_iff hw 0 z).mp h0
    simp at hz
  have hG0 : ∀ z : ℂ, G z = 0 ↔ z ∈ Λ := fun z ↦ OCS.canonicalProd_eq_zero_iff hG
  have hid : ∀ z : ℂ, OCS.suffPhi Λ upperConv z + OCS.multU m 0 z = N * |z.im| :=
    suffPhi_add_multU hup hii N
  refine ⟨fun z ↦ h z * G z, N, Real.exp (-(Real.pi / a)), K, hN, Real.exp_pos _, hK,
    hh.mul hGd, fun z ↦ ?_, fun w hwΛ ↦ ⟨?_, ?_⟩, fun z hz h0 ↦ ?_, fun z hz ↦ ?_⟩
  · change ‖h z * G z‖ ≤ _
    by_cases hz : z ∈ Λ
    · rw [(hG0 z).mpr hz, mul_zero, norm_zero]
      positivity
    have hGz : ‖G z‖ ≤ Real.exp (OCS.suffPhi Λ upperConv z) := by
      rw [← Real.exp_log (norm_pos_iff.mpr (mt (hG0 z).mp hz))]
      exact Real.exp_le_exp.mpr (OCS.log_norm_canonicalProd_le_suffPhi hG hz)
    rw [norm_mul, ← hid z, add_comm, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (hup_h z) hGz (norm_nonneg _) (by positivity)
  · simp only [(hG0 w).mpr hwΛ, mul_zero]
  · rw [deriv_fun_mul (hh w) (hGd w), (hG0 w).mpr hwΛ, mul_zero, zero_add]
    exact mul_ne_zero (hh0 w (hup0 w hwΛ)) (OCS.deriv_canonicalProd_ne_zero hG hwΛ)
  · exact (hG0 z).mp ((mul_eq_zero.mp h0).resolve_left (hh0 z hz))
  change _ ≤ ‖h z * G z‖
  have hz0 : 0 < z.im := by linarith
  by_cases hzΛ : z ∈ Λ
  · rw [(OCS.blaschkeProd_eq_zero_iff hup0 hB hz0).mpr hzΛ, norm_zero, mul_zero]
    exact norm_nonneg _
  have hBz : 0 < ‖OCS.blaschkeProd Λ z‖ :=
    norm_pos_iff.mpr (mt (OCS.blaschkeProd_eq_zero_iff hup0 hB hz0).mp hzΛ)
  have hhz : 0 < ‖h z‖ := norm_pos_iff.mpr (hh0 z hz0)
  have hGz : 0 < ‖G z‖ := norm_pos_iff.mpr (mt (hG0 z).mp hzΛ)
  have h1 : OCS.multU m 0 z - Real.pi / a ≤ Real.log ‖h z‖ := le_log_norm_multF hw hz
  have h2 : Real.log ‖G z‖ = OCS.suffPhi Λ upperConv z + Real.log ‖OCS.blaschkeProd Λ z‖ :=
    log_norm_canonicalProd_eq hup hii hz0 hzΛ
  have h3 := hid z
  rw [abs_of_pos hz0] at h3
  rw [norm_mul, ← Real.exp_log (mul_pos hhz hGz), Real.log_mul hhz.ne' hGz.ne',
    ← Real.exp_log hBz, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end BernsteinAlgebra
