/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Basic
public import OrtegaCerdaSeip.Sufficiency.HA

/-!
# Lemma 4: a perturbation of the sine

Lemma 4 (pp. 6–7 of Massaneda and Ortega-Cerdà, *Interpolation sequences for the Bernstein
algebra*): a function of sine type that vanishes at `0` and whose other zeros are away from a
separated set `Λ`, with bounds that show how they depend on the separation `δ`.

* `exists_perturbed_sine`: move the zeros `k` of `sin (π z)` to `k + i η_k`. This is the perturbed
  product of the formalization of [OS99] (vendored in `OrtegaCerdaSeip/`) for the constant weight,
  translated by `1/2`; the constants of its bounds do not depend on `η`. The bounds hold first off
  the two zero sets and extend to the whole plane by density.
* `lemma4`: take `η_k = 2 δ` for the `k ≠ 0` which are `δ`-close to `Λ`, and `η_k = 0` otherwise.

See `blueprint/M04_SineType.md`.
-/

open Metric Set Complex

@[expose] public noncomputable section

namespace BernsteinAlgebra

open OCS in
private theorem perturbedGammaC_eq_range_pertPt (m δ : ℝ → ℝ) :
    perturbedGammaC m δ = range (pertPt m δ) := by
  simp only [perturbedGammaC, multGamma, ← range_comp]
  rfl

open OCS in
private theorem isMultWeight_one : IsMultWeight (fun _ : ℝ ↦ (1 : ℝ)) 1 1 :=
  ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

open OCS in
private theorem multPt_one (j : ℤ) : multPt (fun _ ↦ 1) j = j := by
  have : {x : ℝ | (j : ℝ) ≤ multPrim (fun _ ↦ 1) x} = Ici (j : ℝ) := by
    ext x; simp [multPrim]
  rw [multPt, this, csInf_Ici]

open OCS in
/-- For the weight `1` the zeros of the function of [OS99] are `j + 1/2`. -/
private theorem multBary_one (j : ℤ) : multBary (fun _ ↦ 1) j = j + 1 / 2 := by
  rw [multBary, multPt_one, multPt_one]
  simp only [mul_one, integral_id]
  push_cast; ring

open OCS in
/-- The zeros of the perturbed product for the weight `1`. -/
private lemma perturbedF_one_eq_zero_iff {δ : ℝ → ℝ} (hδ : ∀ t, |δ t| ≤ 1 / 2) (z : ℂ) :
    perturbedF (fun _ ↦ 1) 0 δ z = 0 ↔ z ∈ perturbedGammaC (fun _ ↦ 1) δ := by
  rw [perturbedF, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _),
    canonicalProd_eq_zero_iff (isGenusOneData_perturbedGammaC isMultWeight_one hδ)]

open OCS in
/-- The two bounds of the perturbed product for the weight `1`, in the whole plane and with a
constant that does not depend on the perturbation. -/
private lemma exists_perturbedF_one_bounds :
    ∃ K : ℝ, ∀ δ : ℝ → ℝ, (∀ t, |δ t| ≤ 1 / 2) →
      (∀ z, ‖perturbedF (fun _ ↦ 1) 0 δ z‖ ≤ Real.exp K * Real.exp (Real.pi * |z.im|)) ∧
      ∀ z, Real.exp (-K) * min 1 (infDist z (perturbedGammaC (fun _ ↦ 1) δ)) *
        Real.exp (Real.pi * |z.im|) ≤ ‖perturbedF (fun _ ↦ 1) 0 δ z‖ := by
  obtain ⟨K, hK⟩ := exists_abs_log_norm_perturbedF_sub_le isMultWeight_one 0
  refine ⟨K, fun δ hδ ↦ ?_⟩
  have hzero := perturbedF_one_eq_zero_iff hδ
  have hdP := differentiable_perturbedF isMultWeight_one hδ 0
  have hdense : Dense ((multGammaC (fun _ ↦ 1) ∪ perturbedGammaC (fun _ ↦ 1) δ)ᶜ) := by
    apply Set.Countable.dense_compl ℝ
    rw [perturbedGammaC_eq_range_pertPt, multGammaC_eq_range]
    exact (countable_range _).union (countable_range _)
  have hU : ∀ z, multU (fun _ ↦ 1) 0 z = Real.pi * |z.im| := multU_one
  have hK' := hK δ hδ
  generalize perturbedF (fun _ ↦ 1) 0 δ = P at *
  constructor
  · have hcl : IsClosed {z | ‖P z‖ ≤ Real.exp K * Real.exp (Real.pi * |z.im|)} :=
      isClosed_le hdP.continuous.norm (by fun_prop)
    intro z
    refine hcl.closure_subset_iff.mpr (fun w hw ↦ ?_) (hdense z)
    simp only [mem_compl_iff, mem_union, not_or] at hw
    have h := (abs_le.mp (hK' w hw.1 hw.2)).2
    have hmin : Real.log (min 1 (infDist w (perturbedGammaC (fun _ ↦ 1) δ))) ≤ 0 :=
      Real.log_nonpos (le_min zero_le_one infDist_nonneg) (min_le_left _ _)
    have hF : P w ≠ 0 := fun h ↦ hw.2 ((hzero w).1 h)
    change ‖P w‖ ≤ _
    rw [hU] at h
    rw [← Real.exp_log (norm_pos_iff.mpr hF), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hcl : IsClosed {z | Real.exp (-K) * min 1 (infDist z (perturbedGammaC (fun _ ↦ 1) δ)) *
      Real.exp (Real.pi * |z.im|) ≤ ‖P z‖} :=
      isClosed_le ((continuous_const.mul (continuous_const.min (continuous_infDist_pt _))).mul
        (by fun_prop)) hdP.continuous.norm
    intro z
    refine hcl.closure_subset_iff.mpr (fun w hw ↦ ?_) (hdense z)
    simp only [mem_compl_iff, mem_union, not_or] at hw
    have h := (abs_le.mp (hK' w hw.1 hw.2)).1
    have hF : P w ≠ 0 := fun h ↦ hw.2 ((hzero w).1 h)
    change _ ≤ ‖P w‖
    rcases (le_min zero_le_one infDist_nonneg :
      0 ≤ min 1 (infDist w (perturbedGammaC (fun _ ↦ 1) δ))).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, zero_mul]; exact norm_nonneg _
    rw [hU] at h
    rw [← Real.exp_log (norm_pos_iff.mpr hF), ← Real.exp_log h0, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

open OCS in
/-- Uniform form of the estimate of the perturbed product: if the zeros `k ∈ ℤ` of `sin (π z)` are
moved to `k + i η_k`, `|η_k| ≤ 1/2`, there is an entire function with these zeros and
`c e^{π |Im z|} min(1, dist(z, zeros)) ≤ |F(z)| ≤ K e^{π |Im z|}`, where `c` and `K` do not
depend on `η`. -/
theorem exists_perturbed_sine :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ η : ℤ → ℝ, (∀ k, |η k| ≤ 1 / 2) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ k : ℤ, F ((k : ℂ) + η k * I) = 0) ∧
        (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧
        ∀ z : ℂ, ∀ d : ℝ, d ≤ 1 → (∀ k : ℤ, d ≤ ‖z - ((k : ℂ) + η k * I)‖) →
          c * d * Real.exp (Real.pi * |z.im|) ≤ ‖F z‖ := by
  obtain ⟨K, hK⟩ := exists_perturbedF_one_bounds
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, Real.exp_pos _, fun η hη ↦ ?_⟩
  set δ : ℝ → ℝ := fun t ↦ η ⌊t⌋ with hδdef
  have hδ : ∀ t, |δ t| ≤ 1 / 2 := fun t ↦ hη _
  have hpt : ∀ j : ℤ, pertPt (fun _ ↦ 1) δ j = (j : ℂ) + η j * I + 1 / 2 := by
    intro j
    have : ⌊(j : ℝ) + 1 / 2⌋ = j := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    simp only [pertPt, multBary_one, hδdef, this]
    push_cast; ring
  obtain ⟨hup, hlow⟩ := hK δ hδ
  have hne : (perturbedGammaC (fun _ ↦ 1) δ).Nonempty := by
    rw [perturbedGammaC_eq_range_pertPt]; exact range_nonempty _
  refine ⟨fun z ↦ perturbedF (fun _ ↦ 1) 0 δ (z + 1 / 2),
    (differentiable_perturbedF isMultWeight_one hδ 0).comp (by fun_prop), fun k ↦ ?_,
    fun z ↦ ?_, fun z d hd1 h ↦ ?_⟩
  · refine (perturbedF_one_eq_zero_iff hδ _).2 ?_
    rw [perturbedGammaC_eq_range_pertPt]; exact ⟨k, hpt k⟩
  · simpa using hup (z + 1 / 2)
  · have h1 : d ≤ min 1 (infDist (z + 1 / 2) (perturbedGammaC (fun _ ↦ 1) δ)) := by
      refine le_min hd1 ?_
      rw [le_infDist hne, perturbedGammaC_eq_range_pertPt]
      rintro _ ⟨j, rfl⟩
      rw [dist_eq_norm, hpt]
      convert h j using 2; ring
    have h2 := hlow (z + 1 / 2)
    have e : (z + 1 / 2).im = z.im := by simp
    rw [e] at h2
    refine le_trans ?_ h2
    gcongr

/-- **Lemma 4** (p. 6), quantitative form.  There are absolute constants `c, K > 0` such that, if
the points of `Λ` in the strip `|Im z| < 1` are at mutual distances `≥ 10 δ`, `0 < δ ≤ 1/20`, then
some entire `F` satisfies `|F(z)| ≤ K e^{π |Im z|}`, `F(0) = 0`, `|F(λ)| ≥ c δ` if `|λ| ≥ δ` and
`|F(λ)| ≥ c |λ|` if `|λ| < δ`. -/
theorem lemma4 :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (Λ : Set ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 20 →
      (∀ a ∈ Λ, ∀ b ∈ Λ, |a.im| < 1 → |b.im| < 1 → a ≠ b → 10 * δ ≤ ‖a - b‖) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧
        F 0 = 0 ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → c * δ ≤ ‖F w‖) ∧ ∀ w ∈ Λ, ‖w‖ < δ → c * ‖w‖ ≤ ‖F w‖ := by
  classical
  obtain ⟨c, K, hc, hK, H⟩ := exists_perturbed_sine
  refine ⟨c, K, hc, hK, fun Λ δ hδ hδ1 hsep ↦ ?_⟩
  set η : ℤ → ℝ := fun k ↦ if k ≠ 0 ∧ ∃ w ∈ Λ, ‖w - k‖ < δ then 2 * δ else 0 with hη
  obtain ⟨F, hF, h0, hu, hl⟩ := H η (fun k ↦ by
    simp only [hη]; split_ifs
    · rw [abs_of_pos (by linarith)]; linarith
    · norm_num)
  have claim : ∀ w ∈ Λ, ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - ((k : ℂ) + η k * I)‖ := by
    intro w hw k hk
    by_cases hI : ∃ w ∈ Λ, ‖w - k‖ < δ
    · have e : η k = 2 * δ := by simp only [hη]; rw [ite_eq_left ⟨hk, hI⟩]
      obtain ⟨v, hv, hvk⟩ := hI
      have n2 : ‖(η k : ℂ) * I‖ = 2 * δ := by
        rw [norm_mul, Complex.norm_I, mul_one, e, norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have t : ∀ u : ℂ, u - ((k : ℂ) + η k * I) = (u - k) - η k * I := fun u ↦ by ring
      by_cases hwv : w = v
      · subst hwv
        rw [t, norm_sub_rev]
        have := norm_sub_norm_le ((η k : ℂ) * I) (w - k)
        linarith
      · have h3 := norm_sub_norm_le (w - k) ((η k : ℂ) * I)
        by_cases hi : |w.im| < 1
        · have hvi : |v.im| < 1 := by
            have := abs_im_le_add_of_norm_sub_le hvk.le
            rw [intCast_im, abs_zero, zero_add] at this
            linarith
          have h1 := hsep w hw v hv hi hvi hwv
          have h2 : ‖w - v‖ ≤ ‖w - k‖ + ‖v - k‖ := by
            rw [show w - v = (w - k) - (v - k) by ring]; exact norm_sub_le _ _
          rw [t]; linarith
        · have h1 := Complex.abs_im_le_norm (w - k)
          rw [sub_im, intCast_im, sub_zero] at h1
          rw [t]; push Not at hi; linarith
    · have e : η k = 0 := by simp only [hη]; rw [ite_eq_right (fun h ↦ hI h.2)]
      push Not at hI
      simpa [e] using hI w hw
  have e0 : η 0 = 0 := by simp [hη]
  have key : ∀ w ∈ Λ, ∀ d, 0 ≤ d → d ≤ δ → d ≤ ‖w‖ → c * d ≤ ‖F w‖ := by
    intro w hw d hd h1 h2
    have := hl w d (by linarith) (fun k ↦ by
      by_cases hk : k = 0
      · subst hk; simpa [e0] using h2
      · exact h1.trans (claim w hw k hk))
    refine le_trans ?_ this
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  exact ⟨F, hF, hu, by simpa [e0] using h0 0, fun w hw h ↦ key w hw δ hδ.le le_rfl h,
    fun w hw h ↦ key w hw _ (norm_nonneg _) h.le le_rfl⟩

end BernsteinAlgebra
