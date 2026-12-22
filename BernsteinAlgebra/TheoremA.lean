/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.WeakSeparation
public import OrtegaCerdaSeip.Bernstein.NormalFamily

/-!
# Theorem A

Theorem A (pp. 3, 5 and 6 of Massaneda and Ortega-Cerdà, *Interpolation sequences for the
Bernstein algebra*): interpolation, free interpolation, existence of peak functions and existence
of a generating function are equivalent (`theoremA`), and the interpolation is stable
(`stable_interpolation`, p. 2).

* (a) ⇒ (b) is `IsInterpolation.isFreeInterpolation`.
* (b) ⇒ (c): Baire's theorem in `ℓ^∞(Λ)`, applied to the traces of the entire functions with
  `|g(z)| ≤ n e^{n |Im z|}`; these sets are closed by Montel's theorem.
* (c) ⇒ (d): `F = ∑ w_λ f_λ² sin(· - λ)`, with the decay factors `w_λ` (`decayFactor`).
* (d) ⇒ (a): `f = ∑ v_λ w_λ F / (F'(λ) (· - λ))`. The constants are explicit, and this gives the
  stability without the open mapping theorem of the paper.

Both series converge by Lemma 1 (ii) with `β = 3` (`interpolation_series`).

See `blueprint/M03_TheoremA.md`.
-/

open Metric Set Complex Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- The factor `w_λ(z) = (sin(z - λ) / (z - λ))³ e^{i σ_λ M (z - λ)}`, with `σ_λ = 1` if
`Im λ < 0` and `σ_λ = -1` otherwise (p. 5). -/
def decayFactor (M : ℝ) (a z : ℂ) : ℂ :=
  csinc (z - a) ^ 3 * Complex.exp (I * (if a.im < 0 then 1 else -1) * M * (z - a))

/-- The decay factor `w_λ` is `1` at `λ`. -/
theorem decayFactor_self (M : ℝ) (a : ℂ) : decayFactor M a a = 1 := by
  simp [decayFactor, csinc_zero]

/-- The decay factor `w_λ` is entire. -/
theorem differentiable_decayFactor (M : ℝ) (a : ℂ) : Differentiable ℂ (decayFactor M a) :=
  ((differentiable_csinc.comp (differentiable_id.sub_const a)).pow 3).mul
    (((differentiable_id.sub_const a).const_mul _).cexp)

/-- `|e^{i σ M (z - a)}| ≤ e^{M |Im z| - M |Im a|}` for `M ≥ 0`, where `σ = 1` if `Im a < 0` and
`σ = -1` otherwise. -/
theorem norm_exp_signed_le {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) :
    ‖Complex.exp (I * (if a.im < 0 then 1 else -1) * M * (z - a))‖ ≤
      Real.exp (M * |z.im| - M * |a.im|) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  split_ifs with h
  · have hre : (I * 1 * (M : ℂ) * (z - a)).re = -(M * z.im) + M * a.im := by
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im]
      ring
    rw [hre, abs_of_neg h]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs z.im) hM]
  · have hre : (I * (-1) * (M : ℂ) * (z - a)).re = M * z.im - M * a.im := by
      simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im, one_re, one_im,
        neg_re, neg_im]
      ring
    rw [hre, abs_of_nonneg (not_lt.1 h)]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self z.im) hM]

/-- `|w_λ(z)| ≤ 2 e^{(M+3) |Im z|} e^{-(M-3) |Im λ|} / (1 + |z - λ|³)` (p. 5). -/
theorem norm_decayFactor_le {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) :
    ‖decayFactor M a z‖ ≤ 2 * Real.exp ((M + 3) * |z.im|) * Real.exp (-(M - 3) * |a.im|) /
      (1 + ‖z - a‖ ^ 3) := by
  have him : |(z - a).im| ≤ |z.im| + |a.im| := by rw [sub_im]; exact abs_sub _ _
  have hs : ‖csinc (z - a)‖ ^ 3 ≤
      2 * Real.exp (3 * (|z.im| + |a.im|)) / (1 + ‖z - a‖ ^ 3) := by
    refine (norm_csinc_pow_three_le _).trans ?_
    gcongr
  rw [decayFactor, norm_mul, norm_pow]
  refine (mul_le_mul hs (norm_exp_signed_le hM a z) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 3
  ring

/-- Convergence of the interpolation series: entire functions `t_λ` with
`|t_λ(z)| ≤ D e^{s |Im z|} e^{-C |Im λ|} / (1 + |z - λ|³)`, where the sums of Lemma 1 (ii) with
`β = 3` are bounded by `K`, have an entire sum, which is bounded by `D K e^{s |Im z|}` and can be
differentiated termwise. -/
private theorem interpolation_series {C D s : ℝ} {K : ℝ≥0}
    (hK : ∀ z : ℂ,
      ∑' w : Λ, ENNReal.ofReal (Real.exp (-C * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ (3 : ℝ))) ≤ K)
    (hD : 0 ≤ D) {t : Λ → ℂ → ℂ} (ht : ∀ w, Differentiable ℂ (t w))
    (hb : ∀ (w : Λ) (z : ℂ), ‖t w z‖ ≤
      D * Real.exp (s * |z.im|) * (Real.exp (-C * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ 3))) :
    Differentiable ℂ (fun z ↦ ∑' w, t w z) ∧
      (∀ z, ‖∑' w, t w z‖ ≤ D * K * Real.exp (s * |z.im|)) ∧
      ∀ z, HasSum (fun w ↦ deriv (t w) z) (deriv (fun z ↦ ∑' w, t w z) z) := by
  set e : Λ → ℝ := fun w ↦ Real.exp (-C * |(w : ℂ).im|) with he
  have hpow : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x ↦ Real.rpow_ofNat x 3
  simp only [hpow] at hK
  have hnn : ∀ (z : ℂ) (w : Λ), 0 ≤ e w / (1 + ‖z - w‖ ^ 3) := fun z w ↦ by
    simp only [he]; positivity
  have hsum : ∀ z : ℂ, Summable fun w : Λ ↦ e w / (1 + ‖z - w‖ ^ 3) := fun z ↦ by
    refine (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hK z))).congr
      fun w ↦ ?_
    exact ENNReal.toReal_ofReal (hnn z w)
  have hle : ∀ z : ℂ, ∑' w : Λ, e w / (1 + ‖z - w‖ ^ 3) ≤ (K : ℝ) := fun z ↦ by
    have h1 := hK z
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn z) (hsum z),
      ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h1
    simpa using h1
  -- the uniform bound on a disc
  have key : ∀ R : ℝ, 0 ≤ R → ∃ u : Λ → ℝ, Summable u ∧
      ∀ (w : Λ), ∀ y ∈ ball (0 : ℂ) R, ‖t w y‖ ≤ u w := by
    intro R hR
    refine ⟨fun w ↦ D * Real.exp (|s| * R) * (4 * (1 + R ^ 3)) *
      (e w / (1 + ‖0 - (w : ℂ)‖ ^ 3)), (hsum 0).mul_left _, fun w y hy ↦ ?_⟩
    rw [mem_ball_zero_iff] at hy
    have h1 : s * |y.im| ≤ |s| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self s) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((abs_im_le_norm y).trans hy.le) (abs_nonneg _))
    have h2 : ‖(w : ℂ)‖ ≤ ‖y - w‖ + R := by
      have := norm_le_norm_add_norm_sub y (w : ℂ)
      linarith
    have h3 : 1 + ‖(w : ℂ)‖ ^ 3 ≤ 4 * (1 + R ^ 3) * (1 + ‖y - w‖ ^ 3) := by
      have ha := norm_nonneg (y - (w : ℂ))
      have h4 := pow_le_pow_left₀ (norm_nonneg (w : ℂ)) h2 3
      have h5 : (‖y - w‖ + R) ^ 3 ≤ 4 * (‖y - w‖ ^ 3 + R ^ 3) :=
        (add_pow_le ha hR 3).trans_eq (by norm_num)
      nlinarith [pow_nonneg ha 3, pow_nonneg hR 3,
        mul_nonneg (pow_nonneg ha 3) (pow_nonneg hR 3)]
    have h6 : e w / (1 + ‖y - w‖ ^ 3) ≤
        4 * (1 + R ^ 3) * (e w / (1 + ‖0 - (w : ℂ)‖ ^ 3)) := by
      rw [zero_sub, norm_neg, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-C * |(w : ℂ).im|)).le
      simp only [he]
      linarith
    refine (hb w y).trans ?_
    beta_reduce
    rw [mul_assoc (D * _)]
    exact mul_le_mul (by gcongr) h6 (hnn y w) (by positivity)
  have hz : ∀ z : ℂ, z ∈ ball (0 : ℂ) (‖z‖ + 1) := fun z ↦ by simp
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨u, hu, hle'⟩ := key (‖z‖ + 1) (by positivity)
    exact (differentiableOn_tsum_of_summable_norm hu (fun w ↦ (ht w).differentiableOn)
      isOpen_ball hle').differentiableAt (isOpen_ball.mem_nhds (hz z))
  · have h1 := tsum_of_norm_bounded
      ((hsum z).mul_left (D * Real.exp (s * |z.im|))).hasSum (fun w ↦ hb w z)
    rw [tsum_mul_left] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hle z) (by positivity)).trans_eq ?_)
    ring
  · obtain ⟨u, hu, hle'⟩ := key (‖z‖ + 1) (by positivity)
    exact hasSum_deriv_of_summable_norm hu (fun w ↦ (ht w).differentiableOn) isOpen_ball hle'
      (hz z)

/-- The sets of Baire's argument: the `v ∈ ℓ^∞(Λ)` which are the trace of an entire function `g`
with `|g(z)| ≤ n e^{n |Im z|}`. -/
private def boundedTraces (Λ : Set ℂ) (n : ℕ) : Set (lp (fun _ : Λ ↦ ℂ) ∞) :=
  {v | ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w : Λ, g w = v w) ∧
    ∀ z : ℂ, ‖g z‖ ≤ n * Real.exp (n * |z.im|)}

/-- Under free interpolation the sets `boundedTraces Λ n` cover `ℓ^∞(Λ)`. -/
private lemma iUnion_boundedTraces (h : IsFreeInterpolation Λ) :
    ⋃ n, boundedTraces Λ n = univ := by
  refine eq_univ_of_forall fun v ↦ mem_iUnion.2 ?_
  have hext : ∀ w : Λ, Function.extend Subtype.val (fun w ↦ v w) 0 (w : ℂ) = v w := fun w ↦
    Subtype.val_injective.extend_apply _ _ w
  obtain ⟨g, hg, hgv⟩ := isFreeInterpolation_iff.1 h
    (Function.extend Subtype.val (fun w ↦ v w) 0)
    ⟨‖v‖, fun w hw ↦ by
      rw [hext ⟨w, hw⟩]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero v _⟩
  obtain ⟨K, c, -, -, hb⟩ := hg.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_ge (max K c)
  refine ⟨n, g, hg.1, fun w ↦ (hgv w w.property).trans (hext w), fun z ↦ (hb z).trans ?_⟩
  have h1 : K ≤ n := (le_max_left _ _).trans hn
  have h2 : c ≤ n := (le_max_right _ _).trans hn
  gcongr

/-- The sets `boundedTraces Λ n` are closed (Montel's theorem). -/
private lemma isClosed_boundedTraces (Λ : Set ℂ) (n : ℕ) : IsClosed (boundedTraces Λ n) := by
  refine IsSeqClosed.isClosed fun v v₀ hv hlim ↦ ?_
  choose g hgd hgv hgb using hv
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hcont : Continuous fun z : ℂ ↦ (n : ℝ) * Real.exp (n * |z.im|) := by fun_prop
  obtain ⟨H, hHd, hHb, hT⟩ := OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter 𝒰
    isOpen_univ (fun k ↦ (hgd k).differentiableOn) hcont.continuousOn (fun k z _ ↦ hgb k z)
  refine ⟨H, differentiableOn_univ.1 hHd, fun w ↦ ?_, fun z ↦ hHb z (mem_univ z)⟩
  have h1 : Tendsto (fun k ↦ v k w) (𝒰 : Filter ℕ) (𝓝 (v₀ w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).mono_left h𝒰))
    simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (v k - v₀) w
  have h2 : Tendsto (fun k ↦ v k w) (𝒰 : Filter ℕ) (𝓝 (H w)) :=
    (hT.tendsto_at (mem_univ (w : ℂ))).congr fun k ↦ hgv k w
  exact tendsto_nhds_unique h2 h1

/-- (b) implies (c) in Theorem A (Baire's theorem and normal families). -/
theorem IsFreeInterpolation.hasPeakFunctions (h : IsFreeInterpolation Λ) :
    HasPeakFunctions Λ := by
  obtain ⟨n, v₀, hv₀⟩ := nonempty_interior_of_iUnion_of_closed
    (isClosed_boundedTraces Λ) (iUnion_boundedTraces h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior v₀ hv₀
  replace hball : ball v₀ r ⊆ boundedTraces Λ n := hball.trans interior_subset
  refine ⟨4 * n / r + 1, 1, n + 1, by positivity, one_pos, by positivity, fun w hw ↦ ?_⟩
  set δ : lp (fun _ : Λ ↦ ℂ) ∞ := lp.single ∞ (⟨w, hw⟩ : Λ) ((r / 2 : ℝ) : ℂ) with hδ
  have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have hδn : ‖δ‖ = r / 2 := by
    rw [hδ, lp.norm_single (by simp), hr2]
  obtain ⟨g₁, hd₁, hv₁, hb₁⟩ : v₀ + δ ∈ boundedTraces Λ n := hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hδn]; linarith)
  obtain ⟨g₂, hd₂, hv₂, hb₂⟩ : v₀ ∈ boundedTraces Λ n := hball (mem_ball_self hr)
  set f : ℂ → ℂ := fun z ↦ (((r / 2 : ℝ) : ℂ))⁻¹ * (g₁ z - g₂ z) with hf
  have hfb : ∀ z : ℂ, ‖f z‖ ≤ 4 * n / r * Real.exp (n * |z.im|) := fun z ↦ by
    rw [hf, norm_mul, norm_inv, hr2]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb₁ z) (hb₂ z)))
      (by positivity)).trans_eq ?_
    field_simp
    ring
  have hfv : ∀ w' : Λ, f w' = (((r / 2 : ℝ) : ℂ))⁻¹ * δ w' := fun w' ↦ by
    have hadd : (v₀ + δ) w' = v₀ w' + δ w' := rfl
    simp only [hf, hv₁, hv₂, hadd, add_sub_cancel_left]
  have hne : (((r / 2 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  refine ⟨f, memB_of_norm_le ((hd₁.sub hd₂).const_mul _) hfb, ?_, fun w' hw' hne' ↦ ?_,
    fun z ↦ ?_⟩
  · rw [hfv ⟨w, hw⟩, hδ, lp.single_apply_self, inv_mul_cancel₀ hne]
  · rw [hfv ⟨w', hw'⟩, hδ, lp.single_apply_ne _ _ _ (by simpa using hne'), mul_zero]
  · calc ‖f z‖ * Real.exp (-(n + 1) * |z.im|)
        ≤ 4 * n / r * Real.exp (n * |z.im|) * Real.exp (-(n + 1) * |z.im|) := by
          gcongr; exact hfb z
      _ = 4 * n / r * Real.exp (-|z.im|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (4 * n / r + 1) * Real.exp (1 * |w.im|) := by
          gcongr
          · linarith
          · linarith [abs_nonneg z.im, abs_nonneg w.im]

/-- Bound for the terms `w_λ f_λ² sin(· - λ)` of the generating function, where `f_λ` is a peak
function and `M = 2 B + 4 + C₁`. -/
private lemma norm_peakTerm_le {A B C C₁ M : ℝ} (hM : M = 2 * B + 4 + C₁) (hM0 : 0 ≤ M)
    {a : ℂ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ A * Real.exp (B * |a.im|)) (z : ℂ) :
    ‖decayFactor M a z * f z ^ 2 * Complex.sin (z - a)‖ ≤
      2 * A ^ 2 * Real.exp ((M + 2 * C + 4) * |z.im|) *
        (Real.exp (-C₁ * |a.im|) / (1 + ‖z - a‖ ^ 3)) := by
  have h1 : ‖f z‖ ≤ A * Real.exp (B * |a.im|) * Real.exp (C * |z.im|) :=
    mul_exp_neg_mul_le_iff.1 (hf z)
  have h2 : ‖Complex.sin (z - a)‖ ≤ Real.exp (|z.im| + |a.im|) := by
    refine (Complex.norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
    rw [sub_im]; exact abs_sub _ _
  have h3 : Real.exp ((M + 3) * |z.im|) * Real.exp (-(M - 3) * |a.im|) *
      (Real.exp (B * |a.im|) * Real.exp (C * |z.im|)) ^ 2 * Real.exp (|z.im| + |a.im|) =
      Real.exp ((M + 2 * C + 4) * |z.im|) * Real.exp (-C₁ * |a.im|) := by
    simp only [pow_two, ← Real.exp_add]
    congr 1
    rw [hM]; ring
  rw [norm_mul, norm_mul, norm_pow]
  refine (mul_le_mul (mul_le_mul (norm_decayFactor_le hM0 a z) (pow_le_pow_left₀
    (norm_nonneg _) h1 2) (by positivity) (by positivity)) h2 (norm_nonneg _)
    (by positivity)).trans_eq ?_
  linear_combination (2 * A ^ 2 / (1 + ‖z - a‖ ^ 3)) * h3

/-- The term `w_λ f² sin(· - λ)` has derivative `0` at the zeros of `f`. -/
private lemma deriv_peakTerm_of_eq_zero (M : ℝ) (a : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {μ : ℂ} (hμ : f μ = 0) :
    deriv (fun z ↦ decayFactor M a z * f z ^ 2 * Complex.sin (z - a)) μ = 0 := by
  have hu : Differentiable ℂ fun z ↦ decayFactor M a z * Complex.sin (z - a) :=
    (differentiable_decayFactor M a).mul (differentiable_id.sub_const a).csin
  have hd := (hu μ).hasDerivAt.mul ((hf μ).hasDerivAt.mul (hf μ).hasDerivAt)
  have h : (fun z ↦ decayFactor M a z * f z ^ 2 * Complex.sin (z - a)) =
      fun z ↦ decayFactor M a z * Complex.sin (z - a) * (f z * f z) := by
    funext z; ring
  rw [h]
  refine hd.deriv.trans ?_
  simp [hμ]

/-- The term `w_λ f² sin(· - λ)` has derivative `1` at `λ` if `f λ = 1`. -/
private lemma deriv_peakTerm_self (M : ℝ) {a : ℂ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ha : f a = 1) :
    deriv (fun z ↦ decayFactor M a z * f z ^ 2 * Complex.sin (z - a)) a = 1 := by
  have hq : Differentiable ℂ fun z ↦ decayFactor M a z * f z ^ 2 :=
    (differentiable_decayFactor M a).mul (hf.pow 2)
  have hd := (hq a).hasDerivAt.mul ((hasDerivAt_id a).sub_const a).csin
  refine hd.deriv.trans ?_
  simp [decayFactor_self, ha]

/-- (c) implies (d) in Theorem A, with `F = ∑ w_λ g_λ`, `g_λ(z) = f_λ(z)² sin(z - λ)`; moreover
`F'(λ) = 1` on `Λ`. -/
theorem HasPeakFunctions.exists_generatingFunction (h : HasPeakFunctions Λ) :
    ∃ F : ℂ → ℂ, MemB F ∧ (∀ w ∈ Λ, F w = 0) ∧ ∀ w ∈ Λ, deriv F w = 1 := by
  obtain ⟨C₁, hC₁, hsum⟩ := lemma1_ii (lemma1_i h)
  obtain ⟨K, hK⟩ := hsum 3 (by norm_num)
  obtain ⟨A, B, C, hA, hB, -, hpk⟩ := h
  choose f hfB hf1 hf0 hfb using fun w : Λ ↦ hpk w w.property
  set M : ℝ := 2 * B + 4 + C₁ with hM
  have hM0 : 0 ≤ M := by positivity
  set t : Λ → ℂ → ℂ := fun w z ↦ decayFactor M w z * f w z ^ 2 * Complex.sin (z - w) with ht
  have htd : ∀ w, Differentiable ℂ (t w) := fun w ↦
    ((differentiable_decayFactor M w).mul ((hfB w).1.pow 2)).mul
      (differentiable_id.sub_const (w : ℂ)).csin
  have htb : ∀ (w : Λ) (z : ℂ), ‖t w z‖ ≤ 2 * A ^ 2 * Real.exp ((M + 2 * C + 4) * |z.im|) *
      (Real.exp (-C₁ * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ 3)) := fun w z ↦
    norm_peakTerm_le hM hM0 (hfb w) z
  obtain ⟨hFd, hFb, hFder⟩ := interpolation_series hK (by positivity) htd htb
  refine ⟨_, memB_of_norm_le hFd hFb, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · have h0 : ∀ w : Λ, t w μ = 0 := fun w ↦ by
      by_cases hw : μ = w
      · simp [ht, hw]
      · simp [ht, hf0 w μ hμ hw]
    simp [h0]
  · have h0 : ∀ w : Λ, w ≠ ⟨μ, hμ⟩ → deriv (t w) μ = 0 := fun w hw ↦
      deriv_peakTerm_of_eq_zero M w (hfB w).1 (hf0 w μ hμ fun h ↦ hw (Subtype.ext h.symm))
    have h1 : deriv (t ⟨μ, hμ⟩) μ = 1 := deriv_peakTerm_self M (hfB _).1 (hf1 ⟨μ, hμ⟩)
    have h2 := hasSum_single (⟨μ, hμ⟩ : Λ) h0
    rw [h1] at h2
    exact (hFder μ).unique h2

/-- (d) implies (a) in Theorem A, with bounds: `f = ∑ v_λ w_λ F / (F'(λ) (· - λ))`. -/
theorem HasGeneratingFunction.exists_interpolation (h : HasGeneratingFunction Λ) {C : ℝ}
    (hC : 0 < C) :
    ∃ M σ : ℝ, 0 < M ∧ 0 < σ ∧ ∀ (v : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ K) →
      ∃ f : ℂ → ℂ, MemB f ∧ (∀ w ∈ Λ, f w = v w) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M * K := by
  obtain ⟨C₁, hC₁, hsum⟩ := lemma1_ii (lemma1_i h.hasPeakFunctions)
  obtain ⟨K₃, hK₃⟩ := hsum 3 (by norm_num)
  obtain ⟨F, hF, ε, C', hε, hC', hF0, hF'⟩ := h
  obtain ⟨KF, c, hKF, hc, hFb⟩ := hF.exists_norm_le
  set M₀ : ℝ := 3 + C + C' + C₁ with hM₀
  have hM0 : 0 ≤ M₀ := by positivity
  set N : ℝ := 2 * KF * Real.exp (2 * c) / ε with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨N * K₃ + 1, M₀ + 3 + c, by positivity, by positivity, fun v K hK hv ↦ ?_⟩
  set t : Λ → ℂ → ℂ := fun w z ↦
    v w * decayFactor M₀ w z * dslope F w z / deriv F w with ht
  have htd : ∀ w, Differentiable ℂ (t w) := fun w ↦
    (((differentiable_decayFactor M₀ w).const_mul (v w)).mul
      (differentiable_dslope hF.1 w)).div_const _
  have htb : ∀ (w : Λ) (z : ℂ), ‖t w z‖ ≤ N * K * Real.exp ((M₀ + 3 + c) * |z.im|) *
      (Real.exp (-C₁ * |(w : ℂ).im|) / (1 + ‖z - w‖ ^ 3)) := by
    intro w z
    have h1 : ‖v w‖ ≤ K * Real.exp (C * |(w : ℂ).im|) :=
      mul_exp_neg_mul_le_iff.1 (hv w w.property)
    have h2 := norm_dslope_le hF.1 hc.le hFb (hF0 w w.property) z
    have h3 : ‖deriv F w‖⁻¹ ≤ ε⁻¹ * Real.exp (C' * |(w : ℂ).im|) :=
      inv_le_inv_mul_exp hε (hF' w w.property)
    have h4 : Real.exp (C * |(w : ℂ).im|) * (Real.exp ((M₀ + 3) * |z.im|) *
        Real.exp (-(M₀ - 3) * |(w : ℂ).im|)) * Real.exp (c * |z.im|) *
          Real.exp (C' * |(w : ℂ).im|) =
        Real.exp ((M₀ + 3 + c) * |z.im|) * Real.exp (-C₁ * |(w : ℂ).im|) := by
      simp only [← Real.exp_add]
      congr 1
      rw [hM₀]; ring
    simp only [ht, norm_div, norm_mul, div_eq_mul_inv ((‖v w‖ * _) * _)]
    refine (mul_le_mul (mul_le_mul (mul_le_mul h1 (norm_decayFactor_le hM0 w z) (norm_nonneg _)
      (by positivity)) h2 (norm_nonneg _) (by positivity)) h3 (by positivity)
      (by positivity)).trans_eq ?_
    rw [hN]
    linear_combination (2 * K * KF * Real.exp (2 * c) * ε⁻¹ / (1 + ‖z - w‖ ^ 3)) * h4
  obtain ⟨hfd, hfb, -⟩ := interpolation_series hK₃ (mul_nonneg hN0 hK) htd htb
  refine ⟨_, memB_of_norm_le hfd hfb, fun μ hμ ↦ ?_, fun z ↦ ?_⟩
  · have h0 : ∀ w : Λ, w ≠ ⟨μ, hμ⟩ → t w μ = 0 := fun w hw ↦ by
      have hne : μ ≠ w := fun h ↦ hw (Subtype.ext h.symm)
      simp [ht, dslope_of_ne F hne, slope_def_field, hF0 μ hμ, hF0 w w.property]
    have hd : deriv F μ ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hF' μ hμ))
    refine (tsum_eq_single _ h0).trans ?_
    simp [ht, decayFactor_self, hd]
  · calc ‖∑' w, t w z‖ * Real.exp (-(M₀ + 3 + c) * |z.im|)
        ≤ N * K * K₃ * Real.exp ((M₀ + 3 + c) * |z.im|) *
            Real.exp (-(M₀ + 3 + c) * |z.im|) := by gcongr; exact hfb z
      _ = N * K₃ * K := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]; ring
      _ ≤ (N * K₃ + 1) * K := by gcongr; linarith

/-- **Theorem A** (p. 3). -/
theorem theoremA (Λ : Set ℂ) :
    List.TFAE [IsInterpolation Λ, IsFreeInterpolation Λ, HasPeakFunctions Λ,
      HasGeneratingFunction Λ] := by
  tfae_have 1 → 2 := IsInterpolation.isFreeInterpolation
  tfae_have 2 → 3 := IsFreeInterpolation.hasPeakFunctions
  tfae_have 3 → 4 := fun h ↦ by
    obtain ⟨F, hF, h0, h1⟩ := h.exists_generatingFunction
    refine ⟨F, hF, 1, 1, one_pos, one_pos, h0, fun w hw ↦ ?_⟩
    rw [h1 w hw, norm_one, one_mul, Real.exp_le_one_iff]
    linarith [abs_nonneg w.im]
  tfae_have 4 → 1 := fun h v ⟨C, hC, K, hK⟩ ↦ by
    obtain ⟨M, σ, -, -, hI⟩ := h.exists_interpolation hC
    obtain ⟨f, hf, hfv, -⟩ := hI v (max K 0) (le_max_right _ _)
      fun w hw ↦ (hK w hw).trans (le_max_left _ _)
    exact ⟨f, hf, hfv⟩
  tfae_finish

/-- **Stability of the interpolation** (p. 2): for each `C > 0` there are `M, σ > 0` such that data
with `|v_λ| e^{-C |Im λ|} ≤ K` are interpolated by some `f ∈ 𝓑` with
`|f(z)| e^{-σ |Im z|} ≤ M K`. -/
theorem stable_interpolation (h : IsInterpolation Λ) {C : ℝ} (hC : 0 < C) :
    ∃ M σ : ℝ, 0 < M ∧ 0 < σ ∧ ∀ (v : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ K) →
      ∃ f : ℂ → ℂ, MemB f ∧ (∀ w ∈ Λ, f w = v w) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M * K := by
  have hd : HasGeneratingFunction Λ := ((theoremA Λ).out 1 4).1 h
  exact hd.exists_interpolation hC

/-- An interpolation sequence is weakly separated. -/
theorem IsInterpolation.isWeaklySeparated (h : IsInterpolation Λ) : IsWeaklySeparated Λ :=
  lemma1_i h.isFreeInterpolation.hasPeakFunctions

end BernsteinAlgebra
