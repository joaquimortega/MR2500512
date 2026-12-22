/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.TheoremA
public import BernsteinAlgebra.SineType

/-!
# Lemma 3 and Theorem 2: unions of interpolation sequences

Pages 6 and 7 of Massaneda and Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra*.

* `lemma3`: for `z₀ ∉ Λ` there is `f ∈ 𝓑` with `f(z₀) = 1` and `f = 0` on `Λ`, with a bound in
  terms of `z₀`. It is `1 - F(· - z₀) G`, where `F` is the perturbed sine of Lemma 4 and `G`
  interpolates `1 / F(· - z₀)` on `Λ` (stable interpolation).
* `lemma3_two_constants` changes the exponent in `Im z₀` by an exponential factor.
* `lemma3_printed_false`: the bound as printed in the paper is false.
* `theorem2`: a weakly separated union of two interpolation sequences is an interpolation
  sequence, because the products of the peak functions of one with the functions of Lemma 3 for the
  other are peak functions of the union.

See `blueprint/M05_Union.md`.
-/

open Metric Set Complex

@[expose] public noncomputable section

namespace BernsteinAlgebra

variable {Λ : Set ℂ}

/-- If `Λ` is weakly separated with constants `α, c₀`, then the points of `Λ` with
`|Im a| ≤ y + 1` are at distance at least `10 δ` from the other points of `Λ`, for
`δ ≤ (c₀ e^{-α} / 10) e^{-α y}`. -/
private lemma ten_mul_le_norm_sub {α c₀ δ y : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀)
    (hs : ∀ w ∈ Λ, ∀ w' ∈ Λ, w' ≠ w → c₀ * Real.exp (-α * |w.im|) ≤ ‖w - w'‖)
    (hδ : δ ≤ c₀ * Real.exp (-α) / 10 * Real.exp (-α * y)) {a b : ℂ} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hab : a ≠ b) (hay : |a.im| ≤ y + 1) : 10 * δ ≤ ‖a - b‖ := by
  refine le_trans ?_ (hs a ha b hb hab.symm)
  have h : Real.exp (-α) * Real.exp (-α * y) ≤ Real.exp (-α * |a.im|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h hc₀.le]

/-- The function of Lemma 4 for `Λ - z₀`, with the dependence of its bounds on `z₀`: if the points
of `Λ` are at distance at least `D` from `z₀`, then `|F(λ - z₀)| ≥ c e^{-α |Im z₀|} D` on `Λ`. -/
private lemma exists_sine_sub (h : IsWeaklySeparated Λ) :
    ∃ α c K : ℝ, 0 < α ∧ 0 < c ∧ 0 < K ∧ ∀ (z₀ : ℂ) (D : ℝ), 0 < D → D ≤ 1 →
      (∀ w ∈ Λ, D ≤ ‖w - z₀‖) → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧ F 0 = 0 ∧
        ∀ w ∈ Λ, c * Real.exp (-α * |z₀.im|) * D ≤ ‖F (w - z₀)‖ := by
  obtain ⟨α, c₀, hα, hc₀, hs⟩ := isWeaklySeparated_iff.1 h
  obtain ⟨c, K, hc, hK, H⟩ := lemma4
  set c₁ := min (1 / 20) (c₀ * Real.exp (-α) / 10)
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨α, c * c₁, K, hα, by positivity, hK, fun z₀ D hD hD1 hDΛ ↦ ?_⟩
  set y := |z₀.im| with hy
  set δ := c₁ * Real.exp (-α * y) with hδdef
  have hδ : 0 < δ := by positivity
  have hexp : Real.exp (-α * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg z₀.im])
  have hδ20 : δ ≤ 1 / 20 :=
    (mul_le_of_le_one_right hc₁0.le hexp).trans (min_le_left _ _)
  obtain ⟨F, hF, hu, h0, ha, hb⟩ := H ((fun w ↦ w - z₀) '' Λ) δ hδ hδ20 (by
    rintro _ ⟨a, haΛ, rfl⟩ _ ⟨b, hbΛ, rfl⟩ hai _ hab
    rw [sub_sub_sub_cancel_right]
    refine ten_mul_le_norm_sub (y := y) hα hc₀ hs ?_ haΛ hbΛ (fun e ↦ hab (by rw [e])) ?_
    · rw [hδdef]; gcongr; exact min_le_right _ _
    · have h1 : |a.im - z₀.im| < 1 := by simpa using hai
      rw [hy]
      linarith [abs_sub_abs_le_abs_sub a.im z₀.im])
  refine ⟨F, hF, hu, h0, fun w hw ↦ ?_⟩
  have hDw := hDΛ w hw
  have hmem : w - z₀ ∈ (fun w ↦ w - z₀) '' Λ := ⟨w, hw, rfl⟩
  rw [mul_assoc c, ← hδdef]
  rcases le_or_gt δ ‖w - z₀‖ with h | h
  · exact (mul_le_of_le_one_right (by positivity) hD1).trans (ha _ hmem h)
  · refine le_trans ?_ (hb _ hmem h)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hD.le (by linarith)).trans hDw) hc.le

/-- The final estimate of Lemma 3 for `f = 1 - u v`, where `x = |Im z|` and `y = |Im z₀|`. -/
private lemma norm_one_sub_mul_mul_exp_le {u v : ℂ} {K M c α σ x y d D : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hc : 0 < c) (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (hdD : d ≤ D) (hD1 : D ≤ 1)
    (hu : ‖u‖ ≤ K * (Real.exp (Real.pi * x) * Real.exp (Real.pi * y)))
    (hv : ‖v‖ ≤ M * (Real.exp (α * y) / (c * D)) * Real.exp (σ * x)) :
    ‖1 - u * v‖ * Real.exp (-(Real.pi + σ + α) * x) ≤
      (1 + K * M / c) * Real.exp ((Real.pi + σ + α) * y) / d := by
  have hD : 0 < D := hd.trans_le hdD
  set E := Real.exp ((Real.pi + σ) * x) with hE
  set E' := Real.exp ((Real.pi + α) * y) / D with hE'
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE'1 : 1 ≤ E' := by
    rw [hE', one_le_div hD]
    exact hD1.trans (Real.one_le_exp (by positivity))
  have hfz : ‖1 - u * v‖ ≤ (1 + K * M / c) * (E * E') := by
    have hprod : ‖u * v‖ ≤ K * M / c * (E * E') := by
      rw [norm_mul]
      refine (mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [hE, hE', add_mul, add_mul, Real.exp_add, Real.exp_add]
      ring
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, add_mul 1, one_mul]
    exact add_le_add (one_le_mul_of_one_le_of_one_le hE1 hE'1) hprod
  have hEx : E * Real.exp (-(Real.pi + σ + α) * x) ≤ 1 := by
    rw [hE, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have hE'd : E' ≤ Real.exp ((Real.pi + σ + α) * y) / d := by
    rw [hE']
    gcongr
    linarith
  calc ‖1 - u * v‖ * Real.exp (-(Real.pi + σ + α) * x)
      ≤ (1 + K * M / c) * (E * E') * Real.exp (-(Real.pi + σ + α) * x) := by gcongr
    _ = (1 + K * M / c) * E' * (E * Real.exp (-(Real.pi + σ + α) * x)) := by ring
    _ ≤ (1 + K * M / c) * E' := mul_le_of_le_one_right (by positivity) hEx
    _ ≤ (1 + K * M / c) * (Real.exp ((Real.pi + σ + α) * y) / d) := by gcongr
    _ = _ := by ring

/-- **Lemma 3** (p. 6), corrected.  Let `Λ ∈ Int 𝓑`.  There are `B, C > 0` such that for each
`z₀ ∉ Λ` some `f ∈ 𝓑` satisfies `f(z₀) = 1`, `f = 0` on `Λ` and
`sup_z |f(z)| e^{-C |Im z|} ≤ B e^{C |Im z₀|} / min(1, d(z₀, Λ))`.  The last bound is stated for all
lower bounds `d ≤ 1` of the distances, which includes the case `Λ = ∅`. -/
theorem lemma3 (h : IsInterpolation Λ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ → ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧
      (∀ w ∈ Λ, f w = 0) ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ w ∈ Λ, d ≤ ‖z₀ - w‖) →
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (C * |z₀.im|) / d := by
  have hcl : IsClosed Λ := h.isWeaklySeparated.isDiscreteSeq.isClosed
  obtain ⟨α, c, K, hα, hc, hK, H⟩ := exists_sine_sub h.isWeaklySeparated
  obtain ⟨M, σ, hM, hσ, hSI⟩ := stable_interpolation h (C := 1) one_pos
  have hπ := Real.pi_pos
  refine ⟨1 + K * M / c, Real.pi + σ + α, by positivity, by positivity, fun z₀ hz₀ ↦ ?_⟩
  have hB1 : 1 ≤ 1 + K * M / c := le_add_of_nonneg_right (by positivity)
  rcases Λ.eq_empty_or_nonempty with hΛ | hne
  · refine ⟨fun _ ↦ 1, memB_const 1, rfl, by simp [hΛ], fun d hd hd1 _ z ↦ ?_⟩
    rw [norm_one, one_mul, le_div_iff₀ hd]
    have h1 : Real.exp (-(Real.pi + σ + α) * |z.im|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg z.im])
    have h2 : 1 ≤ Real.exp ((Real.pi + σ + α) * |z₀.im|) := Real.one_le_exp (by positivity)
    exact ((mul_le_of_le_one_left hd.le h1).trans hd1).trans (one_le_mul_of_one_le_of_one_le hB1 h2)
  set D := min 1 (infDist z₀ Λ)
  have hD : 0 < D := lt_min one_pos ((hcl.notMem_iff_infDist_pos hne).1 hz₀)
  obtain ⟨F, hF, hu, h0, hFw⟩ := H z₀ D hD (min_le_left _ _) fun w hw ↦ by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (min_le_right _ _).trans (infDist_le_dist_of_mem hw)
  set Kv := Real.exp (α * |z₀.im|) / (c * D) with hKv
  have hKvinv : c * Real.exp (-α * |z₀.im|) * D = Kv⁻¹ := by
    rw [hKv, neg_mul, Real.exp_neg, inv_div]; ring
  obtain ⟨G, hG, hGv, hGb⟩ := hSI (fun w ↦ (F (w - z₀))⁻¹) Kv (by positivity) (fun w hw ↦ by
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (by simp))).trans ?_
    rw [norm_inv]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [← hKvinv]
    exact hFw w hw)
  refine ⟨fun z ↦ 1 - F (z - z₀) * G z,
    (memB_const 1).sub (((memB_of_norm_le hF hu).comp_sub z₀).mul hG), by simp [h0],
    fun w hw ↦ ?_, fun d hd hd1 hdw z ↦ ?_⟩
  · have hne0 : F (w - z₀) ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hFw w hw))
    simp only [hGv w hw, mul_inv_cancel₀ hne0, sub_self]
  have hdD : d ≤ D := le_min hd1 ((le_infDist hne).2 fun w hw ↦ by
    rw [dist_eq_norm]; exact hdw w hw)
  have hF' : ‖F (z - z₀)‖ ≤
      K * (Real.exp (Real.pi * |z.im|) * Real.exp (Real.pi * |z₀.im|)) := by
    refine (hu _).trans ?_
    rw [← Real.exp_add, ← mul_add]
    gcongr
    rw [sub_im]
    exact abs_sub _ _
  exact norm_one_sub_mul_mul_exp_le hK.le hM.le hc hα.le hσ.le (abs_nonneg _) (abs_nonneg _) hd
    hdD (min_le_left _ _) hF' (mul_exp_neg_mul_le_iff.1 (hGb z))

/-- Lemma 3 with decay in `Im z₀`: the exponent `-C₂ |Im z₀|` is possible for every `C₂`, but the
constant `C₁` of the bound in `z` is then greater than `C₂`. -/
theorem lemma3_two_constants (h : IsInterpolation Λ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ B C₁ : ℝ, 0 < B ∧ 0 < C₁ ∧ ∀ z₀ : ℂ, z₀ ∉ Λ → ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧
      (∀ w ∈ Λ, f w = 0) ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ w ∈ Λ, d ≤ ‖z₀ - w‖) →
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C₁ * |z.im|) ≤ B * Real.exp (-C₂ * |z₀.im|) / d := by
  obtain ⟨B, C, hB, hC, H⟩ := lemma3 h
  refine ⟨B, 2 * C + C₂, hB, by positivity, fun z₀ hz₀ ↦ ?_⟩
  obtain ⟨f, hf, h1, h0, hb⟩ := H z₀ hz₀
  set e : ℂ → ℂ := fun z ↦
    Complex.exp (I * (if z₀.im < 0 then 1 else -1) * (C + C₂ : ℝ) * (z - z₀)) with he
  have hen : ∀ z, ‖e z‖ ≤ Real.exp ((C + C₂) * |z.im|) * Real.exp (-(C + C₂) * |z₀.im|) := by
    intro z
    refine (norm_exp_signed_le (by positivity) z₀ z).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf
  have hed : Differentiable ℂ e := by fun_prop
  refine ⟨fun z ↦ f z * e z, hf.mul (memB_of_norm_le hed (K := Real.exp (-(C + C₂) * |z₀.im|))
    (c := C + C₂) fun z ↦ by rw [mul_comm]; exact hen z), by simp [h1, he],
    fun w hw ↦ by simp [h0 w hw], fun d hd hd1 hdw z ↦ ?_⟩
  have h2 := hb d hd hd1 hdw z
  calc ‖f z * e z‖ * Real.exp (-(2 * C + C₂) * |z.im|)
      ≤ ‖f z‖ * (Real.exp ((C + C₂) * |z.im|) * Real.exp (-(C + C₂) * |z₀.im|)) *
        Real.exp (-(2 * C + C₂) * |z.im|) := by rw [norm_mul]; gcongr; exact hen z
    _ = (‖f z‖ * Real.exp (-C * |z.im|)) * Real.exp (-(C + C₂) * |z₀.im|) := by
        rw [show -(2 * C + C₂) * |z.im| = -C * |z.im| + -((C + C₂) * |z.im|) by ring,
          Real.exp_add, Real.exp_neg ((C + C₂) * |z.im|)]
        field_simp
    _ ≤ (B * Real.exp (C * |z₀.im|) / d) * Real.exp (-(C + C₂) * |z₀.im|) := by gcongr
    _ = _ := by
        rw [show -(C + C₂) * |z₀.im| = -C₂ * |z₀.im| + -(C * |z₀.im|) by ring, Real.exp_add,
          Real.exp_neg (C * |z₀.im|)]
        field_simp

/-- Lemma 3 as printed, with the bound `B e^{-C |Im z₀|} / d(z₀, Λ)`, is false: take `Λ = {0}` and
`z₀ → ∞` on the real line.  This concerns the factor `d(z₀, Λ)`; for the exponent see
`lemma3_printed_sign_false`. -/
theorem lemma3_printed_false :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ¬ ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ →
      ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧ (∀ w ∈ Λ, f w = 0) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (-C * |z₀.im|) / infDist z₀ Λ := by
  refine ⟨{0}, fun v _ ↦ ⟨fun _ ↦ v 0, memB_const _, by simp⟩, ?_⟩
  rintro ⟨B, C, hB, _, H⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hn0 : (0 : ℝ) < n := hB.trans hn
  obtain ⟨f, _, h1, _, hb⟩ := H n (by
    rw [mem_singleton_iff, Nat.cast_eq_zero]
    exact_mod_cast hn0.ne')
  have := hb n
  rw [h1, infDist_singleton, dist_zero_right, Complex.norm_natCast] at this
  simp only [norm_one, natCast_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at this
  rw [le_div_iff₀ hn0] at this
  linarith

/-- **Lemma 4** (p. 6) as printed, for all small `δ`; here `ε` may depend on `Λ` and `δ`. -/
theorem IsInterpolation.exists_lemma4 (h : IsInterpolation Λ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ F : ℂ → ℂ, MemB F ∧ F 0 = 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → ε ≤ ‖F w‖) ∧
        ∀ w ∈ Λ, ‖w‖ < δ → ε * ‖w‖ ≤ ‖F w‖ := by
  obtain ⟨α, c₀, hα, hc₀, hs⟩ := isWeaklySeparated_iff.1 h.isWeaklySeparated
  obtain ⟨c, K, hc, _, H⟩ := lemma4
  refine ⟨min (1 / 20) (c₀ * Real.exp (-α) / 10), by positivity, fun δ hδ hδ₀ ↦ ?_⟩
  have h1 := hδ₀.trans (min_le_left _ _)
  obtain ⟨F, hF, hu, h0, ha, hb⟩ := H Λ δ hδ h1
    fun a ha b hb hai _ hab ↦ ten_mul_le_norm_sub (y := 0) hα hc₀ hs
      (by rw [mul_zero, Real.exp_zero, mul_one]; exact hδ₀.trans (min_le_right _ _)) ha hb hab
      (by rw [zero_add]; exact hai.le)
  exact ⟨F, memB_of_norm_le hF hu, h0, c * δ, by positivity, ha, fun w hw h ↦
    le_trans (by gcongr; nlinarith) (hb w hw h)⟩

/-- The peak functions of the union at the points of the first of two disjoint interpolation
sequences whose union is weakly separated. -/
private lemma exists_peak_of_union {Γ Δ : Set ℂ} (hΓ : IsInterpolation Γ)
    (hΔ : IsInterpolation Δ) (hd : Disjoint Γ Δ) (hs : IsWeaklySeparated (Γ ∪ Δ)) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ w ∈ Γ, ∃ f : ℂ → ℂ, MemB f ∧ f w = 1 ∧
      (∀ w' ∈ Γ ∪ Δ, w' ≠ w → f w' = 0) ∧
      ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ A * Real.exp (B * |w.im|) := by
  obtain ⟨α, c₀, hα, hc₀, hsep⟩ := isWeaklySeparated_iff.1 hs
  obtain ⟨A, B, C, hA, hB, hC, H⟩ := hΓ.isFreeInterpolation.hasPeakFunctions
  obtain ⟨B₁, C₁, hB₁, hC₁, H₁⟩ := lemma3 hΔ
  have : 0 < min 1 c₀ := lt_min one_pos hc₀
  refine ⟨A * B₁ / min 1 c₀, B + C₁ + α, C + C₁, by positivity, by positivity, by positivity,
    fun w hw ↦ ?_⟩
  obtain ⟨f, hf, hfw, hf0, hfb⟩ := H w hw
  obtain ⟨g, hg, hgw, hg0, hgb⟩ := H₁ w (disjoint_left.1 hd hw)
  set d := min 1 c₀ * Real.exp (-α * |w.im|) with hddef
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := (mul_le_of_le_one_right this.le
    (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg w.im]))).trans (min_le_left _ _)
  have hdw : ∀ w' ∈ Δ, d ≤ ‖w - w'‖ := fun w' hw' ↦ by
    refine le_trans ?_ (hsep w (Or.inl hw) w' (Or.inr hw') ?_)
    · rw [hddef]; gcongr; exact min_le_right _ _
    · rintro rfl
      exact disjoint_left.1 hd hw hw'
  refine ⟨fun z ↦ f z * g z, hf.mul hg, by simp [hfw, hgw], fun w' hw' hne ↦ ?_, fun z ↦ ?_⟩
  · rcases hw' with h | h
    · simp [hf0 w' h hne]
    · simp [hg0 w' h]
  have h1 := hfb z
  have h2 := hgb d hd0 hd1 hdw z
  calc ‖f z * g z‖ * Real.exp (-(C + C₁) * |z.im|)
      = (‖f z‖ * Real.exp (-C * |z.im|)) * (‖g z‖ * Real.exp (-C₁ * |z.im|)) := by
        rw [norm_mul, neg_add, add_mul, Real.exp_add]; ring
    _ ≤ (A * Real.exp (B * |w.im|)) * (B₁ * Real.exp (C₁ * |w.im|) / d) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by
        rw [hddef, add_mul, add_mul, Real.exp_add, Real.exp_add, neg_mul,
          Real.exp_neg (α * |w.im|)]
        field_simp

/-- The constants of a peak function can be increased. -/
private lemma exists_peak_mono {Γ : Set ℂ} {w : ℂ} {A B C A' B' C' : ℝ} (hA : A ≤ A')
    (hB : B ≤ B') (hC : C ≤ C') (hA0 : 0 ≤ A)
    (h : ∃ f : ℂ → ℂ, MemB f ∧ f w = 1 ∧ (∀ w' ∈ Γ, w' ≠ w → f w' = 0) ∧
      ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ A * Real.exp (B * |w.im|)) :
    ∃ f : ℂ → ℂ, MemB f ∧ f w = 1 ∧ (∀ w' ∈ Γ, w' ≠ w → f w' = 0) ∧
      ∀ z : ℂ, ‖f z‖ * Real.exp (-C' * |z.im|) ≤ A' * Real.exp (B' * |w.im|) := by
  obtain ⟨f, hf, h1, h0, hbd⟩ := h
  refine ⟨f, hf, h1, h0, fun z ↦ le_trans ?_ ((hbd z).trans ?_)⟩
  · gcongr
  · exact mul_le_mul hA (by gcongr) (Real.exp_pos _).le (hA0.trans hA)

/-- **Theorem 2** (p. 6): a weakly separated union of two interpolation sequences for `𝓑` is an
interpolation sequence for `𝓑`. -/
theorem theorem2 {Λ₁ Λ₂ : Set ℂ} (h₁ : IsInterpolation Λ₁) (h₂ : IsInterpolation Λ₂)
    (h : IsWeaklySeparated (Λ₁ ∪ Λ₂)) : IsInterpolation (Λ₁ ∪ Λ₂) := by
  have h₂' : IsInterpolation (Λ₂ \ Λ₁) := h₂.mono sdiff_subset
  rw [← union_sdiff_self] at h ⊢
  have hd : Disjoint Λ₁ (Λ₂ \ Λ₁) := disjoint_sdiff_self_right
  obtain ⟨A, B, C, hA, hB, hC, H⟩ := exists_peak_of_union h₁ h₂' hd h
  obtain ⟨A', B', C', hA', _, _, H'⟩ :=
    exists_peak_of_union h₂' h₁ hd.symm (by rwa [union_comm])
  have hpk : HasPeakFunctions (Λ₁ ∪ Λ₂ \ Λ₁) := by
    refine ⟨max A A', max B B', max C C', lt_max_of_lt_left hA,
      lt_max_of_lt_left hB, lt_max_of_lt_left hC, fun w hw ↦ ?_⟩
    rcases hw with hw | hw
    · exact exists_peak_mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hA.le (H w hw)
    · obtain ⟨f, hf, h1, h0, hbd⟩ := H' w hw
      exact exists_peak_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hA'.le
        ⟨f, hf, h1, fun w' hw' ↦ h0 w' (by rwa [union_comm]), hbd⟩
  exact ((theoremA (Λ₁ ∪ Λ₂ \ Λ₁)).out 3 1).1 hpk

end BernsteinAlgebra
