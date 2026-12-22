/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BernsteinAlgebra.Sufficiency

/-!
# The example `{2^k (n + i)}`

Page 4 of Massaneda and Ortega-Cerdà: the sequence `Λ = {2^k (n + i) : k ∈ ℕ, n ∈ ℤ}` is
interpolating for `𝓑` and it is not interpolating for any Bernstein space `B_σ`.

It satisfies condition (i): the points of `Λ` at distance at most `r = 2^k + 1` from a point of
height `2^k` are at most `10 · 2^k`, each at distance at least `2^{k-1}` from it.  It satisfies
condition (ii): the sum over the row of height `2^k` is bounded by a constant times `2^{-k}`.  So
Theorem B applies.  On the other hand `∑ |Im λ|` over `Λ ∩ D(x, r)` is comparable to `r log r`, so
the two-sided Carleson condition, necessary for interpolation in `B_σ`, fails.
See `blueprint/M12_Example.md`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace BernsteinAlgebra

/-! ### Coordinates and counting -/

/-- The point `2^k (n + i)`. -/
private def dpt (k : ℕ) (n : ℤ) : ℂ := 2 ^ k * ((n : ℂ) + I)

private lemma dpt_re (k : ℕ) (n : ℤ) : (dpt k n).re = 2 ^ k * n := by
  rw [dpt, show (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  simp

private lemma dpt_im (k : ℕ) (n : ℤ) : (dpt k n).im = 2 ^ k := by
  rw [dpt, show (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul]
  simp

private lemma mem_dyadicExample {w : ℂ} : w ∈ dyadicExample ↔ ∃ k n, w = dpt k n := Iff.rfl

private lemma dpt_injective : Function.Injective fun p : ℕ × ℤ ↦ dpt p.1 p.2 := by
  rintro ⟨k, n⟩ ⟨j, m⟩ h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [dpt_im] at h1
  obtain rfl : k = j := pow_right_injective₀ two_pos (by norm_num) h1
  simp only [dpt_re] at h2
  have h3 := mul_left_cancel₀ (by positivity) h2
  rw [Int.cast_inj.1 h3]

private lemma tsum_dyadicExample_inter (S : Set ℂ) (g : ℂ → ℝ≥0∞) :
    ∑' w : ↥(dyadicExample ∩ S), g w = ∑' k, ∑' n, S.indicator g (dpt k n) := by
  have hr : dyadicExample = range fun p : ℕ × ℤ ↦ dpt p.1 p.2 := by
    ext w
    simp [mem_dyadicExample, eq_comm]
  rw [tsum_subtype (dyadicExample ∩ S) g, ← indicator_indicator,
    ← tsum_subtype dyadicExample (S.indicator g), hr, tsum_range (S.indicator g) dpt_injective,
    tsum_prod']

private lemma mem_Ioo_floor_ceil {y ρ : ℝ} {n : ℤ} :
    n ∈ Finset.Ioo ⌊y - ρ⌋ ⌈y + ρ⌉ ↔ |(n : ℝ) - y| < ρ := by
  rw [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma card_Ioo_floor_ceil {y ρ : ℝ} (hρ : 0 < ρ) :
    2 * ρ - 1 ≤ ((Finset.Ioo ⌊y - ρ⌋ ⌈y + ρ⌉).card : ℝ) ∧
      ((Finset.Ioo ⌊y - ρ⌋ ⌈y + ρ⌉).card : ℝ) ≤ 2 * ρ + 1 := by
  have h1 : ⌊y - ρ⌋ < ⌈y + ρ⌉ := by
    rw [Int.floor_lt]
    exact lt_of_lt_of_le (by linarith) (Int.le_ceil _)
  have h2 : ((Finset.Ioo ⌊y - ρ⌋ ⌈y + ρ⌉).card : ℤ) = ⌈y + ρ⌉ - ⌊y - ρ⌋ - 1 := by
    rw [Int.card_Ioo, Int.toNat_of_nonneg (by omega)]
  have h3 : ((Finset.Ioo ⌊y - ρ⌋ ⌈y + ρ⌉).card : ℝ) = ⌈y + ρ⌉ - ⌊y - ρ⌋ - 1 := by
    exact_mod_cast h2
  have := Int.le_ceil (y + ρ)
  have := Int.ceil_lt_add_one (y + ρ)
  have := Int.floor_le (y - ρ)
  have := Int.sub_one_lt_floor (y - ρ)
  rw [h3]
  constructor <;> linarith

private lemma card_Icc_ceil_floor_le {y ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.Icc ⌈y - ρ⌉ ⌊y + ρ⌋).card : ℝ) ≤ 2 * ρ + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 (⌊y + ρ⌋ + 1 - ⌈y - ρ⌉) with h | h
  · have h2 : (((⌊y + ρ⌋ + 1 - ⌈y - ρ⌉).toNat : ℕ) : ℝ) = ⌊y + ρ⌋ + 1 - ⌈y - ρ⌉ := by
      exact_mod_cast Int.toNat_of_nonneg h
    have := Int.floor_le (y + ρ)
    have := Int.le_ceil (y - ρ)
    rw [h2]
    linarith
  · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero]
    linarith

private lemma half_le_norm_dpt_sub {k j : ℕ} {n m : ℤ} (h : dpt k n ≠ dpt j m) :
    (2 : ℝ) ^ k / 2 ≤ ‖dpt k n - dpt j m‖ := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  rcases lt_trichotomy j k with hj | rfl | hj
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [sub_im, dpt_im, dpt_im]
    refine le_trans ?_ (le_abs_self _)
    have h1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hj
    rw [pow_succ] at h1
    linarith
  · have hnm : n - m ≠ 0 := fun hc ↦ h (by rw [sub_eq_zero.1 hc])
    have h1 : (1 : ℝ) ≤ |(n : ℝ) - m| := by exact_mod_cast Int.one_le_abs hnm
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [sub_re, dpt_re, dpt_re, ← mul_sub, abs_mul, abs_of_pos h0]
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [sub_im, dpt_im, dpt_im, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have h1 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
    rw [pow_succ] at h1
    linarith

/-- The sequence `{2^k (n + i)}` is discrete. -/
theorem isDiscreteSeq_dyadicExample : IsDiscreteSeq dyadicExample := by
  intro r
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine (((Finset.range N ×ˢ Finset.Icc (-N : ℤ) N).finite_toSet).image
    fun p ↦ dpt p.1 p.2).subset ?_
  rintro w ⟨⟨k, n, rfl⟩, hw⟩
  change dpt k n ∈ _ at hw
  rw [mem_closedBall_zero_iff] at hw
  have h1 : (2 : ℝ) ^ k ≤ N := by
    have := (Complex.abs_im_le_norm (dpt k n)).trans hw
    rw [dpt_im, abs_of_pos (by positivity)] at this
    exact this.trans hN
  have h2 : |(n : ℝ)| ≤ N := by
    have := (Complex.abs_re_le_norm (dpt k n)).trans hw
    rw [dpt_re, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at this
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two)).trans (this.trans hN)
  have h3 : k < N := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (by exact_mod_cast h1)
  have h4 : |n| ≤ (N : ℤ) := by exact_mod_cast h2
  exact ⟨(k, n), by simpa [h3] using abs_le.1 h4, rfl⟩

/-- At most `10 · 2^k` points of the example are at distance `≤ 2^k + 1` from `2^k (n + i)`. -/
private lemma card_le_of_norm_sub_le (k : ℕ) (n : ℤ) {s : Finset ℂ}
    (hs : ∀ w ∈ s, w ∈ dyadicExample ∧ ‖w - dpt k n‖ ≤ 2 ^ k + 1) :
    (s.card : ℝ) ≤ 10 * 2 ^ k := by
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 ^ k + 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at hs
  let row : ℕ → Finset ℤ := fun j ↦
    Finset.Icc ⌈(dpt k n).re / 2 ^ j - r / 2 ^ j⌉ ⌊(dpt k n).re / 2 ^ j + r / 2 ^ j⌋
  have hsub : s ⊆ (Finset.range (k + 2)).biUnion fun j ↦ (row j).image (dpt j) := by
    intro w hw
    obtain ⟨⟨j, m, rfl⟩, hball⟩ := hs w hw
    change ‖dpt j m - dpt k n‖ ≤ r at hball
    change dpt j m ∈ _
    have hj : j < k + 2 := by
      have h1 := (Complex.abs_im_le_norm (dpt j m - dpt k n)).trans hball
      rw [sub_im, dpt_im, dpt_im] at h1
      have h2 : (2 : ℝ) ^ j < 2 ^ (k + 2) := by
        have := (le_abs_self _).trans h1
        rw [pow_add]
        linarith
      exact (pow_lt_pow_iff_right₀ one_lt_two).1 h2
    have hm : m ∈ row j := by
      have h1 := (Complex.abs_re_le_norm (dpt j m - dpt k n)).trans hball
      rw [sub_re, dpt_re j] at h1
      have h0 : (0 : ℝ) < 2 ^ j := by positivity
      have h2 : |(m : ℝ) - (dpt k n).re / 2 ^ j| ≤ r / 2 ^ j := by
        have e : (m : ℝ) - (dpt k n).re / 2 ^ j = (2 ^ j * m - (dpt k n).re) / 2 ^ j := by
          field_simp
        rw [e, abs_div, abs_of_pos h0]
        gcongr
      rw [abs_le] at h2
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith [h2.1, h2.2]
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_image_of_mem _ hm⟩
  have h1 : s.card ≤ ∑ j ∈ Finset.range (k + 2), (row j).card :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
  have h2 : ∀ j, ((row j).card : ℝ) ≤ 4 * 2 ^ k * (1 / 2) ^ j + 1 := by
    intro j
    refine (card_Icc_ceil_floor_le (by positivity)).trans ?_
    have : 2 * (r / 2 ^ j) ≤ 4 * 2 ^ k * (1 / 2) ^ j := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h3 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  calc (s.card : ℝ) ≤ ∑ j ∈ Finset.range (k + 2), ((row j).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ j ∈ Finset.range (k + 2), (4 * 2 ^ k * (1 / 2) ^ j + 1) :=
        Finset.sum_le_sum fun j _ ↦ h2 j
    _ = 4 * 2 ^ k * ∑ j ∈ Finset.range (k + 2), (1 / 2 : ℝ) ^ j + (k + 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ 4 * 2 ^ k * 2 + (k + 2) := by
        gcongr
        exact sum_geometric_two_le _
    _ ≤ 10 * 2 ^ k := by linarith

/-- The sequence `{2^k (n + i)}` satisfies condition (i) of Theorem B. -/
theorem conditionI_dyadicExample : ConditionI dyadicExample := by
  have hlog : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨10 * Real.log 4 + 1, by positivity, ?_⟩
  rintro a ha
  obtain ⟨k, n, rfl⟩ := ha
  have ha : dpt k n ∈ dyadicExample := ⟨k, n, rfl⟩
  change integratedCountingFun dyadicExample (dpt k n) (|(dpt k n).im| + 1) ≤
    (10 * Real.log 4 + 1) * (|(dpt k n).im| + 1)
  rw [dpt_im, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
  set r : ℝ := 2 ^ k + 1 with hr
  have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hr0 : 0 < r := by positivity
  rw [integratedCountingFun_eq_sum isDiscreteSeq_dyadicExample ha hr0]
  set s := (isDiscreteSeq_dyadicExample.finite_inter_closedBall (dpt k n) r).toFinset.erase
    (dpt k n) with hs
  have hterm : ∀ w ∈ s, Real.log (r / ‖dpt k n - w‖) ≤ Real.log 4 := by
    intro w hw
    rw [hs, Finset.mem_erase, Set.Finite.mem_toFinset] at hw
    obtain ⟨hne, ⟨j, m, rfl⟩, -⟩ := hw
    change dpt j m ≠ _ at hne
    change Real.log (r / ‖dpt k n - dpt j m‖) ≤ _
    have h1 := half_le_norm_dpt_sub hne.symm
    have h2 : 0 < ‖dpt k n - dpt j m‖ := lt_of_lt_of_le (by positivity) h1
    refine Real.log_le_log (div_pos hr0 h2) ?_
    rw [div_le_iff₀ h2]
    linarith [hr]
  have hcard : (s.card : ℝ) ≤ 10 * 2 ^ k := card_le_of_norm_sub_le k n fun w hw ↦ by
    rw [hs, Finset.mem_erase, Set.Finite.mem_toFinset] at hw
    exact ⟨hw.2.1, by rw [← dist_eq_norm]; exact hw.2.2⟩
  have hsum : ∑ w ∈ s, Real.log (r / ‖dpt k n - w‖) ≤ 10 * 2 ^ k * Real.log 4 := by
    refine (Finset.sum_le_card_nsmul s _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hlog
  have hlr : Real.log r ≤ r := Real.log_le_self hr0.le
  have h4 : 10 * 2 ^ k * Real.log 4 ≤ 10 * r * Real.log 4 := by
    gcongr
    linarith
  linarith [h4]

/-- The sequence `{2^k (n + i)}` satisfies condition (ii) of Theorem B. -/
theorem conditionII_dyadicExample : ConditionII dyadicExample := by
  set S : ℝ≥0∞ := ∑' n : ℤ, ENNReal.ofReal (1 / ((n : ℝ) ^ 2 + 1))
  have hStop : S ≠ ⊤ := by
    have hsum : Summable fun n : ℤ ↦ 1 / ((n : ℝ) ^ 2 + 1) := by
      refine Summable.of_norm_bounded_eventually
        (Real.summable_one_div_int_pow.2 one_lt_two) ?_
      filter_upwards [(finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by simpa using hn
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hsum.tsum_ofReal_ne_top
  have hrow : ∀ (k : ℕ) (x : ℝ),
      ∑' n : ℤ, ENNReal.ofReal (|(dpt k n).im| / ‖(x : ℂ) - dpt k n‖ ^ 2) ≤
        3 * S * (1 / 2) ^ k := by
    intro k x
    set y : ℝ := x / 2 ^ k with hy
    have h0 : (0 : ℝ) < 2 ^ k := by positivity
    have hterm : ∀ n : ℤ, ENNReal.ofReal (|(dpt k n).im| / ‖(x : ℂ) - dpt k n‖ ^ 2) ≤
        ENNReal.ofReal (3 * (1 / 2) ^ k) *
          ENNReal.ofReal (1 / (((n - ⌊y⌋ : ℤ) : ℝ) ^ 2 + 1)) := by
      intro n
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm : ‖(x : ℂ) - dpt k n‖ ^ 2 = (2 ^ k) ^ 2 * (((n : ℝ) - y) ^ 2 + 1) := by
        rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, dpt_re, dpt_im, ofReal_re,
          ofReal_im, hy]
        field_simp
        ring
      have hfl : ((n - ⌊y⌋ : ℤ) : ℝ) ^ 2 + 1 ≤ 3 * (((n : ℝ) - y) ^ 2 + 1) := by
        have h1 := Int.floor_le y
        have h2 := Int.lt_floor_add_one y
        push_cast
        nlinarith [sq_nonneg ((n : ℝ) - y - (y - ⌊y⌋))]
      rw [dpt_im, abs_of_pos h0, hnorm, one_div, inv_pow]
      rw [show (2 : ℝ) ^ k / ((2 ^ k) ^ 2 * (((n : ℝ) - y) ^ 2 + 1)) =
        (2 ^ k)⁻¹ * (1 / (((n : ℝ) - y) ^ 2 + 1)) by field_simp]
      rw [mul_comm 3, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hfl
    refine (tsum_le_tsum hterm).trans_eq ?_
    rw [ENNReal.tsum_mul_left]
    have he : ∑' n : ℤ, ENNReal.ofReal (1 / (((n - ⌊y⌋ : ℤ) : ℝ) ^ 2 + 1)) = S :=
      (Equiv.subRight ⌊y⌋).tsum_eq fun n : ℤ ↦ ENNReal.ofReal (1 / ((n : ℝ) ^ 2 + 1))
    rw [he, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), one_div,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, one_div]
    ring
  have htop : 3 * S * 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hStop) ENNReal.ofNat_ne_top
  refine ⟨(3 * S * 2).toNNReal, fun x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal htop]
  let g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (|w.im| / ‖(x : ℂ) - w‖ ^ 2)
  change ∑' w : ↥(dyadicExample ∩ {w : ℂ | 1 < |w.im|}), g w ≤ _
  rw [tsum_dyadicExample_inter _ g]
  calc ∑' k, ∑' n, {w : ℂ | 1 < |w.im|}.indicator g (dpt k n)
      ≤ ∑' k : ℕ, 3 * S * (1 / 2) ^ k := tsum_le_tsum fun k ↦
        (tsum_le_tsum fun n ↦ indicator_le_self _ g _).trans (hrow k x)
    _ = 3 * S * 2 := by
        rw [ENNReal.tsum_mul_left, one_div, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
          inv_inv]

/-- The example is an interpolation sequence for `𝓑` (p. 4). -/
theorem isInterpolation_dyadicExample : IsInterpolation dyadicExample :=
  (theoremB isDiscreteSeq_dyadicExample).2
    ⟨conditionI_dyadicExample, conditionII_dyadicExample⟩

private lemma dpt_sub_ofReal_re (x : ℝ) (k : ℕ) (n : ℤ) :
    (dpt k n - x).re = 2 ^ k * ((n : ℝ) - x / 2 ^ k) := by
  rw [sub_re, dpt_re, ofReal_re]
  field_simp

/-- Lower bound: each of the rows with `2^k ≤ r / 2` contributes at least `r / 2`. -/
private lemma le_tsum_indicator_ball (x : ℝ) {r : ℝ} (hr : 4 ≤ r) :
    ENNReal.ofReal (1 / (4 * Real.log 2) * (r * Real.log r)) ≤
      ∑' k, ∑' n, (ball (x : ℂ) r).indicator (fun w ↦ ENNReal.ofReal |w.im|) (dpt k n) := by
  have hr0 : 0 < r := by linarith
  have hlr : 2 * Real.log 2 ≤ Real.log r := by
    have h := Real.log_le_log (by norm_num) hr
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  set g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal |w.im|
  have hg : ∀ k n, dpt k n ∈ ball (x : ℂ) r →
      (ball (x : ℂ) r).indicator g (dpt k n) = ENNReal.ofReal (2 ^ k) := by
    intro k n h
    rw [indicator_of_mem h]
    simp only [g, dpt_im]
    rw [abs_of_pos (by positivity)]
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near (x := r / 2) (by linarith) (one_lt_two (α := ℝ))
  have hrow : ∀ k ∈ Finset.range (N + 1),
      ENNReal.ofReal (r / 2) ≤ ∑' n, (ball (x : ℂ) r).indicator g (dpt k n) := by
    intro k hk
    have h0 : (0 : ℝ) < 2 ^ k := by positivity
    have hk' : (2 : ℝ) ^ k ≤ r / 2 :=
      (pow_le_pow_right₀ one_le_two (Finset.mem_range_succ_iff.1 hk)).trans hN
    set ρ : ℝ := r / 2 / 2 ^ k
    have hρ1 : 1 ≤ ρ := (one_le_div h0).2 hk'
    have hρk : ρ * 2 ^ k = r / 2 := div_mul_cancel₀ _ h0.ne'
    set t := Finset.Ioo ⌊x / 2 ^ k - ρ⌋ ⌈x / 2 ^ k + ρ⌉ with ht
    have hval : ∀ n ∈ t, (ball (x : ℂ) r).indicator g (dpt k n) = ENNReal.ofReal (2 ^ k) := by
      intro n hn
      refine hg k n ?_
      rw [ht, mem_Ioo_floor_ceil] at hn
      rw [mem_ball, Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |(dpt k n - x).re| < r / 2 := by
        rw [dpt_sub_ofReal_re, abs_mul, abs_of_pos h0, ← hρk, mul_comm ρ]
        exact mul_lt_mul_of_pos_left hn h0
      have h2 : |(dpt k n - x).im| ≤ r / 2 := by
        rw [sub_im, dpt_im, ofReal_im, sub_zero, abs_of_pos h0]
        exact hk'
      linarith
    refine le_trans ?_ (sum_le_tsum t)
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← hρk]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ h0.le)
    have h1 : 2 * ρ - 1 ≤ (t.card : ℝ) :=
      (card_Ioo_floor_ceil (y := x / 2 ^ k) (by linarith : 0 < ρ)).1
    linarith
  refine le_trans ?_ (sum_le_tsum (Finset.range (N + 1)))
  refine le_trans ?_ (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.log (r / 2) ≤ (N + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hN'.le
  rw [Real.log_div hr0.ne' two_ne_zero] at h1
  have h2 : Real.log r / (2 * Real.log 2) ≤ (N + 1 : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc 1 / (4 * Real.log 2) * (r * Real.log r)
      = Real.log r / (2 * Real.log 2) * (r / 2) := by field_simp; ring
    _ ≤ (N + 1 : ℕ) * (r / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Upper bound: only the rows with `2^k < r` count, and each contributes at most `3 r`. -/
private lemma tsum_indicator_ball_le (x : ℝ) {r : ℝ} (hr : 4 ≤ r) :
    ∑' k, ∑' n, (ball (x : ℂ) r).indicator (fun w ↦ ENNReal.ofReal |w.im|) (dpt k n) ≤
      ENNReal.ofReal (6 / Real.log 2 * (r * Real.log r)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : 0 < r := by linarith
  have hlr : Real.log 2 ≤ Real.log r := Real.log_le_log two_pos (by linarith)
  set g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal |w.im|
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near (x := r) (by linarith) (one_lt_two (α := ℝ))
  have hmem : ∀ k n, dpt k n ∈ ball (x : ℂ) r →
      (2 : ℝ) ^ k < r ∧ |(n : ℝ) - x / 2 ^ k| < r / 2 ^ k := by
    intro k n h
    have h0 : (0 : ℝ) < 2 ^ k := by positivity
    rw [mem_ball, Complex.dist_eq] at h
    constructor
    · have h1 := (Complex.abs_im_le_norm (dpt k n - x)).trans_lt h
      rwa [sub_im, dpt_im, ofReal_im, sub_zero, abs_of_pos h0] at h1
    · have h1 := (Complex.abs_re_le_norm (dpt k n - x)).trans_lt h
      rw [dpt_sub_ofReal_re, abs_mul, abs_of_pos h0] at h1
      rwa [lt_div_iff₀' h0]
  have hzero : ∀ k ∉ Finset.range (N + 1),
      ∑' n, (ball (x : ℂ) r).indicator g (dpt k n) = 0 := by
    intro k hk
    refine tsum_eq_zero_iff.2 fun n ↦ indicator_of_notMem (fun h ↦ hk ?_) _
    have h1 := (pow_lt_pow_iff_right₀ one_lt_two).1 ((hmem k n h).1.trans hN')
    exact Finset.mem_range.2 h1
  have hrow : ∀ k ∈ Finset.range (N + 1),
      ∑' n, (ball (x : ℂ) r).indicator g (dpt k n) ≤ ENNReal.ofReal (3 * r) := by
    intro k hk
    have h0 : (0 : ℝ) < 2 ^ k := by positivity
    have hk' : (2 : ℝ) ^ k ≤ r :=
      (pow_le_pow_right₀ one_le_two (Finset.mem_range_succ_iff.1 hk)).trans hN
    set ρ : ℝ := r / 2 ^ k
    have hρk : ρ * 2 ^ k = r := div_mul_cancel₀ _ h0.ne'
    set t := Finset.Ioo ⌊x / 2 ^ k - ρ⌋ ⌈x / 2 ^ k + ρ⌉ with ht
    have hout : ∀ n ∉ t, (ball (x : ℂ) r).indicator g (dpt k n) = 0 := by
      intro n hn
      refine indicator_of_notMem (fun h ↦ hn ?_) _
      rw [ht, mem_Ioo_floor_ceil]
      exact (hmem k n h).2
    rw [tsum_eq_sum hout]
    refine (Finset.sum_le_card_nsmul t _ (ENNReal.ofReal (2 ^ k)) fun n _ ↦ ?_).trans ?_
    · refine (indicator_le_self _ g _).trans_eq ?_
      simp only [g, dpt_im]
      rw [abs_of_pos h0]
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (t.card : ℝ) ≤ 2 * ρ + 1 :=
      (card_Ioo_floor_ceil (y := x / 2 ^ k) (by positivity : 0 < ρ)).2
    have h2 := mul_le_mul_of_nonneg_right h1 h0.le
    linarith
  rw [tsum_eq_sum hzero]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (N : ℝ) * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hN
  have h2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log r / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    push_cast
    linarith
  calc ((N + 1 : ℕ) : ℝ) * (3 * r) ≤ 2 * Real.log r / Real.log 2 * (3 * r) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 6 / Real.log 2 * (r * Real.log r) := by ring

/-- `∑_{λ ∈ Λ ∩ D} |Im λ| ≃ r log r` for the discs `D` of radius `r ≥ r₀` centred on the real line
(p. 4). -/
theorem sum_abs_im_dyadicExample :
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < r₀ ∧ ∀ x r : ℝ, r₀ ≤ r →
      ENNReal.ofReal (c * (r * Real.log r)) ≤
          ∑' w : ↥(dyadicExample ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ∧
        ∑' w : ↥(dyadicExample ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ≤
          ENNReal.ofReal (C * (r * Real.log r)) := by
  refine ⟨1 / (4 * Real.log 2), 6 / Real.log 2, 4, by positivity, by positivity, by norm_num,
    fun x r hr ↦ ?_⟩
  rw [tsum_dyadicExample_inter _ fun w ↦ ENNReal.ofReal |w.im|]
  exact ⟨le_tsum_indicator_ball x hr, tsum_indicator_ball_le x hr⟩

/-- The two-sided Carleson condition fails for the example (p. 4). -/
theorem not_isTwoSidedCarleson_dyadicExample : ¬ IsTwoSidedCarleson dyadicExample := by
  rintro ⟨C, hC⟩
  obtain ⟨c, _, r₀, hc, -, hr₀, h⟩ := sum_abs_im_dyadicExample
  set r : ℝ := max r₀ (Real.exp (C / c + 1))
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1 := (h 0 r (le_max_left _ _)).1.trans (hC 0 r hr0)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hr0.le)] at h1
  have h2 : C / c + 1 ≤ Real.log r :=
    (Real.le_log_iff_exp_le hr0).2 (le_max_right _ _)
  have h3 : c * Real.log r ≤ C := by
    refine le_of_mul_le_mul_right ?_ hr0
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 hc.le
  rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one] at h4
  linarith

/-- The example is not interpolating for any Bernstein space `B_σ` (p. 4). -/
theorem not_isBernsteinInterpolating_dyadicExample {σ : ℝ} (hσ : 0 < σ) :
    ¬ IsBernsteinInterpolating σ dyadicExample := by
  exact fun h ↦ not_isTwoSidedCarleson_dyadicExample <| isTwoSidedCarleson_iff.2
    (OCS.theorem1_necessity_separated_carleson hσ _
      ((isBernsteinInterpolating_iff hσ.le).1 h)).2

/-- There are interpolation sequences for `𝓑` that are not interpolating for any `B_σ` (p. 4). -/
theorem exists_isInterpolation_not_isBernsteinInterpolating :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ∀ σ : ℝ, 0 < σ → ¬ IsBernsteinInterpolating σ Λ :=
  ⟨dyadicExample, isInterpolation_dyadicExample,
    fun _ hσ ↦ not_isBernsteinInterpolating_dyadicExample hσ⟩

end BernsteinAlgebra
