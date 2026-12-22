# M04 — Lemma 4: a perturbation of the sine
File `BernsteinAlgebra/SineType.lean`. Depends on: M01; vendored `OrtegaCerdaSeip/Sufficiency/HA.lean`, `HAPerturb.lean` (perturbed products), `Potentials.lean` (`multU_one`). Paper: pp. 6–7.

## Statements
```lean
/-- Uniform form of the estimate of the perturbed product: if the zeros `k ∈ ℤ` of `sin (π z)` are
moved to `k + i η_k`, `|η_k| ≤ 1/2`, there is an entire function with these zeros and
`c e^{π |Im z|} min(1, dist(z, zeros)) ≤ |F(z)| ≤ K e^{π |Im z|}`, where `c` and `K` do not
depend on `η`. -/
theorem exists_perturbed_sine :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ η : ℤ → ℝ, (∀ k, |η k| ≤ 1 / 2) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ k : ℤ, F ((k : ℂ) + η k * I) = 0) ∧
        (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧
        ∀ z : ℂ, ∀ d : ℝ, d ≤ 1 → (∀ k : ℤ, d ≤ ‖z - ((k : ℂ) + η k * I)‖) →
          c * d * Real.exp (Real.pi * |z.im|) ≤ ‖F z‖

/-- **Lemma 4** (p. 6), quantitative form.  There are absolute constants `c, K > 0` such that, if
the points of `Λ` in the strip `|Im z| < 1` are at mutual distances `≥ 10 δ`, `0 < δ ≤ 1/20`, then
some entire `F` satisfies `|F(z)| ≤ K e^{π |Im z|}`, `F(0) = 0`, `|F(λ)| ≥ c δ` if `|λ| ≥ δ` and
`|F(λ)| ≥ c |λ|` if `|λ| < δ`. -/
theorem lemma4 :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (Λ : Set ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 20 →
      (∀ a ∈ Λ, ∀ b ∈ Λ, |a.im| < 1 → |b.im| < 1 → a ≠ b → 10 * δ ≤ ‖a - b‖) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (Real.pi * |z.im|)) ∧
        F 0 = 0 ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → c * δ ≤ ‖F w‖) ∧ ∀ w ∈ Λ, ‖w‖ < δ → c * ‖w‖ ≤ ‖F w‖
```

## Proofs
The paper replaces in `sin(πz) = πz ∏ (1 - z/k)` the factors `1 - z/k`, for the integers `k ≠ 0` that are near `Λ`, by `1 - z/p_k`, `p_k = k + iε_k`, and estimates `∑ log|1 - iε_k/(z - k)|`. The same product and the same estimate are in the
formalization of [OS99] (there the real zeros `γ_j` of a multiplier are moved to `γ_j + iδ_j`, `|δ_j| ≤ 1/2`).

**`exists_perturbed_sine`.**
1. The weight `m = 1` satisfies `OCS.IsMultWeight m 1 1`. `multPrim m x = x`, `multPt m j = j`, `multBary m j = ∫_j^{j+1} t dt = j + 1/2`, and `multU m 0 z = π|Im z|` (`OCS.multU_one`).
2. Given `η`, let `δ(t) = η_{⌊t⌋}`; so `δ(j + 1/2) = η_j`, `|δ| ≤ 1/2`. Let `P = OCS.perturbedF 1 0 δ`, entire (`differentiable_perturbedF`), with zero set `{j + 1/2 + iη_j}` (`canonicalProd_eq_zero_iff`). Put `F(z) = P(z + 1/2)`.
3. *The constant must not depend on `η`.* `OCS.exists_abs_log_norm_perturbedF_sub_le` says `|log|P(z)| - U(z) - log min(1, dist(z, Γ̃))| ≤ K` off the two zero sets, with `K` after `δ`. The proof gives a `K` that depends only on `m`: in `HAPerturb.lean` the constant of
   `exists_abs_tsum_log_norm_sub_le` is explicit in `a, b, M`, and in `HA.lean` it is `KF + Ke + (1/8)∑ γ_j⁻²`. So change the order of the quantifiers in these two vendored theorems (`∃ K, ∀ δ, (∀ t, |δ t| ≤ 1/2) → …`), adapt their uses in
   `exists_norm_perturbedF_le` and `exists_norm_perturbedF_ge`, and record it in `OrtegaCerdaSeip/VENDORED.md`. No other change in the vendored files.
4. Off the zero sets: `|F(z)| ≤ e^K e^{π|Im z|}` and `|F(z)| ≥ e^{-K} e^{π|Im z|} min(1, dist(z + 1/2, Γ̃))`, and `dist(z + 1/2, Γ̃) = inf_k |z - (k + iη_k)| ≥ d`.
5. At the points of the two zero sets: these sets are closed and discrete, so each point is a limit of points `z_n` outside, and both bounds pass to the limit (for the lower one with `d - |z_n - z|` in place of `d`). At a zero of `F` the lower bound
   has `d = 0`, so it is trivial.

**`lemma4`.** Let `c, K` be the constants above. Let `I` be the set of the `k ∈ ℤ ∖ {0}` for which some `λ ∈ Λ` has `|λ - k| < δ`. Put `η_k = 2δ` for `k ∈ I` and `η_k = 0` otherwise; `2δ ≤ 1/10 ≤ 1/2`. Then `F(0) = 0` because `η_0 = 0`.
*Claim: for `λ ∈ Λ` and `k ≠ 0`, `|λ - (k + iη_k)| ≥ δ`.* If `k ∉ I` this is the definition of `I`. If `k ∈ I`, let `λ₀ ∈ Λ`, `|λ₀ - k| < δ`, so `|Im λ₀| < 1`. For `λ = λ₀`: `|λ₀ - k - 2δi| ≥ 2δ - δ`. For `λ ≠ λ₀` with `|Im λ| < 1`:
`|λ - k| ≥ |λ - λ₀| - |λ₀ - k| ≥ 9δ`, so `|λ - k - 2δi| ≥ 7δ`. If `|Im λ| ≥ 1`: `|λ - k - 2δi| ≥ 1 - 2δ ≥ δ`.
So the distance of `λ` to all the zeros is at least `min(δ, |λ|)`, and `d = min(δ, |λ|) ≤ 1` in `exists_perturbed_sine` gives `|F(λ)| ≥ c min(δ, |λ|)`, with `e^{π|Im z|} ≥ 1`.
The paper chooses `ε_k ∈ (0, 5δ]`; `2δ` always works. In the paper `δ` and `ε` may depend on `Λ`; the explicit dependence is what Lemma 3 needs (NOTEBOOK).

## Implementation notes

* Step 5 is done by closedness and density: each of the two bounds defines a closed set, and the
  complement of the two zero sets is dense because these sets are countable. No sequences and no
  `d - |z_n - z|`.
* The two bounds in the whole plane are the private lemma `exists_perturbedF_one_bounds`.
* `exists_perturbed_sine` has no hypothesis `0 ≤ d`.
