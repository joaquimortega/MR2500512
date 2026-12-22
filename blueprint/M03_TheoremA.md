# M03 — Theorem A
File `BernsteinAlgebra/TheoremA.lean`. Depends on: M01, M02; vendored `OrtegaCerdaSeip/Bernstein/NormalFamily.lean` (Montel's theorem, `OCS.exists_tendstoLocallyUniformlyOn_of_ultrafilter`). Paper: pp. 2, 3, 5, 6.

## Statements
```lean
variable {Λ : Set ℂ}

/-- The factor `w_λ(z) = (sin(z - λ) / (z - λ))³ e^{i σ_λ M (z - λ)}`, with `σ_λ = 1` if
`Im λ < 0` and `σ_λ = -1` otherwise (p. 5). -/
def decayFactor (M : ℝ) (a z : ℂ) : ℂ :=
  csinc (z - a) ^ 3 * Complex.exp (I * (if a.im < 0 then 1 else -1) * M * (z - a))

/-- The decay factor `w_λ` is `1` at `λ`. -/
theorem decayFactor_self (M : ℝ) (a : ℂ) : decayFactor M a a = 1

/-- The decay factor `w_λ` is entire. -/
theorem differentiable_decayFactor (M : ℝ) (a : ℂ) : Differentiable ℂ (decayFactor M a)

/-- `|e^{i σ M (z - a)}| ≤ e^{M |Im z| - M |Im a|}` for `M ≥ 0`, where `σ = 1` if `Im a < 0` and
`σ = -1` otherwise. -/
theorem norm_exp_signed_le {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) :
    ‖Complex.exp (I * (if a.im < 0 then 1 else -1) * M * (z - a))‖ ≤
      Real.exp (M * |z.im| - M * |a.im|)

/-- `|w_λ(z)| ≤ 2 e^{(M+3) |Im z|} e^{-(M-3) |Im λ|} / (1 + |z - λ|³)` (p. 5). -/
theorem norm_decayFactor_le {M : ℝ} (hM : 0 ≤ M) (a z : ℂ) :
    ‖decayFactor M a z‖ ≤ 2 * Real.exp ((M + 3) * |z.im|) * Real.exp (-(M - 3) * |a.im|) /
      (1 + ‖z - a‖ ^ 3)

/-- (b) implies (c) in Theorem A (Baire's theorem and normal families). -/
theorem IsFreeInterpolation.hasPeakFunctions (h : IsFreeInterpolation Λ) :
    HasPeakFunctions Λ

/-- (c) implies (d) in Theorem A, with `F = ∑ w_λ g_λ`, `g_λ(z) = f_λ(z)² sin(z - λ)`; moreover
`F'(λ) = 1` on `Λ`. -/
theorem HasPeakFunctions.exists_generatingFunction (h : HasPeakFunctions Λ) :
    ∃ F : ℂ → ℂ, MemB F ∧ (∀ w ∈ Λ, F w = 0) ∧ ∀ w ∈ Λ, deriv F w = 1

/-- (d) implies (a) in Theorem A, with bounds: `f = ∑ v_λ w_λ F / (F'(λ) (· - λ))`. -/
theorem HasGeneratingFunction.exists_interpolation (h : HasGeneratingFunction Λ) {C : ℝ}
    (hC : 0 < C) :
    ∃ M σ : ℝ, 0 < M ∧ 0 < σ ∧ ∀ (v : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ K) →
      ∃ f : ℂ → ℂ, MemB f ∧ (∀ w ∈ Λ, f w = v w) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M * K

/-- **Theorem A** (p. 3). -/
theorem theoremA (Λ : Set ℂ) :
    List.TFAE [IsInterpolation Λ, IsFreeInterpolation Λ, HasPeakFunctions Λ,
      HasGeneratingFunction Λ]

/-- **Stability of the interpolation** (p. 2): for each `C > 0` there are `M, σ > 0` such that data
with `|v_λ| e^{-C |Im λ|} ≤ K` are interpolated by some `f ∈ 𝓑` with
`|f(z)| e^{-σ |Im z|} ≤ M K`. -/
theorem stable_interpolation (h : IsInterpolation Λ) {C : ℝ} (hC : 0 < C) :
    ∃ M σ : ℝ, 0 < M ∧ 0 < σ ∧ ∀ (v : ℂ → ℂ) (K : ℝ), 0 ≤ K →
      (∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ K) →
      ∃ f : ℂ → ℂ, MemB f ∧ (∀ w ∈ Λ, f w = v w) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M * K

/-- An interpolation sequence is weakly separated. -/
theorem IsInterpolation.isWeaklySeparated (h : IsInterpolation Λ) : IsWeaklySeparated Λ
```

## Proofs
**`norm_decayFactor_le`.** `|e^{iσM(z-λ)}| = e^{-σM(Im z - Im λ)}`. If `Im λ < 0`, `σ = 1`: the exponent is `-M Im z + M Im λ ≤ M|Im z| - M|Im λ|`. If `Im λ ≥ 0`, `σ = -1`: `M Im z - M Im λ ≤ M|Im z| - M|Im λ|`. With
`norm_csinc_pow_three_le` and `|Im(z - λ)| ≤ |Im z| + |Im λ|` this gives the bound. (The paper leaves `σ_λ` undefined for `Im λ = 0`; any choice works.)

**(b) ⇒ (c).** Let `E = ℓ^∞(Λ)` (`lp (fun _ : Λ ↦ ℂ) ∞`), a Banach space, and for `n ∈ ℕ`
`S_n = {v ∈ E : ∃ f entire, f(λ) = v_λ on Λ, |f(z)| ≤ n e^{n|Im z|}}`.
1. `E = ⋃ S_n` by `isFreeInterpolation_iff` and `MemB.exists_norm_le`.
2. `S_n` is closed. Let `v_k → v` with `v_k ∈ S_n` and functions `f_k`. By Montel's theorem the `f_k` converge locally uniformly along an ultrafilter finer than `atTop` to an entire `f` with the same bound; `f(λ) = lim v_k(λ) = v(λ)`.
   (The paper does not mention that `S_n` must be closed: NOTEBOOK.)
3. Baire (`nonempty_interior_of_iUnion_of_closed`): some `S_n` contains a ball `B(v₀, r)`. If `‖v‖ < r` then `v = (v₀ + v) - v₀` is the trace of `f₁ - f₂`, with `|f₁ - f₂| ≤ 2n e^{n|Im z|}`. (The paper says "since `0 ∈ S_n`"; what is used is that
   `S_n` is convex and symmetric, or this subtraction.)
4. For `λ ∈ Λ` apply this to `v = (r/2) δ_λ` and divide by `r/2`: `f_λ(λ') = δ_{λλ'}`, `|f_λ(z)| ≤ (4n/r) e^{n|Im z|}`. So (c) holds with `A = 4n/r + 1`, `B = 1`, `C = n + 1`.
The paper works in the unit ball `S` of `E`; it is the same argument.

**(c) ⇒ (d).** Let `A, B, C, f_λ` be as in (c), `C₁` the constant of Lemma 1 (ii) (`lemma1_ii (lemma1_i h)`), and `M = 2B + 4 + C₁` (≥ 3). `g_λ(z) = f_λ(z)² sin(z - λ)`, `F = ∑_λ w_λ g_λ`.
1. `|g_λ(z)| ≤ A² e^{2C|Im z|} e^{2B|Im λ|} e^{|Im z| + |Im λ|}`. So `|w_λ(z) g_λ(z)| ≤ 2A² e^{(M+2C+4)|Im z|} e^{-(M-2B-4)|Im λ|} / (1 + |z - λ|³)`, and `M - 2B - 4 = C₁`.
2. *Convergence.* On `|z| ≤ R`: `1 + |λ|³ ≤ 1 + 4(|z - λ|³ + R³) ≤ 4(1 + R³)(1 + |z - λ|³)`. So the terms are bounded on `|z| ≤ R` by `C_R e^{-C₁|Im λ|}/(1 + |λ|³)`, summable by Lemma 1 (ii) with `β = 3`, `z = 0`. The sum is entire
   (`differentiableOn_tsum_of_summable_norm`), and `F' = ∑ (w_λ g_λ)'` (`hasSum_deriv_of_summable_norm`).
3. *Bound.* Lemma 1 (ii) at `z`: `|F(z)| ≤ 2A² K e^{(M+2C+4)|Im z|}`, so `F ∈ 𝓑`.
4. *Values.* `g_λ(λ') = 0` for all `λ, λ' ∈ Λ`, so `F = 0` on `Λ`. `(w_λ g_λ)'(μ) = w_λ(μ) g_λ'(μ)` as `g_λ(μ) = 0`; `g_λ'(μ) = 2 f_λ(μ) f_λ'(μ) sin(μ - λ) + f_λ(μ)² cos(μ - λ)`, which is `0` for `μ ≠ λ` and `1` for `μ = λ`. So `F'(μ) = w_μ(μ) = 1`.

**(d) ⇒ (a), with bounds.** Let `F, ε, C'` be as in (d) (`|F'(λ)| ≥ ε e^{-C'|Im λ|}`), `|F| ≤ K_F e^{c|Im z|}`. `Λ` is weakly separated by `HasGeneratingFunction.hasPeakFunctions` and `lemma1_i`; `C₁` from Lemma 1 (ii). Given `C`, put
`M₀ = 3 + C + C' + C₁`. For data with `|v_λ| ≤ K e^{C|Im λ|}` define `f(z) = ∑_λ v_λ w_λ(z) dslope F λ z / F'(λ)`, `w_λ = decayFactor M₀ λ`.
Each term is at most `K e^{C|Im λ|} · 2 e^{(M₀+3)|Im z|} e^{-(M₀-3)|Im λ|}/(1+|z-λ|³) · K_F e^{2c} e^{c|Im z|} · ε⁻¹ e^{C'|Im λ|} = 2 K K_F e^{2c} ε⁻¹ e^{(M₀+3+c)|Im z|} e^{-C₁|Im λ|}/(1 + |z-λ|³)`.
As before the sum is entire and `|f(z)| ≤ M K e^{σ|Im z|}` with `σ = M₀ + 3 + c`, `M = 2 K_F e^{2c} ε⁻¹ K₃ + 1`. At `μ ∈ Λ`: for `λ ≠ μ`, `dslope F λ μ = F(μ)/(μ - λ) = 0`; for `λ = μ`, `w = 1` and `dslope F μ μ = F'(μ)`. So `f(μ) = v_μ`.
If `K = 0` the bound holds as well.

**`theoremA`.** (a) ⇒ (b) `IsInterpolation.isFreeInterpolation`; (b) ⇒ (c); (c) ⇒ (d) with `ε = C = 1` (`e^{-|Im λ|} ≤ 1`); (d) ⇒ (a): data with (1) for `C` and `M`; use `K = max M 0`.

**`stable_interpolation`.** By Theorem A, (d) holds; use `HasGeneratingFunction.exists_interpolation`. (The paper uses the open mapping theorem; the formula of (d) ⇒ (a) gives it directly.)
**`isWeaklySeparated`.** (a) ⇒ (c) and `lemma1_i`.

## Implementation notes

* The convergence of the two interpolation series, (c) ⇒ (d) and (d) ⇒ (a), is the single private
  lemma `interpolation_series` (Lemma 1 (ii) with `β = 3`).
* NOTEBOOK: in (b) ⇒ (c) the paper does not mention that the sets to which Baire's theorem is
  applied must be closed; this follows from Montel's theorem.  The difference of two interpolating
  functions replaces the paper's appeal to `0 ∈ S_n`.
* NOTEBOOK: the paper leaves the sign `σ_λ` undefined for `Im λ = 0`; `decayFactor` takes `-1`.
* The stability of the interpolation follows from the explicit formula of (d) ⇒ (a), not from the
  open mapping theorem used in the paper.
* (b) ⇒ (c): the sets `S_n` are `boundedTraces`; steps 1 and 2 are `iUnion_boundedTraces` and
  `isClosed_boundedTraces`.
* (c) ⇒ (d): the bound of a term is `norm_peakTerm_le`, its derivatives on `Λ` are
  `deriv_peakTerm_of_eq_zero` and `deriv_peakTerm_self`.
* The bound `|e^{iσM(z-λ)}| ≤ e^{M|Im z| - M|Im λ|}` is the public lemma `norm_exp_signed_le`,
  used again in Lemma 3 (M05).
