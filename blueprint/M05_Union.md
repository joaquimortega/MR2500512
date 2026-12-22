# M05 — Lemma 3 and Theorem 2
File `BernsteinAlgebra/Union.lean`. Depends on: M02, M03, M04. Paper: pp. 6–7.

## Statements
```lean
variable {Λ : Set ℂ}

/-- **Lemma 3** (p. 6), corrected.  Let `Λ ∈ Int 𝓑`.  There are `B, C > 0` such that for each
`z₀ ∉ Λ` some `f ∈ 𝓑` satisfies `f(z₀) = 1`, `f = 0` on `Λ` and
`sup_z |f(z)| e^{-C |Im z|} ≤ B e^{C |Im z₀|} / min(1, d(z₀, Λ))`.  The last bound is stated for all
lower bounds `d ≤ 1` of the distances, which includes the case `Λ = ∅`. -/
theorem lemma3 (h : IsInterpolation Λ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ → ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧
      (∀ w ∈ Λ, f w = 0) ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ w ∈ Λ, d ≤ ‖z₀ - w‖) →
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (C * |z₀.im|) / d

/-- Lemma 3 with decay in `Im z₀`: the exponent `-C₂ |Im z₀|` is possible for every `C₂`, but the
constant `C₁` of the bound in `z` is then greater than `C₂`. -/
theorem lemma3_two_constants (h : IsInterpolation Λ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ B C₁ : ℝ, 0 < B ∧ 0 < C₁ ∧ ∀ z₀ : ℂ, z₀ ∉ Λ → ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧
      (∀ w ∈ Λ, f w = 0) ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ w ∈ Λ, d ≤ ‖z₀ - w‖) →
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C₁ * |z.im|) ≤ B * Real.exp (-C₂ * |z₀.im|) / d

/-- Lemma 3 as printed, with the bound `B e^{-C |Im z₀|} / d(z₀, Λ)`, is false: take `Λ = {0}` and
`z₀ → ∞` on the real line.  This concerns the factor `d(z₀, Λ)`; for the exponent see
`lemma3_printed_sign_false`. -/
theorem lemma3_printed_false :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ¬ ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ →
      ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧ (∀ w ∈ Λ, f w = 0) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ B * Real.exp (-C * |z₀.im|) / infDist z₀ Λ

/-- **Lemma 4** (p. 6) as printed, for all small `δ`; here `ε` may depend on `Λ` and `δ`. -/
theorem IsInterpolation.exists_lemma4 (h : IsInterpolation Λ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ F : ℂ → ℂ, MemB F ∧ F 0 = 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → ε ≤ ‖F w‖) ∧
        ∀ w ∈ Λ, ‖w‖ < δ → ε * ‖w‖ ≤ ‖F w‖

/-- **Theorem 2** (p. 6): a weakly separated union of two interpolation sequences for `𝓑` is an
interpolation sequence for `𝓑`. -/
theorem theorem2 {Λ₁ Λ₂ : Set ℂ} (h₁ : IsInterpolation Λ₁) (h₂ : IsInterpolation Λ₂)
    (h : IsWeaklySeparated (Λ₁ ∪ Λ₂)) : IsInterpolation (Λ₁ ∪ Λ₂)
```

## Proofs
**`lemma3`.** By Theorem A, `Λ` is weakly separated: `|a - b| ≥ c₀ e^{-α|Im a|}` for `a ≠ b` in `Λ`. Let `c, K` be the constants of Lemma 4 and `M, σ` those of `stable_interpolation` for `C = 1`.
Let `z₀ ∉ Λ`, `y = |Im z₀|`. If `Λ = ∅`, `f = 1`. Otherwise `Λ` is closed (discrete) and `D = min(1, dist(z₀, Λ)) > 0`; every `d` of the statement is `≤ D`.
1. `Λ' = {w - z₀ : w ∈ Λ}`. If `a - z₀, b - z₀ ∈ Λ'` have imaginary parts of modulus `< 1`, then `|Im a| ≤ y + 1` and `|a - b| ≥ c₀ e^{-α} e^{-αy}`. Let `δ = c₁ e^{-αy}`, `c₁ = min(1/20, c₀ e^{-α}/10)`. Lemma 4 for `Λ', δ` gives `F`.
   *Here is the gap of the paper*: for `z₀` not real, `δ` depends on `Im z₀`; so the constants of Lemma 4 have to be followed. They cost a factor `e^{α|Im z₀|}`, which the statement allows.
2. For `w ∈ Λ`: `|F(w - z₀)| ≥ c min(δ, |w - z₀|) ≥ c δ D` (as `δ, D ≤ 1`). Put `v_w = 1/F(w - z₀)`, `|v_w| ≤ K_v := e^{αy}/(c c₁ D)`. By stable interpolation there is `G ∈ 𝓑`, `G = v` on `Λ`, `|G(z)| ≤ M K_v e^{σ|Im z|}`.
3. `f(z) = 1 - F(z - z₀) G(z)`. `f(z₀) = 1`, `f = 0` on `Λ`, and `|f(z)| ≤ 1 + K e^{π|Im z| + πy} M K_v e^{σ|Im z|} ≤ (1 + KM/(c c₁)) e^{(π + σ)|Im z|} e^{(π+α)y}/D`.
So `B = 1 + KM/(c c₁)`, `C = π + σ + α`. The paper translates `Λ` and applies the case `z₀ = 0` to `Λ - z₀`; translating only `F` avoids the constants of `Λ - z₀`.

**`lemma3_two_constants`.** Multiply the `f` of `lemma3` by `e^{±i(C + C₂)(z - z₀)}`, with the sign for which `|e^{…}| = e^{-(C+C₂)(|Im z₀| ∓ Im z)} ≤ e^{(C+C₂)(|Im z| - |Im z₀|)}`.

**`lemma3_printed_sign_false`** (file `PrintedLemma3.lean`, after M12). `Λ = {2^k i}` is interpolating (subset of the example), `z₀ = 2^k i + 1`, `d(z₀, Λ) = 1`. In `D(2^k i, 2^k) ⊂ ℍ` the function `g(z) = f(z) e^{iC(z - 2^k i)}` is bounded by
`B e^{-C 2^k} e^{C Im z} e^{-C Im z + C 2^k} = B`, vanishes at the centre and `|g(z₀)| = 1`. Schwarz's lemma gives `1 ≤ B/2^k`, false for large `k`.

**`exists_lemma4`.** `lemma4` with `δ₀ = min(1/20, c₀ e^{-α}/10)`, `ε = c δ`.

**`lemma3_printed_false`.** `Λ = {0}` is interpolating (constants). For `z₀ = n ∈ ℕ`, `n ≥ 1`, the printed bound at `z = z₀` says `1 ≤ B/n`: false for `n > B`.

**`theorem2`.** We show (c) of Theorem A for `Λ₁ ∪ Λ₂`. Put `Λ₂' = Λ₂ ∖ Λ₁`, still interpolating. General step: if `Γ, Δ` are interpolating and disjoint, `Γ ∪ Δ` weakly separated, then there are peak functions for `λ ∈ Γ`:
`|λ - w| ≥ d := min(1, c₀) e^{-α|Im λ|}` for `w ∈ Δ`; Lemma 3 for `Δ`, `z₀ = λ`, gives `g` with `g(λ) = 1`, `g = 0` on `Δ`, `|g(z)| ≤ B e^{C|Im λ|} e^{α|Im λ|}/min(1,c₀) · e^{C|Im z|}`. With `f_λ` the peak function of `Γ`,
`h = f_λ g` is the peak function of `Γ ∪ Δ` at `λ`. Apply it to `(Λ₁, Λ₂')` and `(Λ₂', Λ₁)` and take the maximum of the constants. (The paper assumes tacitly `Λ₁ ∩ Λ₂ = ∅`.)

## Implementation notes

* `lemma3` is in three steps: the perturbed sine for `Λ - z₀` with its lower bound
  `c e^{-α |Im z₀|} D` on `Λ` (`exists_sine_sub`, the constant `c` is the product `c c₁` of the
  text), the interpolation of `1 / F(· - z₀)`, and the final estimate
  (`norm_one_sub_mul_mul_exp_le`).
* The separation step is shared by `lemma3` and `IsInterpolation.exists_lemma4`
  (`ten_mul_le_norm_sub`).
* `lemma3_two_constants` takes the sign of `decayFactor` and the bound `norm_exp_signed_le` of M03.
