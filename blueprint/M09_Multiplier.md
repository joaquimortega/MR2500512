# M09 — The function `F = h G`
File `BernsteinAlgebra/Multiplier.lean`. Depends on: M06 (only the definitions); vendored `Products/Canonical`, `Products/Blaschke`, `Sufficiency/PoissonIntegrals`, `Sufficiency/Potentials`, `Lemma3/Main`. Paper: p. 9.

## Statements
```lean
variable {Λ : Set ℂ}

/-- Condition (ii) for a sequence in `{Im z > 1}`, with real sums: the Poisson sums
`∑ P_{Im λ}(t - Re λ)` converge and are bounded in `t`. -/
theorem ConditionII.exists_tsum_poissonKer_le (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      Summable (fun w : Λ ↦ OCS.poissonKer (w : ℂ).im (w : ℂ).re t) ∧
        ∑' w : Λ, OCS.poissonKer (w : ℂ).im (w : ℂ).re t ≤ K

/-- `Λ` is a Blaschke sequence. -/
theorem ConditionII.isBlaschkeSeq (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    OCS.IsBlaschkeSeq Λ

/-- The convergence factors of `G`. -/
def upperConv (w : ℂ) : ℝ :=
  OCS.poissonConv w.im w.re

/-- The canonical product `G(z) = ∏ (1 - z / λ) e^{c_λ z}` converges. -/
theorem ConditionII.isGenusOneData (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) :
    OCS.IsGenusOneData Λ (fun w ↦ (upperConv w : ℂ))

/-- The density `m(t) = N / π - ∑ P_{Im λ}(t - Re λ)` of `Ψ` on the real line, `2 π m = ΔΨ`. -/
def upperWeight (N : ℝ) (Λ : Set ℂ) (t : ℝ) : ℝ :=
  N / Real.pi - ∑' w : Λ, OCS.poissonKer (w : ℂ).im (w : ℂ).re t

/-- `ΔΨ ≃ dx` on the real line if `N` is large. -/
theorem ConditionII.exists_isMultWeight (hup : ∀ w ∈ Λ, 1 < w.im)
    (hii : ConditionII Λ) :
    ∃ N : ℝ, 0 < N ∧ OCS.IsMultWeight (upperWeight N Λ) (N / (2 * Real.pi)) (N / Real.pi)

/-- `Ψ = N |Im z| - φ` is the potential of its density: `φ(z) + U_m(z) = N |Im z|`, where
`φ(z) = ∑_λ (log |z - λ^*| - log |λ| + c_λ Re z)`, `λ^* = conj λ` if `Im z > 0` and `λ^* = λ`
otherwise. -/
theorem suffPhi_add_multU (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ)
    (N : ℝ) (z : ℂ) :
    OCS.suffPhi Λ upperConv z + OCS.multU (upperWeight N Λ) 0 z = N * |z.im|

/-- `log |G| = φ + log |B|` in the upper half-plane. -/
theorem log_norm_canonicalProd_eq (hup : ∀ w ∈ Λ, 1 < w.im) (hii : ConditionII Λ) {z : ℂ}
    (hz : 0 < z.im) (hzΛ : z ∉ Λ) :
    Real.log ‖OCS.canonicalProd Λ (fun w ↦ (upperConv w : ℂ)) z‖ =
      OCS.suffPhi Λ upperConv z + Real.log ‖OCS.blaschkeProd Λ z‖

/-- **The function `F = h G`** (p. 9): `|F(z)| ≤ K e^{N |Im z|}` on `ℂ`, `F` has simple zeros at the
points of `Λ`, no other zero in `{Im z > 0}`, and `|F(z)| ≥ c e^{N |Im z|} |B(z)|` for
`Im z ≥ 1/2`. -/
theorem exists_upper_generating (hup : ∀ w ∈ Λ, 1 < w.im)
    (hii : ConditionII Λ) :
    ∃ (F : ℂ → ℂ) (N c K : ℝ), 0 < N ∧ 0 < c ∧ 0 < K ∧ Differentiable ℂ F ∧
      (∀ z : ℂ, ‖F z‖ ≤ K * Real.exp (N * |z.im|)) ∧
      (∀ w ∈ Λ, F w = 0 ∧ deriv F w ≠ 0) ∧ (∀ z : ℂ, 0 < z.im → F z = 0 → z ∈ Λ) ∧
      ∀ z : ℂ, 1 / 2 ≤ z.im → c * Real.exp (N * z.im) * ‖OCS.blaschkeProd Λ z‖ ≤ ‖F z‖
```

**Warning.** `Λ` need not satisfy the two-sided Carleson condition (the example of p. 4 does not), so the lemmas of `Potentials.lean` with the hypotheses `IsSeparated` and `IsTwoSidedCarlesonSeq` cannot be used. Use those without them:
`multU_poissonKer`, `multU_const_mul`, `multU_one`, `phiTerm_eq`, `phiDefect_sameSide`, `phiDefect_nonneg`, `summable_suffPhi`, `log_norm_canonicalProd_le_suffPhi`, `abs_poissonConv_sub_le`, and all of `Canonical.lean` and `Blaschke.lean`.

## Proofs
For `w ∈ Λ`: `P_{Im w}(t - Re w) = OCS.poissonKer (Im w) (Re w) t = Im w/(π |t - w|²)`.

**`exists_tsum_poissonKer_le`.** Condition (ii) at `x = t`, divided by `π` (`OCS.summable_and_tsum_le_of_ofReal`; the index set `{w ∈ Λ, 1 < |Im w|}` is `Λ`).

**`isBlaschkeSeq`.** Condition (ii) at `x = 0`: `∑ Im w/|w|² < ∞`; no point of `Λ` is real.

**`isGenusOneData`.** `0 ∉ Λ`. `∑ |w|⁻² ≤ ∑ Im w/|w|² < ∞` as `Im w > 1`; in particular `|w| < 2` for finitely many `w`. For `|w| ≥ 2`, `|c_w - Re(1/w)| ≤ 11 Im w/|w|³` (`abs_poissonConv_sub_le`, `Re(1/w) = Re w/|w|²`) and
`|Re(1/w) - 1/w| = Im w/|w|²`; so `∑ |c_w - 1/w| < ∞`. (The paper starts with "any entire function `G`" with zero set `Λ₊`. With these real convergence factors no harmonic correction is needed.)

**`exists_isMultWeight`.** Let `K` be the bound of the Poisson sums, `N = 2πK`. Then `N/(2π) = N/π - K ≤ m ≤ N/π`. Measurability: countable sum of continuous functions.

`Λ` is countable by `(isGenusOneData …).countable`.

**`suffPhi_add_multU`** (a complete proof is in `scratch/rv2_x.lean`, `rv_identity`) ([MOO06, Lemma 10] and the definition of `Ψ`). `U_m(z) = ∫ k_z(t) m(t) dt` with a kernel `k_z` integrable (`integrable_multUIntegrand` for `m = 1`). As `∑_w P_w(t)` is bounded, `∑_w ∫ |k_z| P_w < ∞` and
`U_m = (N/π) U_1 - ∑_w U_{P_w}` (`integral_tsum`; copy the proof of `OCS.hasSum_multU_poissonKer`, which uses the Carleson condition only for the bound of the Poisson sums). `U_1(z) = π|Im z|` and
`U_{P_w}(z) = log|Re z - Re w + i(|Im z| + Im w)| - log|w| + Re z · c_w` (`multU_poissonKer`), the term of `suffPhi` at `w`.

**`log_norm_canonicalProd_eq`.** `log|G(z)| = ∑ (log|1 - z/w| + Re(z c_w))` (`hasSum_log_norm_canonicalProd`). By `phiTerm_eq` the term of `φ` is this plus the defect `log|Re z - Re w + i(Im z + Im w)| - log|z - w| = -log ρ(z, w)` (`phiDefect_sameSide`,
as `Im z Im w > 0`). Sum with `hasSum_log_pseudoHyp`: `φ = log|G| - log|B|`.

**`exists_upper_generating`.** Take `h = OCS.multF m 0`, `m = upperWeight N Λ`: this is the function of the proof of Lemma 3 of [OS99] (`OCS.lemma3` itself is existential and does not say that the zeros are relatively dense, which is needed in the
strip `|Im z| ≤ 1`). `m` is a weight with `a = N/(2π)`, `b = N/π`. `h` is entire with zero set `Γ = multGammaC m ⊂ ℝ` (`differentiable_multF`, `multF_eq_zero_iff`). `F = hG`. Proofs of the first two items below that compile are in
`scratch/rv2_x.lean` (`rv_upper`, `rv_lower`): copy them.
* *Upper bound of `h`.* `|h| ≤ K e^{U_m}` on `ℂ`: for `|Im z| ≥ 1`, `log_norm_multF_sub_multU_eq_multG` and `norm_multG_le` give `|log|h| - U_m| ≤ π/(2a|Im z|)`. For `|Im z| ≤ 1` use `multF_estimate_two`, `|h| ≤ c₂ dist(z, Γ) e^{U_m}`, and
  `dist(z, Γ) ≤ 3/a + 1` (`exists_infDist_multGammaC_eq`, `multBary_mem`, `norm_ofReal_sub_le_of_near`).
* *Lower bound of `h`.* For `Im z ≥ 1/2`: `log|h| ≥ U_m - π/a`.
* *`F ∈ 𝓑`.* For `z ∉ Λ`, `log|G| ≤ φ` (`log_norm_canonicalProd_le_suffPhi`), so `|F| ≤ K e^{U_m + φ} = K e^{N|Im z|}`; on `Λ`, `F = 0`.
* *Zeros.* `h(w) ≠ 0` for `Im w > 0`, `G` has simple zeros exactly at `Λ` (`canonicalProd_eq_zero_iff`, `deriv_canonicalProd_ne_zero`), `F'(w) = h(w) G'(w)`.
* *Lower bound of `F`.* For `Im z ≥ 1/2`, `z ∉ Λ`: `log|F| = log|h| + log|G| ≥ U_m - π/a + φ + log|B| = N Im z - π/a + log|B|`. For `z ∈ Λ`, `B(z) = 0`.

## Implementation notes
* The convergence factors of `G` are real (`upperConv`), so no harmonic correction of the paper's "any entire function `G`" is needed.
* `OCS.lemma3` is existential, so `h = OCS.multF m 0` is used directly.
* The bounds for `h` (private lemmas `norm_multF_le_exp`, `le_log_norm_multF`) and the proof of `suffPhi_add_multU` are taken from `scratch/rv2_x.lean`.
