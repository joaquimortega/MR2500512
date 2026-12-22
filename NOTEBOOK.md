# Notebook: Interpolation sequences for the Bernstein algebra (MR2500512)

Pages refer to the author's PDF (10 pages; Amer. Math. Soc. Transl. (2) 226 (2009), 75–84). The numbers of section 1 are used in the list of changes of the corrected version (`fixed/`).

## 1. Errors and gaps in the paper
1. **Lemma 3 (ii), p. 6 (false as printed).** The bound must be `B e^{C|Im z₀|} / min(1, d(z₀, Λ))`, not `B e^{-C|Im z₀|} / d(z₀, Λ)`. Counterexample to the printed form: `Λ = {0}`, `z₀ = n → ∞` (`lemma3_printed_false`): the value of `f` at `z₀` is `1`. The proof of Theorem 2 uses the right form.
2. **Proof of Lemma 3 (gap, repaired).** For general `z₀` the paper applies the case `z₀ = 0` to `Λ - z₀`. The constants then depend on `z₀`: the separation of `Λ - z₀` in `|Im z| < 1` is that of `Λ` in a strip at height `Im z₀`, which decreases like `e^{-α|Im z₀|}`. So the dependence of Lemma 4 on `δ` is needed. Lemma 4 is proved here with explicit dependence, `|F(λ)| ≥ c min(δ, |λ|)` and `|F(z)| ≤ K e^{π|Im z|}` with absolute `c`, `K`; the loss is a factor `e^{α|Im z₀|}`, which is allowed. Also `F` is translated instead of `Λ`.
3. **Necessity of (ii), p. 8.** The supremum over all `λ ∈ Λ ∩ ℍ` is not justified: Jensen's formula gives `(Im λ + 1)/Im λ`, not bounded when `Im λ → 0`. It is enough to use `Im λ > 1`. For the closest point the constant is `4`, not `2`, and the term `λ' = λ`, absent in the estimate, has to be added; it is at most `1`. (The supremum over `Λ ∩ ℍ` is finite, but this follows from (ii), at `x = Re λ`, and not from the argument.) Also, Jensen's formula in the half-plane is only an inequality `≤`: a term from the behaviour at `∞` is missing (`f_λ = 1`, `λ = 2i`: the left side is `-2C` and the right side `0`). The inequality is what is used.
4. **Quotation of [OS99, Theorem 1], pp. 2–3.** The distance of [OS99] is `|z - ζ|/(1 + |z - conj ζ|)`. With the printed `|z - ζ|/(1 + |z - ζ|)` the theorem is false: `{2^k i} ∪ {2^k i + 1}` satisfies the three conditions, with density `0`, and is not interpolating for any `B_σ` (`quoted_theorem_printed_false`). The constant `C` is missing in the two-sided Carleson condition.
5. **Sufficiency, p. 8.** The weak separation follows from condition (i), not (ii). The points with `|Im λ| = 1` are in none of `Λ₊`, `Λ₀`, `Λ₋`; take `Λ₀ = Λ ∩ {|Im z| ≤ 1}`. The theorem of [OS99] also needs that `Λ₀` satisfies the Carleson condition (true, not mentioned), and the density must be compared with `σ/π`, not with `σ` (`ℤ` has density `1` and is not interpolating for `B_2`).
6. **Lower bound of the Blaschke product, p. 9.** `|B(z)| ≥ ε e^{-C|Im z|}` on `∂D_λ` is asserted, with a reference to [MOO06]. A proof is in module M10: the points far from `λ` are controlled by (ii), the near ones by (i). Two details of the construction on p. 9: the Blaschke product needs factors of modulus `1` to converge (for `Λ₊ = {n + 2i}` the printed product diverges; only `|B|` is used), and the discs `D_λ` come from condition (i), as on p. 8, not from Lemma 1 (i), which assumes (c).
7. **(b) ⇒ (c) in Theorem A, p. 5.** Baire's theorem needs that the sets `S_n` are closed (Montel's theorem); this is not said. From an interior point of `S_n` one gets a ball centred at `0` because `S_n` is convex and symmetric; `0 ∈ S_n` alone is not enough.
8. **(d) ⇒ (a) in Theorem A, p. 6.** The estimate "similar to the previous one" uses Lemma 1, whose hypothesis is (c). It is available: `F(z)/(F'(λ)(z - λ))` are peak functions, so (d) ⇒ (c) directly.
9. **Theorem 2.** The proof assumes that `Λ₁ ∩ Λ₂ = ∅` (otherwise `d(λ₁, Λ₂) = 0`). Replace `Λ₂` by `Λ₂ ∖ Λ₁`.
10. **Proof of Lemma 4, p. 7.** The final estimate of the product is only from above, and the lower bound of `|F(λ)|` is not derived. The logarithms are comparable with their arguments (`≃`) only in one direction. A two-sided estimate, `|F(z)| ≃ e^{π|Im z|} min(1, |z - p_k|)` with `k` the integer closest to `Re z`, is in the corrected version. One can take `ε_k = 2δ` for all the modified `k`.
11. **Normalizations.** Factor `1/π` of the Poisson kernel (p. 4; on p. 8 the kernel must have it), `1/(2π)` in Jensen's formula in the half-plane, and `Δφ = 2 ∑ Im λ/|x - λ|² dx` for the usual Laplacian (p. 9). No consequence.
12. **Misprints.** `e^{Cα|Im z|}` for `e^{C|Im z|}` (proof of Lemma 1); `F(λ) = v_λ` for `f(λ) = v_λ` (p. 6); `σ_λ` is not defined for `Im λ = 0`; `k ∈ ℤ` for `k ∈ ℤ ∖ {0}` (proof of Lemma 4); `k` for `K` (p. 8); `|g(0)|` for `|g(λ)|` (p. 9); "Interpolaton", "Straightforfard", "Cathegory", "technichal", "is is", "zero ser"; "textbf162" in the reference [OS99].
13. **`Λ ∩ ℝ = ∅` (p. 4)** is not needed in Theorem B: (ii) involves only the points with `|Im λ| > 1`, and (i) makes sense for real `λ`.

## 2. Changes with respect to the paper
The formalized proofs are those of the paper, with the repairs of section 1. In detail:
- **Stability of the interpolation (p. 2)** is deduced from the formula of (d) ⇒ (a), which gives explicit constants, and not from the open mapping theorem.
- **Baire's argument** is done in the whole space `ℓ^∞(Λ)` instead of its unit ball.
- **Lemma 4.** The perturbed product is the one constructed in the formalization of [OS99] for zeros `γ_j + iδ_j`, for the constant weight; it is the product of the paper, translated by `1/2`.
- **Jensen's formulas** are used as inequalities, proved by division by a finite Blaschke product.
- **The function `G`** has canonical factors with real convergence constants, so that `φ + U = N|Im z|` holds exactly, where `U` is the potential of [OS99] of the weight `N/π - ∑ P_λ`. The computation of `Δφ` is replaced by this identity.

## 3. Quoted results that are proved here
[OS99, Theorem 1] (sufficiency, and the necessity of separation and of the Carleson condition) and [OS99, Lemma 3] (multipliers) come from the formalization of that paper (MR1682065), copied in `OrtegaCerdaSeip/` and adapted to this version of Lean (`OrtegaCerdaSeip/VENDORED.md`). [MOO06, Lemma 10] (module M09) and the parts of [MOO06, Theorem 1] and [BrGa95, Lemma 2.2.6] that are used are proved in this project.

## 4. Simplifications (not used in the formalization)
- **Lemma 3 without Lemma 4.** Use `F₁(z) = 1 - e^{iz}` and `F₂(z) = 1 - sin z / z`. Both vanish at `0` and `|F₁(z)| + |F₂(z)| ≥ c min(1, |z|)`, so by stable interpolation there are `G₁, G₂` with `F₁(λ - z₀) G₁(λ) + F₂(λ - z₀) G₂(λ) = 1` on `Λ`, and `f = 1 - ∑ F_j(· - z₀) G_j`. No perturbed sine and no separation are needed.
- **`Λ₀` without [OS99, Theorem 1].** `Λ₀ + 3i ⊂ {Im z > 1}` satisfies (i) and (ii), so it is covered by the case `Λ₊`, and interpolation is invariant under translations. Then [OS99] is used only through its Lemma 3.
- **`Λ₊` with `∂̄`.** Peak functions for `Λ₊` can be obtained directly from Hörmander's theorem with weight `2(N|Im z| + log|B| 1_ℍ)`, without multipliers.

## 5. Not formalized
Facts of the introduction that no proof uses: Favorov's description of the zero sets of `𝓑`, and the remark that subsets of zero sets need not be zero sets; the description of `B_σ` by Fourier–Laplace transforms; the theory of the algebras `A_p`; the necessity of the density condition in [OS99, Theorem 1] (it is proved in the formalization of MR1682065).
