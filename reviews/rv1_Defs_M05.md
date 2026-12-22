# Referee report rv1: Defs, M01–M05

Source: `literature/2009AMS.pdf`, read in full. State reviewed: `376cf9c`, which contains the uniform constant in the vendored files; Defs, M01–M05 and the places of NOTEBOOK and `fixed/` cited below are the same in `788dbd1`. **No blocker. Every Lean statement of Defs and M01–M05 is true as written, faithful (Lemma 3 (ii) in corrected form), and provable by the written proof.**

| Module | Verdict |
|---|---|
| Defs | accept |
| M01 Basic | accept; add one lemma (finding 6) |
| M02 WeakSeparation | accept; move three lemmas from M06 to M02 (finding 3) |
| M03 TheoremA | accept |
| M04 SineType | accept; both theorems are proved in `scratch/rv1_x.lean` |
| M05 Union | accept; the sign claim about Lemma 3 needs its own theorem and new wording (finding 1) |

## What was checked, and how
**By Lean** (`scratch/rv1_x.lean`, compiles with `scripts/lbuild --file`, no `sorry` in the file):
* standard axioms only: `multBary_one` (`multBary 1 j = j + 1/2`), `exists_perturbed_sine`, `lemma4` (statements copied from `SineType.lean`), `sign_bound`, `admissible`;
* relying on statements of the project that are still `sorry`: `lemma3_printed_sign_false`, `lemma3_two_constants`, `lemma4_printed`, `translate`.

**By hand**: everything else, that is, the proofs of M01, M02, M03 and M05 against their statements. The proofs of M03 and M05 were not run in Lean.

**The points of the brief**
* *Uniform constant.* True. In `HAPerturb.lean` `K` depends only on `a, b, M`, with `M ≥ 4b²/a`. In `HA.lean` `K = KF + Ke + ⅛∑γ_j⁻²`, and `KF` concerns only `multF`, without `δ`. The statements vendored at first hid this; those of `376cf9c` show it, and M04 follows from them.
* *`exists_perturbed_sine`, `lemma4`.* `c, K` come before `η`, `Λ`, `δ`. The choice `η = 2δ` works in all the cases (`≥ δ`, `≥ 7δ`, `≥ 1 - 2δ`). `Λ` may be empty or not discrete.
* *`lemma3`.* `B, C` come before `z₀`; `f` comes before `d`, which is right because `f` is built for `D = min(1, dist)`. `min(δ, D) ≥ δD` as both are `≤ 1`. The exponents are `π + σ ≤ C` in `|Im z|` and `π + α ≤ C` in `|Im z₀|`. For `Λ = ∅`, `f = 1`. `infDist` is not used, so there is no junk value.
* *`lemma3_printed_false`.* True, and not by a junk value (`Λ = {0}` is not empty). At `z = z₀ = n` it says `1 ≤ B/n`.
* *M03, constants.* (c) ⇒ (d): `-(M-3) + 2B + 1 = -(M-2B-4) = -C₁`, and `M + 3 + 2C + 1 = M + 2C + 4`. (d) ⇒ (a): `C - (M₀-3) + C' = -C₁`. `M, M₀ ≥ 0`, as `norm_decayFactor_le` needs (it is false for `M < 0`).
* *Baire.* Correct also for `Λ` empty or uncountable. The closedness (Montel along an ultrafilter) and the subtraction of `v₀` are right; the bound `4n/r` is right.
* *Non-discrete `Λ`.* Theorem A holds for every set: each of (a)–(d) forces weak separation, hence discreteness.
* *`K ≤ 0`, `c ≤ 0`.* Harmless in `memB_of_norm_le`; `K ≥ 0` follows from `h` in `norm_dslope_le`; `0 ≤ c` is needed there.
* *`tsum` in `ℝ≥0∞`.* No junk value. In `ConditionII`, `|Im w| > 1` excludes `x = w`. `ncard` is `0` on infinite sets, but `theoremB` assumes `IsDiscreteSeq`.

## Findings

**1. M05 / NOTEBOOK 1 / errata 1: the sign of the exponent — major (a claim that is not proved, and a wrong "must be").**
`lemma3_printed_false` refutes only `d` against `min(1, d)`. Its `z₀` are real, so it says nothing about the sign, while the notebook and `CHANGES.md` (14) give the sign as an error too. The facts are:
* with **two** constants a negative exponent is true: for every `C₂ > 0` there are `B, C₁` with `sup |f| e^{-C₁|Im z|} ≤ B e^{-C₂|Im z₀|}/min(1, d)` (multiply the `f` of `lemma3` by `e^{±i(C + C₂)(z - z₀)}`; Lean: `lemma3_two_constants`). So "the bound must be `B e^{C|Im z₀|}/…`" is not right;
* with the **same** `C` on both sides, as printed, it is false, also with `min(1, d)`. Take `Λ = {2^k i}` and `z₀ = 2^k i + 1`, so `d(z₀, Λ) = 1`. On `D(2^k i, 2^k)` the function `f(z) e^{iC(z - 2^k i)}` is bounded by `B`, vanishes at the centre, and has modulus `1` at `z₀`. Schwarz's lemma gives `2^k ≤ B`.

So the defect of the exponent is only the shared constant. The statement of the paper has three constants `A, B, C` and never uses `A`, and the proof of Theorem 2 uses `e^{-A|Im z|}` on the left and `e^{C|Im λ₁|}` on the right. The natural repair in `fixed/` is `sup |f| e^{-A|Im z|} ≤ B e^{C|Im z₀|}/min(1, d(z₀, Λ))`.

*Fix.* Add to `Example.lean` (it needs `isInterpolation_dyadicExample.mono`; the proof in the scratch file is complete, with `sign_bound`, modulo `isInterpolation_dyadicExample`):
```lean
/-- The printed exponent in Lemma 3 (ii) is false also with `min (1, d(z₀, Λ))`: take
`Λ = {2^k i}` and `z₀ = 2^k i + 1`. -/
theorem lemma3_printed_sign_false :
    ∃ Λ : Set ℂ, IsInterpolation Λ ∧ ¬ ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ z₀ : ℂ, z₀ ∉ Λ →
      ∃ f : ℂ → ℂ, MemB f ∧ f z₀ = 1 ∧ (∀ w ∈ Λ, f w = 0) ∧
        ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤
          B * Real.exp (-C * |z₀.im|) / min 1 (infDist z₀ Λ)
```
In the docstring of `lemma3_printed_false` add: "This concerns the factor `d(z₀, Λ)`; for the exponent see `lemma3_printed_sign_false`." In NOTEBOOK 1 write: "false for two reasons: `d` must be `min(1, d)` (`Λ = {0}`), and the same `C` cannot be in both exponents (`Λ = {2^k i}`); a negative exponent is possible with another constant." If the theorem is not added, the notebook must say that the sign claim is not formalized.

**2. NOTEBOOK / `fixed/`: errors of the paper that are not listed — major for the first one (it is still in the corrected TeX), minor for the others.**
* **p. 7, first display of the proof of Lemma 4** (`fixed/bernstein_algebra_fixed.tex`, l. 556–562). Both lines are wrong. In the first one `log|k/p_k|` is added to `log|(1 - z/p_k)/(1 - z/k)|`, which already contains it. In the second one the sign of the last sum is wrong, since `log|k/p_k| = -log|1 + iε_k/k|`. The two lines are not equal to each other either (checked numerically). Correct:
  `∑ log|(1 - z/p_k)/(1 - z/k)| = ∑ (log|(z - p_k)/(z - k)| + log|k/p_k|) = ∑ log|1 - iε_k/(z - k)| - ∑ log|1 + iε_k/k|`.
  No consequence: only the boundedness of the last sum is used.
* p. 7, "(b) `|p_k - λ| ≥ δ` for all `λ ∈ Λ`": for `|Im λ| ≥ 1` this needs `δ` small (for example `6δ ≤ 1`), which is not said. `δ ≤ 1/20` in the corrected version repairs it; list it.
* p. 7, "the zeros … are at a distance of `Λ` no smaller than `δ`": false for the zero `0`, which is not moved. Corrected in `fixed/` (23), but item 10 of the notebook does not say it.
* p. 3, "`𝓑` does not contain polynomials": it contains the constants. Write "non-constant polynomials" (`not_memB_polynomial` is right). Not corrected in `fixed/` (l. 235).
* p. 6, Lemma 3: the constant `A` is never used. Not corrected in `fixed/` (l. 474); see finding 1.

**3. M02/M05, lemmas that are in M06 — minor, but do it before the freeze (interface).**
`lemma1_ii` uses "`Λ` is countable because it is discrete" and `lemma3` uses "`Λ` is closed (discrete)". The lemmas `IsDiscreteSeq.countable` and `IsDiscreteSeq.finite_inter_closedBall` are in `Counting.lean`, which imports M02 and is not imported by M05.
*Fix:* move `IsDiscreteSeq.finite_inter_closedBall`, `IsDiscreteSeq.countable`, `IsDiscreteSeq.mono` to `WeakSeparation.lean`, before `isWeaklySeparated_iff`, and add there `theorem IsDiscreteSeq.isClosed (h : IsDiscreteSeq Λ) : IsClosed Λ`. (For `lemma1_ii` alone, `Set.PairwiseDisjoint.countable_of_isOpen` applied to the discs is enough.)

**4. M05, Lemma 4 as printed — minor (faithfulness).** The paper states Lemma 4 for `Λ ∈ Int 𝓑`; `lemma4` has the separation in the strip as hypothesis. *Fix:* add to `Union.lean` (proof in the scratch file, `lemma4_printed`, modulo the statements of M01–M03 that it uses):
```lean
/-- **Lemma 4** (p. 6) as printed, for all small `δ`; here `ε` may depend on `Λ` and `δ`. -/
theorem IsInterpolation.exists_lemma4 (h : IsInterpolation Λ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ F : ℂ → ℂ, MemB F ∧ F 0 = 0 ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ w ∈ Λ, δ ≤ ‖w‖ → ε ≤ ‖F w‖) ∧
        ∀ w ∈ Λ, ‖w‖ < δ → ε * ‖w‖ ≤ ‖F w‖
```

**5. M05, "`Λ - z₀ ∈ Int 𝓑`" (p. 6) — minor (completeness).** The claim has no statement, and NOTEBOOK §4 uses the invariance under translations. *Fix:* add to `Basic.lean` (proof: `translate`):
```lean
theorem IsInterpolation.image_add (h : IsInterpolation Λ) (a : ℂ) :
    IsInterpolation ((fun w ↦ w + a) '' Λ)
```

**6. M01, "`R_Λ : 𝓑 → 𝓑(Λ)`" (p. 2) — minor (completeness).** That the restriction maps `𝓑` into `𝓑(Λ)` has no statement. *Fix:* add to `Basic.lean` (proof: `admissible`): `theorem MemB.isAdmissible (hf : MemB f) (Λ : Set ℂ) : IsAdmissible Λ f`.

**7. Defs, `upperDensity` — minor (docstring).** The paper writes `lim_{r → ∞}`; the docstring says "the inner one is an upper limit" without a reason. *Fix:* "for separated `Λ` the limit exists (subadditivity up to a bounded term); we use the upper limit".

**8. M04 — minor.** `variable {Λ : Set ℂ}` in `SineType.lean` is not used (`lemma4` binds its own `Λ`): delete it. `perturbedGammaC_eq_range` is `private` in `HA.lean`; the scratch file proves it again in two lines (`gammaRange`). Step 5 of the blueprint is simpler with closed sets: both inequalities, with `min(1, infDist z Γ̃)` in place of `d`, define closed sets that contain the complement of a countable set, which is dense. The proofs of the scratch file can be copied into `SineType.lean`.

## Completeness, pp. 1–7
Claims of the introduction without a statement: Favorov's theorem and the remark on subsets of zero sets, the Fourier–Laplace description of `B_σ`, the algebras `A_p`, the necessity of the density condition in [OS99]. NOTEBOOK §5 says so, and no proof uses them. The others are stated, except those of findings 4, 5 and 6.
The other items of `scratch/errata.md` about pp. 1–7 are correct. The two functions of NOTEBOOK §4 (`1 - e^{iz}`, `1 - sin z/z`) do satisfy `|F₁| + |F₂| ≥ c min(1, |z|)`: the zeros of `F₁` are `2πk`, and `F₂(2πk) = 1` for `k ≠ 0`.
