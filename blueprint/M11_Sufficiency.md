# M11 — Theorem B
File `BernsteinAlgebra/Sufficiency.lean`. Depends on: M02, M03, M05, M06, M07, M08, M09, M10. Paper: pp. 8–9, §3.2.

## Statements
```lean
variable {Λ : Set ℂ}

/-- The minimum principle, as it is used on p. 9: if `F` has a simple zero at `a`, no other zero in
the closed disc `D(a, δ)`, and `|F| ≥ m δ` on its boundary, then `|F'(a)| ≥ m`. -/
theorem le_norm_deriv_of_le_on_sphere {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a : ℂ} {δ m : ℝ}
    (hδ : 0 < δ) (ha : F a = 0) (ha' : deriv F a ≠ 0)
    (h0 : ∀ z ∈ closedBall a δ, F z = 0 → z = a) (hm : ∀ z ∈ sphere a δ, m * δ ≤ ‖F z‖) :
    m ≤ ‖deriv F a‖

/-- The sequence `Λ₊` is an interpolation sequence (p. 9). -/
theorem isInterpolation_of_one_lt_im (h : IsDiscreteSeq Λ) (hup : ∀ w ∈ Λ, 1 < w.im)
    (hi : ConditionI Λ) (hii : ConditionII Λ) : IsInterpolation Λ

/-- The sequence `Λ₀` has finite upper density (p. 8). -/
theorem upperDensity_ne_top_of_abs_im_le_one (h : IsDiscreteSeq Λ)
    (hs : ∀ w ∈ Λ, |w.im| ≤ 1) (hi : ConditionI Λ) : upperDensity Λ ≠ ⊤

/-- The sequence `Λ₀` is interpolating for `B_σ` if `σ / π` is greater than its density (p. 8;
the paper compares the density with `σ`). -/
theorem isBernsteinInterpolating_of_abs_im_le_one (h : IsDiscreteSeq Λ)
    (hs : ∀ w ∈ Λ, |w.im| ≤ 1) (hi : ConditionI Λ) {σ : ℝ} (hσ : 0 < σ)
    (hd : upperDensity Λ < ENNReal.ofReal (σ / Real.pi)) : IsBernsteinInterpolating σ Λ

/-- The sequence `Λ₀` is an interpolation sequence, by Theorem 1 of [OS99] (p. 8). -/
theorem isInterpolation_of_abs_im_le_one (h : IsDiscreteSeq Λ) (hs : ∀ w ∈ Λ, |w.im| ≤ 1)
    (hi : ConditionI Λ) : IsInterpolation Λ

/-- **Theorem B** (p. 4).  A discrete sequence `Λ` is an interpolation sequence for `𝓑` if and only
if it satisfies conditions (i) and (ii).  The assumption `Λ ∩ ℝ = ∅` of the paper is not
needed.  Discreteness cannot be omitted: for `Λ = {1/n}` both conditions hold with the
conventions of Lean for integrals that diverge. -/
theorem theoremB (h : IsDiscreteSeq Λ) :
    IsInterpolation Λ ↔ ConditionI Λ ∧ ConditionII Λ
```

## Proofs
**`le_norm_deriv_of_le_on_sphere`.** `g = dslope F a` is entire, `g(a) = F'(a) ≠ 0`, `g(z) = F(z)/(z - a) ≠ 0` for the other `z` of the closed disc. `|g| ≥ m` on the circle. If `m ≤ 0` it is trivial; otherwise the maximum principle for `1/g`
(`Complex.norm_le_of_forall_mem_frontier_norm_le`, on `ball a δ`) gives `|g(a)| ≥ m`. (On p. 9 "`|F'(λ)| = |g(0)|`" is `|g(λ)|`.)

**`isInterpolation_of_one_lt_im`.** By Theorem A it is enough to prove (d). Let `F, N, c` be as in `exists_upper_generating` (`Λ` is countable), `K` as in `exists_norm_blaschkeProd_ge`. By `ConditionI.isWeaklySeparated`, `|a - w| ≥ c₀ e^{-α Im a}` for `w ≠ a`.
Let `δ_a = ½ min(1, c₀) e^{-α Im a} ≤ 1/2`. For `|z - a| ≤ δ_a` and `w ≠ a`: `δ_a ≤ ½|a - w|`, so `|z - w| ≥ ½|a - w|`; and `Im z ≥ 1/2`. So `F` has in the closed disc only the zero `a` (another zero would be a `w ∈ Λ` with `|z - w| = 0`), and on the circle
`|F(z)| ≥ c e^{N Im z} |z - a| e^{-K Im a} ≥ c e^{-K Im a} δ_a`. The minimum principle gives `|F'(a)| ≥ c e^{-K Im a}`. This is (d).

**`upperDensity_ne_top…`, `isBernsteinInterpolating…`, `isInterpolation_of_abs_im_le_one`.** Condition (i): `N(λ, |Im λ| + 1) ≤ 2C`, so (as in M06) `|λ - λ'| ≥ δ := e^{-2C}` for `λ ≠ λ'`. The hypotheses of [OS99, Theorem 1]:
* *separated*: `|λ - conj λ'| ≤ |λ - λ'| + 2`, so `sigmaDist ≥ t/(3 + t)` with `t = |λ - λ'| ≥ δ`; it is `≥ δ/(3 + δ)`;
* *Carleson*: `#(Λ ∩ D(x, r)) ≤ (2r/δ + 1)²` (`OCS.encard_inter_ball_le`). If `r ≤ 1`: `∑ |Im λ| ≤ r (2/δ + 1)²`. If `r > 1`: the points lie in the rectangle `|Re z - x| < r`, `|Im z| ≤ 1`, so there are at most `C_δ r` of them
  (`OCS.encard_inter_rect_le`), each with `|Im λ| ≤ 1`;
* *density*: a rectangle of length `ℓ ≥ 1` contains at most `C_δ ℓ` points, for every height `A`, because `|Im λ| ≤ 1`. So `D⁺(Λ) ≤ C_δ < ∞`; take `τ > π C_δ`.
So `Λ` is interpolating for `B_τ` (`OCS.theorem1_sufficiency`). Data with (1) are bounded on `Λ`: `|v_λ| ≤ M e^{C|Im λ|} ≤ M e^C`; so they are data for `B_τ`, and `B_τ ⊆ 𝓑`.
The paper writes `Λ₀ = Λ ∩ {|Im z| < 1}` and loses the points with `|Im λ| = 1`; here `|Im z| ≤ 1`.

**`theoremB`.** (⇒) Theorem A and M07. (⇐) `Λ₊, Λ₀, Λ₋` satisfy (i) and (ii) (`mono`). `Λ₊` and `Λ₀` are interpolating by the two lemmas; `-Λ₋ ⊆ {Im z > 1}` satisfies the conditions too (`neg`), so it is interpolating, and so is `Λ₋`
(`IsInterpolation.neg`). `Λ` is weakly separated (`ConditionI.isWeaklySeparated`), so Theorem 2, applied twice, gives the result.

## Implementation notes
* Uniform separation of the sequence in the strip (private `exists_separation`) is not proved again from condition (i): it follows from
  `ConditionI.isWeaklySeparated` (M06), since `|Im a| ≤ 1`. So `δ = c e^{-α}`, not `e^{-2C}`.
