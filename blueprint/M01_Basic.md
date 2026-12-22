# M01 — The algebra `𝓑`: first properties
File `BernsteinAlgebra/Basic.lean`. Depends on: `Defs`. Paper: pp. 1–3.

## Statements
```lean
variable {f g : ℂ → ℂ} {Λ : Set ℂ}

/-- An entire function with `|f(z)| ≤ K e^{c |Im z|}` is in `𝓑`. -/
theorem memB_of_norm_le {K c : ℝ} (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (c * |z.im|)) : MemB f

/-- A function of `𝓑` satisfies `|f(z)| ≤ K e^{c |Im z|}` with `K, c > 0`. -/
theorem MemB.exists_norm_le (hf : MemB f) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (c * |z.im|)

/-- `x e^{-c t} ≤ M` if and only if `x ≤ M e^{c t}`. -/
theorem mul_exp_neg_mul_le_iff {x c t M : ℝ} :
    x * Real.exp (-c * t) ≤ M ↔ x ≤ M * Real.exp (c * t)

/-- If `ε e^{-c t} ≤ x` with `ε > 0`, then `x⁻¹ ≤ ε⁻¹ e^{c t}`. -/
theorem inv_le_inv_mul_exp {x ε c t : ℝ} (hε : 0 < ε) (h : ε * Real.exp (-c * t) ≤ x) :
    x⁻¹ ≤ ε⁻¹ * Real.exp (c * t)

/-- The constants are in `𝓑`. -/
theorem memB_const (c : ℂ) : MemB fun _ ↦ c

/-- `𝓑` is closed under sums. -/
theorem MemB.add (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z + g z

/-- `𝓑` is closed under differences. -/
theorem MemB.sub (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z - g z

/-- `𝓑` is closed under products. -/
theorem MemB.mul (hf : MemB f) (hg : MemB g) : MemB fun z ↦ f z * g z

/-- `𝓑` is closed under `z ↦ -z`. -/
theorem MemB.comp_neg (hf : MemB f) : MemB fun z ↦ f (-z)

/-- `𝓑` is closed under translations. -/
theorem MemB.comp_sub (hf : MemB f) (a : ℂ) : MemB fun z ↦ f (z - a)

/-- `𝓑` is the union of the Bernstein spaces `B_σ`, `σ > 0` (p. 1). -/
theorem memB_iff_exists_memBernsteinSpace :
    MemB f ↔ ∃ σ : ℝ, 0 < σ ∧ MemBernsteinSpace σ f

/-- `𝓑` contains no polynomial that is not constant (p. 3). -/
theorem not_memB_polynomial {p : Polynomial ℂ} (hp : 0 < p.natDegree) :
    ¬ MemB fun z ↦ p.eval z

/-- The difference quotient `(f z - f a) / (z - a)` of an entire function is entire. -/
theorem differentiable_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a)

/-- If `|y - w| ≤ r`, then `|Im y| ≤ |Im w| + r`. -/
theorem abs_im_le_add_of_norm_sub_le {y w : ℂ} {r : ℝ} (h : ‖y - w‖ ≤ r) :
    |y.im| ≤ |w.im| + r

/-- The entire function `sin ζ / ζ`, with the value `1` at `0`. -/
def csinc (ζ : ℂ) : ℂ :=
  dslope Complex.sin 0 ζ

/-- The value of `sin ζ / ζ` at `0` is `1`. -/
theorem csinc_zero : csinc 0 = 1

/-- The function `sin ζ / ζ` is entire. -/
theorem differentiable_csinc : Differentiable ℂ csinc

/-- `|sin ζ / ζ|³ ≤ 2 e^{3 |Im ζ|} / (1 + |ζ|³)`. -/
theorem norm_csinc_pow_three_le (ζ : ℂ) :
    ‖csinc ζ‖ ^ 3 ≤ 2 * Real.exp (3 * |ζ.im|) / (1 + ‖ζ‖ ^ 3)

/-- Since `𝓑` is an algebra with unit, `Λ` is a free interpolation sequence if and only if every
bounded sequence is the trace of a function of `𝓑` (p. 2). -/
theorem isFreeInterpolation_iff :
    IsFreeInterpolation Λ ↔ ∀ α : ℂ → ℂ, (∃ M : ℝ, ∀ w ∈ Λ, ‖α w‖ ≤ M) →
      ∃ f : ℂ → ℂ, MemB f ∧ ∀ w ∈ Λ, f w = α w

/-- (a) implies (b) in Theorem A. -/
theorem IsInterpolation.isFreeInterpolation (h : IsInterpolation Λ) : IsFreeInterpolation Λ

/-- A subset of an interpolation sequence is an interpolation sequence. -/
theorem IsInterpolation.mono {Λ' : Set ℂ} (h : IsInterpolation Λ) (hΛ : Λ' ⊆ Λ) :
    IsInterpolation Λ'

/-- The restriction to `Λ` maps `𝓑` into the space of admissible values (p. 2). -/
theorem MemB.isAdmissible (hf : MemB f) (Λ : Set ℂ) : IsAdmissible Λ f

/-- Interpolation is invariant under translations (p. 6). -/
theorem IsInterpolation.image_add (h : IsInterpolation Λ) (a : ℂ) :
    IsInterpolation ((fun w ↦ w + a) '' Λ)

/-- The symmetry `z ↦ -z`, which exchanges the two half-planes. -/
theorem IsInterpolation.neg (h : IsInterpolation Λ) : IsInterpolation (-Λ)
```

## Proofs
**`memB_of_norm_le`.** We may enlarge `K` to `max K 1` and `c` to `max c 1`. Take `A = log (max K 1) + 1 > 0`, `B = max c 1`.

**`MemB.exists_norm_le`.** `K = e^A`, `c = B`.

**Algebra.** With `|f| ≤ K e^{c|Im z|}` and `|g| ≤ K' e^{c'|Im z|}`: `f ± g` has the bound `(K + K') e^{max(c,c')|Im z|}`, `fg` has `KK' e^{(c+c')|Im z|}`; for `f(-z)` the bound does not change; for
`f(z - a)` use `|Im (z - a)| ≤ |Im z| + |Im a|`, so the constant is `K e^{c|Im a|}`.

**`memB_iff_exists_memBernsteinSpace`.** The two bounds are the same with `σ = c` (multiply by `e^{-σ|Im z|}`).

**`not_memB_polynomial`.** On `ℝ` a function of `𝓑` is bounded, and `|p(x)| → ∞` as `x → +∞` if `deg p > 0` (`Polynomial.tendsto_norm_atTop`).

**`norm_sin_le_exp`.** `|sin ζ| = |e^{iζ} - e^{-iζ}|/2 ≤ (e^{-Im ζ} + e^{Im ζ})/2 ≤ e^{|Im ζ|}`.

**`norm_csinc_pow_three_le`.** First `|csinc ζ| ≤ e^{|Im ζ|}` for all `ζ`: for `ζ ≠ 0`, `sin ζ = ζ ∫_0^1 cos(tζ) dt` and `|cos(tζ)| ≤ e^{t|Im ζ|} ≤ e^{|Im ζ|}` (or the mean value inequality for `sin` on the segment
`[0, ζ]`, which stays in `{|Im| ≤ |Im ζ|}`; there `|sin'| = |cos| ≤ e^{|Im ζ|}`). Second, `|ζ| |csinc ζ| = |sin ζ| ≤ e^{|Im ζ|}`. If `|ζ| ≤ 1` use the first bound and `1 + |ζ|³ ≤ 2`; if `|ζ| ≥ 1` use the second one and
`1/|ζ|³ ≤ 2/(1 + |ζ|³)`.

**`isFreeInterpolation_iff`.** (⇒) take `f = 1 ∈ 𝓑`. (⇐) given `f ∈ 𝓑` and `α` bounded on `Λ`, take `h ∈ 𝓑` with `h = α` on `Λ`; then `g = h f`.

**`IsInterpolation.isFreeInterpolation`.** Bounded data satisfy (1) with `C = 1`, because `e^{-|Im λ|} ≤ 1`; then the previous lemma.

**`MemB.isAdmissible`.** (1) holds with `C = B`, `M = e^A`. **`image_add`.** Data `v` on `Λ + a` give data `v(· + a)` on `Λ`, with `M e^{C|Im a|}`; translate the solution.

**`IsInterpolation.mono`.** Extend the data on `Λ'` by `0` to `Λ`. **`neg`.** Data `v` on `-Λ` give data `v(-·)` on `Λ`; compose the solution with `z ↦ -z`.

## Implementation notes

* SIMPLIFICATION (deviation from the written proof): `norm_csinc_pow_three_le` uses the same two
  bounds but no case distinction between `|ζ| ≤ 1` and `|ζ| ≥ 1`: it adds the bounds for
  `|sin ζ / ζ|³` and `|sin ζ|³`, each at most `e^{3 |Im ζ|}`.
* `norm_sin_le_exp` is not declared: Tau Ceti has `Complex.norm_sin_le_exp_abs_im` and
  `Complex.norm_cos_le_exp_abs_im`.
* The bounds for `f + g` use the exponent `c + c'`, not `max c c'`.
* Four helpers used by several modules are stated here: `mul_exp_neg_mul_le_iff`
  (`x e^{-ct} ≤ M ↔ x ≤ M e^{ct}`), `inv_le_inv_mul_exp`, `differentiable_dslope` and
  `abs_im_le_add_of_norm_sub_le`.
