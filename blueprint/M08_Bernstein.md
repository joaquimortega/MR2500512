# M08 — The Bernstein spaces and the theorem of [OS99]
File `BernsteinAlgebra/Bernstein.lean`. Depends on: M01; vendored `OrtegaCerdaSeip` (`theorem1_sufficiency`, `theorem1_necessity_separated_carleson`, Phragmén–Lindelöf). Paper: pp. 1–3.

## Statements
```lean
variable {Λ : Set ℂ} {f : ℂ → ℂ} {σ : ℝ}

/-- The two descriptions of `B_σ`: `sup |f| e^{-σ |Im z|} < ∞`, and exponential type at most `σ`
with `f` bounded on `ℝ`. -/
theorem memBernsteinSpace_iff (hσ : 0 ≤ σ) : MemBernsteinSpace σ f ↔ OCS.MemBernstein σ f

/-- Interpolation for `B_σ` in the sense of this paper and in the sense of [OS99] are the same. -/
theorem isBernsteinInterpolating_iff (hσ : 0 ≤ σ) :
    IsBernsteinInterpolating σ Λ ↔ OCS.IsInterpolating σ Λ

/-- The two-sided Carleson condition of this paper is that of [OS99]. -/
theorem isTwoSidedCarleson_iff : IsTwoSidedCarleson Λ ↔ OCS.IsTwoSidedCarlesonSeq Λ

/-- The upper density `D⁺(Λ)` of this paper is that of [OS99]. -/
theorem upperDensity_eq : upperDensity Λ = OCS.upperDensity Λ

/-- `𝓑` is the space of the entire functions of exponential type that are bounded on the real line
(p. 1). -/
theorem memB_iff_exponentialType :
    MemB f ↔ Differentiable ℂ f ∧ (∃ K τ : ℝ, ∀ z : ℂ, ‖f z‖ ≤ K * Real.exp (τ * ‖z‖)) ∧
      ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M

/-- The statement quoted on pp. 2–3 is false with the distance `ρ(z, ζ) = |z - ζ| / (1 + |z - ζ|)`
printed there: there is a sequence that is `ρ`-separated, satisfies the two-sided Carleson
condition, has upper density `0`, and is not interpolating for any `B_σ` (the points `2^k i`,
`2^k i + 1`). -/
theorem quoted_theorem_printed_false :
    ∃ Λ : Set ℂ, (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ ‖a - b‖ / (1 + ‖a - b‖)) ∧
      IsTwoSidedCarleson Λ ∧ upperDensity Λ = 0 ∧
      ∀ σ : ℝ, 0 < σ → ¬ IsBernsteinInterpolating σ Λ
```

## Proofs
**`memBernsteinSpace_iff`.** (⇒) `|f(z)| ≤ M e^{σ|Im z|}`: `OCS.memBernstein_of_norm_le`. (⇐) `OCS.MemBernstein.norm_le` (Phragmén–Lindelöf).
**`isBernsteinInterpolating_iff`.** The two definitions differ only in the space.

**`isTwoSidedCarleson_iff`, `upperDensity_eq`.** The definitions of `Defs.lean` are copies of those of [OS99] (`Iff.rfl`, `rfl` after unfolding `OCS.rect`, `OCS.nPlus`).

**`memB_iff_exponentialType`.** (⇒) `|f(z)| ≤ K e^{c|Im z|} ≤ K e^{c|z|}`, and `|f(x)| ≤ K` on `ℝ`. (⇐) We may take `τ ≥ 0`, `K ≥ 0`. `OCS.IsExpTypeLE.of_bound` gives `OCS.MemBernstein τ f`, and `OCS.MemBernstein.norm_le` (Phragmén–Lindelöf)
gives `|f(z)| ≤ M e^{τ|Im z|}`.

**`quoted_theorem_printed_false`.** `Λ = {2^k i : k ∈ ℕ} ∪ {2^k i + 1 : k ∈ ℕ}`.
* Two different points are at distance `≥ 1`, and `t/(1 + t)` is increasing, so `δ = 1/2` works.
* Carleson: a point of `Λ` in `D(x, r)` has `|Im λ| < r`; there are at most two points for each `k`, so `∑ |Im λ| ≤ 2 ∑_{2^k < r} 2^k ≤ 4r`.
* Density: `{|Im z| < A}` contains finitely many points of `Λ`, say `N_A`; `nPlus Λ A r ≤ N_A` and `N_A/r → 0`. So the `limsup` is `0` for each `A`, and so is the supremum.
* If `Λ` were interpolating for `B_σ`, then `OCS.IsSeparated Λ` by `OCS.theorem1_necessity_separated_carleson`: `sigmaDist(2^k i, 2^k i + 1) = 1/(1 + |2^{k+1} i - 1|) → 0`. Contradiction.
In [OS99] the distance is `|z - ζ|/(1 + |z - conj ζ|)` (`OCS.sigmaDist`).

## Implementation notes
The written proofs are followed.
