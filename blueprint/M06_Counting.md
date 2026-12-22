# M06 — The counting functions and condition (i)
File `BernsteinAlgebra/Counting.lean`. Depends on: M02. Paper: pp. 3, 4, 8.

## Statements
```lean
variable {Λ : Set ℂ}

/-- `N_Λ(λ, r) = ∑_{λ' ∈ Λ, 0 < |λ - λ'| ≤ r} log (r / |λ - λ'|) + log r` for `λ ∈ Λ`. -/
theorem integratedCountingFun_eq_sum (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ) {r : ℝ}
    (hr : 0 < r) :
    integratedCountingFun Λ a r =
      ∑ w ∈ (h.finite_inter_closedBall a r).toFinset.erase a, Real.log (r / ‖a - w‖) +
        Real.log r

/-- For `r ≥ 1` a finite part of the sum is at most `N_Λ(λ, r)`. -/
theorem sum_log_le_integratedCountingFun (h : IsDiscreteSeq Λ) {a : ℂ} (ha : a ∈ Λ) {r : ℝ}
    (hr : 1 ≤ r) {s : Finset ℂ} (hs : ∀ w ∈ s, w ∈ Λ ∧ w ≠ a ∧ ‖a - w‖ ≤ r) :
    ∑ w ∈ s, Real.log (r / ‖a - w‖) ≤ integratedCountingFun Λ a r

/-- Condition (i) implies the weak separation (p. 8). -/
theorem ConditionI.isWeaklySeparated (h : IsDiscreteSeq Λ) (hi : ConditionI Λ) :
    IsWeaklySeparated Λ

/-- Condition (i) passes to subsets of a discrete sequence. -/
theorem ConditionI.mono {Λ' : Set ℂ} (h : IsDiscreteSeq Λ) (hi : ConditionI Λ) (hΛ : Λ' ⊆ Λ) :
    ConditionI Λ'

/-- Condition (ii) passes to subsets. -/
theorem ConditionII.mono {Λ' : Set ℂ} (hii : ConditionII Λ) (hΛ : Λ' ⊆ Λ) : ConditionII Λ'

/-- If `Λ` is discrete, then so is `-Λ`. -/
theorem IsDiscreteSeq.neg (h : IsDiscreteSeq Λ) : IsDiscreteSeq (-Λ)

/-- Condition (i) is invariant under `z ↦ -z`. -/
theorem ConditionI.neg (hi : ConditionI Λ) : ConditionI (-Λ)

/-- Condition (ii) is invariant under `z ↦ -z`. -/
theorem ConditionII.neg (hii : ConditionII Λ) : ConditionII (-Λ)
```

## Proofs
**`integratedCountingFun_eq_sum`.** Let `S = Λ ∩ closedBall a r`, finite. `closedBall a 0 = {a}`, so `n(a, 0) = 1`. For `0 ≤ t ≤ r`, `n(a, t) - 1 = ∑_{w ∈ S∖{a}} 1_{|a - w| ≤ t}`. For `0 < ρ ≤ r`, `∫_0^r 1_{ρ ≤ t} dt/t = log(r/ρ)`
(`integral_inv_of_pos` on `[ρ, r]`; the integrand is `0` on `[0, ρ)`). Sum over `w` (finite sum of interval integrable functions).

**`sum_log_le_integratedCountingFun`.** The set `s` is contained in the index set, all the terms `log(r/|a - w|)` are `≥ 0`, and `log r ≥ 0`.

**`ConditionI.isWeaklySeparated`.** Let `λ ≠ λ'` in `Λ`, `|λ - λ'| ≤ 1`, `r = |Im λ| + 1`. The previous lemma with `s = {λ'}`: `log(1/|λ - λ'|) ≤ log(r/|λ - λ'|) ≤ N(λ, r) ≤ C(|Im λ| + 1)`. So `|λ - λ'| ≥ e^{-C} e^{-C|Im λ|}`, and
`isWeaklySeparated_iff` applies with `α = C`, `c = e^{-C} ≤ 1`. (The paper says "Condition (ii) implies the weak separation"; it is condition (i).)

**`mono`.** For (i): with `integratedCountingFun_eq_sum` for `Λ'` and `sum_log…` one gets `N_{Λ'}(λ, r) ≤ N_Λ(λ, r)` for `r ≥ 1` (subset of the sum, `log r` in both). For (ii): the sum over a smaller set (`ENNReal.tsum_mono_subtype` or
`tsum_comp_le_tsum_of_injective`).

**`neg`.** `z ↦ -z` maps `Λ ∩ closedBall z t` onto `(-Λ) ∩ closedBall (-z) t`, so the counting functions agree. For (ii) the sum at `x` for `-Λ` is the sum at `-x` for `Λ` (`Equiv.tsum_eq`).

## Implementation notes
* `finite_inter_closedBall`, `countable`, `mono` of `IsDiscreteSeq` live in `WeakSeparation.lean` (M02).
* `integratedCountingFun_eq_sum`: the integrand of a point at distance `ρ` is written as the indicator of `[ρ, r]`
  times `t⁻¹`, so that no splitting of the integral is needed.
* On p. 8 the paper says that condition (ii) implies the weak separation; it is condition (i).
* `sum_log_le_integratedCountingFun` and `ConditionI.mono` both follow from the private
  `sum_log_add_log_le_integratedCountingFun` (`∑_{s} log (r / |a - w|) + log r ≤ N_Λ(a, r)` for
  every `r > 0`).
