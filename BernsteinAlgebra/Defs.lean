/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

X. Massaneda, J. Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra*, Linear and
complex analysis, Amer. Math. Soc. Transl. (2) **226** (2009), 75–84.  Page numbers are those of the
PDF used for the formalization (pp. 1–10).

This file imports only `Mathlib` and contains the definitions that appear in the main theorems.

Conventions:

* A sequence `Λ` of distinct points is a subset of `ℂ`.  Data on `Λ` are functions `v : ℂ → ℂ`, of
  which only the values on `Λ` matter.
* `Λ` is *discrete* if it has finitely many points in each disc (`IsDiscreteSeq`).
* A sum that may be infinite is `ℝ≥0∞`-valued, so that a divergent sum is never `0`.
-/

open MeasureTheory Metric Set Complex
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace BernsteinAlgebra

/-! ## The Bernstein algebra and the Bernstein spaces (p. 1) -/

/-- `f ∈ 𝓑`, the *Bernstein algebra*: `f` is entire and `log |f(z)| ≤ A + B |Im z|` on `ℂ` for some
`A, B > 0`. -/
def MemB (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, ‖f z‖ ≤ Real.exp (A + B * |z.im|)

/-- `f ∈ B_σ`, the *Bernstein space* of type `σ`: `f` is entire and
`sup_z |f(z)| e^{-σ |Im z|} < ∞`. -/
def MemBernsteinSpace (σ : ℝ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ * Real.exp (-σ * |z.im|) ≤ M

/-! ## Interpolation (p. 2) -/

/-- `v ∈ 𝓑(Λ)`, condition (1): `sup_{λ ∈ Λ} |v_λ| e^{-C |Im λ|} < ∞` for some `C > 0`. -/
def IsAdmissible (Λ : Set ℂ) (v : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ M : ℝ, ∀ w ∈ Λ, ‖v w‖ * Real.exp (-C * |w.im|) ≤ M

/-- `Λ ∈ Int 𝓑`: `Λ` is an *interpolation sequence* for `𝓑`. -/
def IsInterpolation (Λ : Set ℂ) : Prop :=
  ∀ v : ℂ → ℂ, IsAdmissible Λ v → ∃ f : ℂ → ℂ, MemB f ∧ ∀ w ∈ Λ, f w = v w

/-- `Λ ∈ Int_{ℓ^∞} 𝓑`: `Λ` is a *free interpolation* sequence, i.e. the trace of `𝓑` on `Λ` is
ideal: for `f ∈ 𝓑` and `α ∈ ℓ^∞` there is `g ∈ 𝓑` with `g(λ) = α_λ f(λ)`. -/
def IsFreeInterpolation (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemB f → ∀ α : ℂ → ℂ, (∃ M : ℝ, ∀ w ∈ Λ, ‖α w‖ ≤ M) →
    ∃ g : ℂ → ℂ, MemB g ∧ ∀ w ∈ Λ, g w = α w * f w

/-- `Λ` is an interpolation sequence for the space `B_σ` ([OS99]; the paper, p. 2): the data are
those with `sup_λ |v_λ| e^{-σ |Im λ|} < ∞`. -/
def IsBernsteinInterpolating (σ : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ v : ℂ → ℂ, (∃ M : ℝ, ∀ w ∈ Λ, ‖v w‖ * Real.exp (-σ * |w.im|) ≤ M) →
    ∃ f : ℂ → ℂ, MemBernsteinSpace σ f ∧ ∀ w ∈ Λ, f w = v w

/-- The *two-sided Carleson condition* (p. 2): `∑_{λ ∈ D ∩ Λ} |Im λ| ≤ C r(D)` for the discs `D`
centred on the real axis. -/
def IsTwoSidedCarleson (Λ : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ x r : ℝ, 0 < r →
    ∑' w : ↥(Λ ∩ ball (x : ℂ) r), ENNReal.ofReal |(w : ℂ).im| ≤ C * ENNReal.ofReal r

/-- `n_A^+(r)`: the maximal number of points of `Λ` in a rectangle `{t < x < t + r, |y| < A}`
(p. 3). -/
def maxCount (Λ : Set ℂ) (A r : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ, ((Λ ∩ {z : ℂ | t < z.re ∧ z.re < t + r ∧ |z.im| < A}).encard : ℝ≥0∞)

/-- The upper density `D⁺(Λ) = lim_{A → ∞} lim_{r → ∞} n_A^+(r) / r` (p. 3).  The function is
monotone in `A`, so the outer limit is a supremum; the inner one is an upper
limit (for separated sequences the limit exists, because `n_A^+` is subadditive). -/
def upperDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  ⨆ A : ℝ, Filter.limsup (fun r : ℝ ↦ maxCount Λ A r / ENNReal.ofReal r) Filter.atTop

/-! ## The analytic conditions of Theorem A (p. 3) -/

/-- Condition (c) of Theorem A: there are peak functions `f_λ ∈ 𝓑` with `f_λ(λ') = δ_{λλ'}` and
`sup_z |f_λ(z)| e^{-C |Im z|} ≤ A e^{B |Im λ|}`, with `A, B, C > 0` independent of `λ`. -/
def HasPeakFunctions (Λ : Set ℂ) : Prop :=
  ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ w ∈ Λ, ∃ f : ℂ → ℂ, MemB f ∧ f w = 1 ∧
    (∀ w' ∈ Λ, w' ≠ w → f w' = 0) ∧
    ∀ z : ℂ, ‖f z‖ * Real.exp (-C * |z.im|) ≤ A * Real.exp (B * |w.im|)

/-- Condition (d) of Theorem A: some `F ∈ 𝓑` vanishes on `Λ` with
`|F'(λ)| ≥ ε e^{-C |Im λ|}`. -/
def HasGeneratingFunction (Λ : Set ℂ) : Prop :=
  ∃ F : ℂ → ℂ, MemB F ∧ ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ (∀ w ∈ Λ, F w = 0) ∧
    ∀ w ∈ Λ, ε * Real.exp (-C * |w.im|) ≤ ‖deriv F w‖

/-- `Λ` is *weakly separated* (Lemma 1 (i), p. 4): for some `α, ε > 0` the discs
`D(λ, ε e^{-α |Im λ|})`, `λ ∈ Λ`, are pairwise disjoint. -/
def IsWeaklySeparated (Λ : Set ℂ) : Prop :=
  ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧
    Λ.PairwiseDisjoint fun w : ℂ ↦ ball w (ε * Real.exp (-α * |w.im|))

/-! ## The geometric conditions of Theorem B (pp. 1, 3, 4) -/

/-- `Λ` is *discrete*: it has finitely many points in each disc. -/
def IsDiscreteSeq (Λ : Set ℂ) : Prop :=
  ∀ r : ℝ, (Λ ∩ closedBall (0 : ℂ) r).Finite

/-- The counting function `n_Λ(z, t) = #(Λ ∩ closure D(z, t))` (p. 1). -/
def countingFun (Λ : Set ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  ((Λ ∩ closedBall z t).ncard : ℝ)

/-- The integrated counting function (p. 3)
`N_Λ(z, r) = ∫_0^r (n_Λ(z, t) - n_Λ(z, 0)) / t dt + n_Λ(z, 0) log r`. -/
def integratedCountingFun (Λ : Set ℂ) (z : ℂ) (r : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..r, (countingFun Λ z t - countingFun Λ z 0) / t) +
    countingFun Λ z 0 * Real.log r

/-- Condition (i) of Theorem B: `N_Λ(λ, |Im λ| + 1) ≤ C (|Im λ| + 1)` for all `λ ∈ Λ`. -/
def ConditionI (Λ : Set ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ w ∈ Λ, integratedCountingFun Λ w (|w.im| + 1) ≤ C * (|w.im| + 1)

/-- Condition (ii) of Theorem B, the Carleson-type condition:
`sup_{x ∈ ℝ} ∑_{λ ∈ Λ, |Im λ| > 1} |Im λ| / |x - λ|² < ∞`. -/
def ConditionII (Λ : Set ℂ) : Prop :=
  ∃ K : ℝ≥0, ∀ x : ℝ,
    ∑' w : {w : ℂ | w ∈ Λ ∧ 1 < |w.im|}, ENNReal.ofReal (|(w : ℂ).im| / ‖(x : ℂ) - w‖ ^ 2) ≤ K

/-- The example of p. 4: `Λ = {2^k (n + i) : k ∈ ℕ, n ∈ ℤ}`. -/
def dyadicExample : Set ℂ :=
  {w : ℂ | ∃ (k : ℕ) (n : ℤ), w = 2 ^ k * ((n : ℂ) + I)}

end BernsteinAlgebra
