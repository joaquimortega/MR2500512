# Quality pass (Tau Ceti filters)

Final pass (22 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: two agents on disjoint groups of modules, and a last pass over the whole project. The vendored files `OrtegaCerdaSeip/` were not part of it.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `BernsteinAlgebra/` and `OrtegaCerdaSeip/`.
* The 21 main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The two libraries build without warnings with the Mathlib standard linter set.
* `#lint in BernsteinAlgebra` (14 linters): 0 errors in 174 declarations, plus 99 automatically generated ones.
* No line is longer than 100 characters; the longest declaration has 66 lines.
* `scripts/check_binders.py BernsteinAlgebra`: 0 numerals or variables of doubtful type.
* The statements quoted in `blueprint/Mxx_*.md` are those of the code.
* `lake comparator` accepts the 21 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Bounds of `sin` and `cos` in the plane (Tau Ceti), finiteness of separated sets in balls (AnalysisToolkit), `Complex.dist_self_conj` (Mathlib). `exact?` found nothing for ten other statements and timed out on five
  (counting integers in intervals, the integral of an indicator, the minimum principle at a simple zero), so other duplicates cannot be excluded. `csinc` stays: the function of Mathlib is real and that of Tau Ceti is private.
- **Q2, project duplicates.** One lemma each for: difference quotients of entire functions, two rewritings of exponential bounds, the decay of `e^{iσM(z - a)}`, the comparison of finite sums with `N_Λ`, separation from condition (i).
- **Q3, hypotheses and imports.** See the table. Unused imports and `open`s were removed. Whether each hypothesis can be weakened was not tested systematically.
- **Q4, proofs.** Long proofs were split into lemmas that state a mathematical step.
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.

Public statements that differ from the scaffold that was reviewed (tag `scaffold-reviewed`):

| Declaration | Change |
|---|---|
| `upperDensity_ne_top_of_abs_im_le_one` (Sufficiency) | `IsDiscreteSeq Λ` added. This statement was written after the review and was false without it: for `Λ = ℝ` condition (i) holds, because `ncard` of an infinite set is `0` |
| `sum_log_le_of_jensen` (Necessity) | `‖a - w‖ ≤ r` dropped |
| `exists_perturbed_sine` (SineType) | `0 ≤ d` dropped |
| `norm_sin_le_exp` (Basic) | removed; `Complex.norm_sin_le_exp_abs_im` of Tau Ceti is used |
