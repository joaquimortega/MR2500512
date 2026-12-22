# Blueprint
X. Massaneda, J. Ortega-Cerdà, *Interpolation sequences for the Bernstein algebra* (MR2500512). One document per module: the statements in Lean, the detailed proof, the dependencies. The `.lean` files are the source of the statements.

| Module | File (`BernsteinAlgebra/`) | Content | Depends on |
|---|---|---|---|
| M00 | `Defs` | definitions of the main statements | Mathlib |
| M01 | `Basic` | the algebra `𝓑`, `sin ζ/ζ`, elementary facts on interpolation | M00 |
| M02 | `WeakSeparation` | Lemma 1; (d) ⇒ (c) | M01 |
| M03 | `TheoremA` | Theorem A, stability | M02, V |
| M04 | `SineType` | Lemma 4 | M01, V |
| M05 | `Union` | Lemma 3, Theorem 2 | M03, M04 |
| M06 | `Counting` | `n_Λ`, `N_Λ`, condition (i) ⇒ weak separation | M02 |
| M07 | `Necessity` | Theorem B, necessity | M03, M06, V |
| M08 | `Bernstein` | the spaces `B_σ`, the theorem of [OS99] | M01, V |
| M09 | `Multiplier` | `G`, `B`, `φ`, `Ψ`, the multiplier `h`, `F = hG` | M06, V |
| M10 | `BlaschkeLower` | lower bound of `B` on the circles `∂D_λ` | M06, M09, V |
| M11 | `Sufficiency` | Theorem B | M02–M10 |
| M12 |
| M13 | `PrintedLemma3` | the exponent printed in Lemma 3 is false (proof in M05) | M12 | `Example` | the example `{2^k(n + i)}` | M08, M11 |

V = `OrtegaCerdaSeip/`, vendored from the formalization of [OS99] (MR1682065): Theorem 1 (sufficiency; necessity of separation and of the Carleson condition), Lemma 3, Montel, Phragmén–Lindelöf, canonical and Blaschke products.

Guides for the agents: `GUIDE_review.md`, `GUIDE_impl.md`, `GUIDE_quality.md`.
