# The almost-entropic cone of four random variables is not semialgebraic

Paper: *The almost-entropic cone of four random variables is not semialgebraic* ([doi:10.5281/zenodo.25218744](https://doi.org/10.5281/zenodo.25218744)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of the main results of the paper. The closure of the set of entropy profiles of four finite random variables admits no finite description by polynomial sign conditions with real coefficients. The same holds for every n ≥ 4 and for the dual cone; neither cone is a linear image of a semialgebraic set or of a spectrahedron; and for four variables the same holds in every neighbourhood of a point of the cone with zero error and zero Ingleton deficit. All of this remains true with definability in any polynomially bounded expansion of the real field in place of semialgebraicity. There is no linear stability bound for the Ingleton inequality: the stability modulus lies between a thin-shell lower bound of order ε log(1/ε)/log log(1/ε) and the upper bound (2/log 2) ε log(1/ε) + ε + 2ε². Approximations of the normalized cone and of its two-dimensional projections by sets of bounded description size have explicit double-exponential error floors, against polynomial-size upper constructions.

**Note added 15 December 2026.** After posting the paper we learned that Yohsuke Takahashi published a Lean proof on 28 November 2026 that the four-variable almost-entropic cone is not semialgebraic, including the failure of linear stability for Ingleton's inequality: [lefttosolve2/open-math-agents#34235](https://github.com/lefttosolve2/open-math-agents/pull/34235). Our proof was obtained independently and was completed and checked in Lean in early November 2026. The quantitative stability bounds and the approximation results here are not part of that proof.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. The exhaustive axiom audit in `AxiomAudit.lean` checks every declaration defined in the modules of this repository (roots `DiscreteEntropy`, `Entropy`, `SPLP`, `Foundations`) and fails unless each uses only `propext`, `Classical.choice` and `Quot.sound`; run it with `lake env lean -j1 -DElab.async=false AxiomAudit.lean`. To replay the proofs in the Lean kernel after the build, run `lake env leanchecker -v M` for each module `M` of the library, for example `{ echo DiscreteEntropy; find DiscreteEntropy Entropy SPLP Foundations -name '*.lean' | sed 's/\.lean$//; s|/|.|g'; } | xargs -n1 lake env leanchecker -v`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

Theorem numbers refer to the paper. Its Tables 1 and 2 list the principal declarations; the table below also lists supporting ones. All declarations in the table are in the namespace `DiscreteEntropy`, and their files are in `DiscreteEntropy/`.

| Result in the paper | Lean declaration | File |
|---|---|---|
| Theorem 1: the almost-entropic cone of four random variables is not semialgebraic | `almostEntropicCone_not_semialgebraic` | `AlmostEntropicNotSemialgebraic.lean` |
| Corollary 2: for every n ≥ 4 the cone is not semialgebraic and not polyhedral, and it restricts onto the four-variable cone | `AllOrders.not_semialgebraic`, `AllOrders.not_polyhedral`, `AllOrders.restriction_image` | `EntropyConeAllOrders.lean` |
| Corollary 22: bipolar duality; the dual cone is not semialgebraic; neither cone is a linear image of a semialgebraic set or a finite system of linear matrix inequalities | `AllOrders.bipolar`, `AllOrders.dual_not_semialgebraic`, `AllOrders.no_semialgebraic_lifts`, `AllOrders.no_finite_LMI_representation` | `EntropyConeRepresentations.lean` |
| Corollary 21: the cone meets every open neighbourhood of a point with zero error and zero deficit in a set that is not semialgebraic; independent and common-information examples | `GMMCone.local_not_semialgebraic`; `LocalExamples.independent_local`, `LocalExamples.common_local` | `GMMConeLocal.lean`; `LocalEntropyExamples.lean` |
| Corollary 23: the cone defines exponential growth, so the cones, their duals, their lifts and their local pieces are not definable in any polynomially bounded expansion | `Growth.cone_defines_exponential_growth`, `Growth.all_orders_not_definable`, `Growth.dual_not_definable`, `Growth.no_definable_lifts`, `Growth.local_not_definable`, `Growth.local_no_definable_lifts` | `DefinableGrowth.lean` |
| Theorem 3: for every K ≥ 0 a finite law with 0 < error and K · error < Ingleton deficit; no linear stability bound | `RSPaperStatements.manuscript_main_pos`; `RSPaperStatements.manuscript_main`; `RSUniversalStabilityLower.universal_lower`, `RSUniversalStabilityLower.exists_finite_witness` | `MainTheoremPositive.lean`; `RSPaperStatements.lean`; `RSUniversalStabilityLower.lean` |
| Lemma 18: 2 · deficit ≤ 5 · error · log(e + principal/error) on the cone, and zero error forces nonpositive deficit | `GMMCone.logarithmic_upper`, `GMMCone.deficit_nonpos_of_error_zero` | `GMMConeUpper.lean` |
| Theorem 4: the stability modulus ω(ε) satisfies, for 0 < ε ≤ e^(−1200), the thin-shell lower bound (`ThinShell.modulus_lower_thin_shell`) and the upper bound (2/log 2) ε log(1/ε) + ε + 2ε² (`Stability.modulus_logarithmic_upper`, from `Stability.uniform_error_logarithmic_upper`) | `Stability.modulus`, `Stability.modulus_thin_shell_bracket` | `StabilityModulus.lean`, `StabilityBracket.lean` |
| Proposition 19: deficit/principal ≤ (2/log 2) ε log(1/ε) + ε + 2ε² at every point of the cone whose four errors are at most ε times the principal information | `Stability.uniform_error_logarithmic_upper` | `StabilityDyadicUpper.lean` |
| Lemma 24: a common independent padding raises the principal information to any prescribed larger value and preserves the four errors and the deficit | `Stability.exists_principal_adjustment`, `Stability.sharedPadding_scores` | `FiniteCommonPadding.lean` |
| Lemma 16: localized sphere laws at every dimension d ≥ 32, with errors O(log d), deficit ≥ d log d and principal information (or total entropy) at most d^(3d) up to a constant | `LocalizedSphere.exists_resources`; `LocalizedSphere.exists_total_resources` | `LocalizedSphereResources.lean`; `LocalizedSphereBoundary.lean` |
| Proposition 26: ε log(1/ε)/(240 log log(1/ε)) ≤ ω(ε) for 0 < ε ≤ e^(−8192), witnessed by one finite law at each such ε | `LocalizedSphere.modulus_lower`, `LocalizedSphere.every_small_error_lower` | `LocalizedSphereStability.lean` |
| Proposition 13: the table of entropies and the total entropy of the palette law, and its exact errors, deficit and principal information for an induced-matching colouring | `RSPalette.profile_eq_expected`; `InducedMatching.scores` | `RSPaletteEntropy.lean`; `InducedMatchingPalette.lean` |
| Lemma 14: one induced-matching witness at scale N gives a finite law with bounded errors and large deficit | `InducedMatching.witness_law` | `InducedMatchingSharpStability.lean` |
| Lemma 25: one witness at scale N with N ε log 2 ≤ α log(1/α) bounds the modulus from below | `ThinShell.modulus_ge_of_witness` | `ThinShellAssembly.lean` |
| Theorem 27: thin-shell induced-matching witnesses at every scale N ≥ e^1158 | `ThinShell.thin_shell_supplier` | `ThinShellSupplier.lean` |
| Proposition 35: ε(0.4 L − (119/15) log L − 82)/((7/3) log L + 24) ≤ ω(ε) with L = log(1/ε), for 0 < ε ≤ e^(−1200) | `ThinShell.modulus_lower_thin_shell` | `ThinShellSupplier.lean` |
| Proposition 5: under the hypothesis `Supplier`, a sharp ε log(1/ε) lower bound and bracket; conversely, a sublinear upper bound refutes every supplier | `InducedMatching.modulus_lower_of_supplier`, `InducedMatching.sharp_bracket_of_supplier`, `InducedMatching.no_supplier_of_sublinear` | `InducedMatchingSharpStability.lean` |
| Theorem 6, positive-deficit projection: the intermediate floor η for every compact Boolean polynomial description, the bound exp(−exp(1000 m log(m+2))) ≤ η, the resulting error floor and its complexity form | `Approximation.localized_atom_format_entropy_gap`; `Approximation.FactorialRate.double_exponential_floor`, `Approximation.localized_double_exponential_entropy_gap`, `Approximation.localized_complexity_lower` | `EntropyLocalizedRate.lean`; `EntropyLocalizedComplexity.lean` |
| Theorem 6, full projection: the same intermediate floor, error floor and complexity bound | `Approximation.localized_full_atom_format_entropy_gap`, `Approximation.localized_full_double_exponential_entropy_gap`, `Approximation.localized_full_complexity_lower` | `EntropyLocalizedFullProjection.lean` |
| Theorem 38: quantified polynomial templates, in the plane and on the full base | `Template.Localized.quantified_template_gap`, `Template.Localized.quantified_template_complexity`, `Template.Localized.full_base_template_gap`, `Template.Localized.full_base_template_complexity` | `EntropyLocalizedTemplates.lean` |
| Theorem 39: descriptions with existential auxiliary variables, in the plane and on the full base | `Template.Localized.plane_explicit_lifted_gap`, `Template.Localized.plane_explicit_lifted_complexity`, `Template.Localized.base_explicit_lifted_gap`, `Template.Localized.base_explicit_lifted_complexity` | `EntropyLocalizedLifted.lean` |
| Theorem 40: one compact polynomial sublevel set on the full base | `Approximation.Localized.full_base_direct_explicit_gap`, `Approximation.Localized.full_base_direct_complexity` | `FullBaseLocalizedProjection.lean` |
| Proposition 7: for every q ≥ 1 a compact, nonempty, convex set of format (24q + 5, 1) that contains the positive-deficit projection and has Hausdorff error at most 1/q² | `Approximation.linear_polygon_entropy_upper` | `EntropyPolygonUpper.lean` |
| Proposition 8: one polynomial of degree O(q log q) with error O(1/q²), for the full base and for both projections | `Approximation.FullBase.full_base_single_polynomial_upper`; `Approximation.Chebyshev.full_single_polynomial_entropy_upper`; `Approximation.Chebyshev.single_polynomial_entropy_upper` | `FullBaseUpper.lean`; `FullSinglePolynomialUpper.lean`; `SinglePolynomialUpper.lean` |
| Proposition 9: a single compact polynomial sublevel set of degree d on the full base, outer: error at least 1/(4 · 256^d); convex: at least 1/(16 · 256^d); both at least exp(−8(d+1)) | `Approximation.Corner.SignGrid.full_base_one_polynomial_outer_gap`, `..._outer_exponential_gap`, `..._outer_complexity`, `..._convex_gap`, `..._convex_exponential_gap`, `..._convex_complexity` | `EntropyGeometricCorner.lean` |

## Scope

Every result in the table is proved with no hypothesis beyond those in its statement. The three theorems `InducedMatching.modulus_lower_of_supplier`, `InducedMatching.sharp_bracket_of_supplier` and `InducedMatching.no_supplier_of_sublinear` are conditional on the explicit hypothesis `InducedMatching.Supplier`: the existence, at every large scale, of induced-matching colourings with the stated density and number of colours. This is an open problem of Ruzsa–Szemerédi type. It is not proved here, and no other result in the table uses it.

## Third-party code

The six modules in `SPLP/SturmTarski/` are a modified port, specialized to the real numbers, of `RealClosedField/SturmTarski/` in [real_closed_field](https://github.com/artie2000/real_closed_field) by Alain Chavarri Villarello, Pedro Saccomani, Sarah Pereira and Tomaz Mascarenhas, at commit `dd7b36ea30300a100ed9a44b6fdcd85b0830276b`, under the Apache License 2.0. Each file keeps its authors' copyright notice and states the modifications.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`. The modules in `SPLP/SturmTarski/` are under the same licence and keep their authors' copyright headers (see Third-party code).
