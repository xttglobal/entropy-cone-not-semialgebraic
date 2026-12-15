# Verification record

Checked on 14 December 2026 from a fresh clone of this repository, with no build cache for the project and the dependencies fetched by `lake exe cache get`, with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `352ce4370070ba2bf61e9859f0258cb08dc1a8b1fbc45846d245c104c1e9126d`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The library has 190 modules and 28,330 lines: the root file `DiscreteEntropy.lean`, which imports the 23 modules that contain the results in `README.md`, and its import closure, 132 modules in `DiscreteEntropy/`, 21 in `Entropy/`, 27 in `SPLP/` and 9 in `Foundations/`. Every check below was run on exactly these sources.

## Build

`lake build` succeeded (8845 jobs, including the dependencies); 230.0 s wall, 907.4 s user CPU, on a shared machine with 8 cores allotted.

## Axioms

`lake env lean Axioms.lean` reports that all 69 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'DiscreteEntropy.almostEntropicCone_not_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.not_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.not_polyhedral' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.restriction_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.bipolar' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.dual_not_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.no_semialgebraic_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.AllOrders.no_finite_LMI_representation' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.GMMCone.local_not_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.LocalExamples.independent_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.LocalExamples.common_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Growth.cone_defines_exponential_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Growth.all_orders_not_definable' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Growth.dual_not_definable' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Growth.no_definable_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Growth.local_not_definable' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Growth.local_no_definable_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.RSPaperStatements.manuscript_main_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.RSPaperStatements.manuscript_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.RSUniversalStabilityLower.universal_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.RSUniversalStabilityLower.exists_finite_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.GMMCone.logarithmic_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.GMMCone.deficit_nonpos_of_error_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Stability.modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Stability.modulus_thin_shell_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Stability.modulus_logarithmic_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Stability.uniform_error_logarithmic_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.ThinShell.modulus_lower_thin_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.ThinShell.thin_shell_supplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.ThinShell.modulus_ge_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.LocalizedSphere.modulus_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.LocalizedSphere.every_small_error_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.LocalizedSphere.exists_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.LocalizedSphere.exists_total_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Stability.exists_principal_adjustment' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Stability.sharedPadding_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.RSPalette.profile_eq_expected' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.InducedMatching.scores' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.InducedMatching.witness_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.InducedMatching.modulus_lower_of_supplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.InducedMatching.sharp_bracket_of_supplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.InducedMatching.no_supplier_of_sublinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.localized_atom_format_entropy_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.FactorialRate.double_exponential_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.localized_double_exponential_entropy_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.localized_complexity_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.localized_full_atom_format_entropy_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.localized_full_double_exponential_entropy_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.localized_full_complexity_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.quantified_template_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.quantified_template_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.full_base_template_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.full_base_template_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.plane_explicit_lifted_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.plane_explicit_lifted_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.base_explicit_lifted_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Template.Localized.base_explicit_lifted_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Localized.full_base_direct_explicit_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Localized.full_base_direct_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.linear_polygon_entropy_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.FullBase.full_base_single_polynomial_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Chebyshev.full_single_polynomial_entropy_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Chebyshev.single_polynomial_entropy_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Corner.SignGrid.full_base_one_polynomial_outer_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Corner.SignGrid.full_base_one_polynomial_outer_exponential_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Corner.SignGrid.full_base_one_polynomial_outer_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Corner.SignGrid.full_base_one_polynomial_convex_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Corner.SignGrid.full_base_one_polynomial_convex_exponential_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteEntropy.Approximation.Corner.SignGrid.full_base_one_polynomial_convex_complexity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exhaustive audit, `lake env lean -j1 -DElab.async=false AxiomAudit.lean`, checked every declaration defined in the 189 modules of the roots `DiscreteEntropy`, `Entropy`, `SPLP` and `Foundations`:

```
AXIOM AUDIT PASS: 4774 project declarations, 3542 theorem declarations; allowed axioms only: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v <module>`, run once for each of the 190 modules of the library, replayed every module in the Lean kernel, each with exit code 0 (four at a time; 238 s wall in total). The replay is run module by module because a single invocation over all four library roots exceeded the 40 GB memory limit of the verification machine.

## Source scan

Outside comments and string literals, the `.lean` sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`, `Lean.ofReduceBool` or `debug.skipKernelTC`, and no `#eval`, `#check` or `#print` command outside `Axioms.lean`. The proof files define no tactics, elaborators or macros; the only metaprogramming is the `run_cmd` in `AxiomAudit.lean`, which reads the environment.

## Notes

The six modules in `SPLP/SturmTarski/` keep the copyright headers of their authors. The build prints linter and deprecation warnings (for example `push_neg` deprecated in favour of `push Not`) and no errors.
