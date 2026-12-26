# Review of the pairs-bootstrap modules (Chapter 10)

Review-harness run of 24 December 2026 on the five new modules
`ProbabilityAlgebra`, `Slutsky`, `PairsRegressionMoments`,
`PairsRegressionCoefficient` and `PairsRegressionCovariance` under
`HansenEconometrics/Chapter10Bootstrap/`.

Method: the Layer-1 assets in `review/` (rubric, reviewer and verifier prompts,
finding schema), with one reviewer pass per file and dimension (5 files, 4
dimensions) and one refute-biased verifier pass per candidate finding. The
worklist came from `review/worklist.py resolve`. The Draft-fixes stage of
`scripts/review.workflow.js` was not run: its worktrees are provisioned from the
default branch, which does not contain these files (`review/README.md`, known
limitation). The fixes below were made in the working tree and checked with
`lake build`. The reviewer and verifier passes did not compile anything.

Result: 22 candidate findings, 9 confirmed (1 minor, 8 nit) and 13 refuted.
No blocker and no major finding. No faithfulness or proof-quality finding was
confirmed. 7 confirmed findings are fixed and 2 are kept as recorded
exceptions.

The findings are in `ch10-pairs-bootstrap.json`; the ones still open after the
fixes are in `ch10-pairs-bootstrap-final.json`. Line numbers refer to the files
as reviewed, before the fixes. The claim and evidence texts are condensed from
the reviewer and verifier output.

## Gate checks on the final files

- `lake build`: green, 3230 jobs. No warning in the five modules or in
  `Chapter10Bootstrap.lean`.
- `lake build @mathlib/lint-style`, then `lint-style HansenEconometrics` and
  `lint-style --github HansenEconometrics`: no style error. `lint-style` checks
  the direct imports of the modules it is given, so the five modules were also
  linted by naming the modules that import them (`Chapter10Bootstrap`,
  `PairsRegressionCoefficient`, `PairsRegressionCovariance`,
  `PairsRegressionMoments`): no style error.
- `lake exe shake --cfg <empty config> HansenEconometrics`: no import suggestion.
- `#print axioms` on the three headline theorems and on every public
  declaration of the five modules: `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, no `axiom`, and no `import Mathlib` in the five modules.

## Confirmed findings

### HansenEconometrics/Chapter10Bootstrap/PairsRegressionCoefficient.lean

#### hygiene

- **[nit]** `regressionBootstrapBetaStatisticFinSucc_ofLp_sub_eq_of_isUnit` (line 157) — This public `_of_isUnit` algebra identity (the normal equations on full-rank designs) is used once, as a step inside another proof of the same file, and has no caller in any other file.
  - rule: AGENTS.md PR gate: "Keep same-file proof scaffolding private"; Public API and theorem hygiene: "A helper whose removal would only break the file where it is defined should usually be `private`."
  - evidence: As reviewed, the name occurred only in PairsRegressionCoefficient.lean: in the module docstring (line 51), at the declaration (line 157), and at one use (line 290).
  - suggested fix: Add `private`.
  - mechanical: true | confidence: high
  - disposition: Fixed. The theorem is private. The module docstring still names it as step 2 of the route.
- **[nit]** `regressionBootstrap_sqrt_sampleGram_sub_mulVec_betaError_tendstoInBootstrapProbability_zero` (line 218) — This public lemma (the centring correction vanishes in bootstrap probability) is used once, inside the proof of the next lemma of the same file, and has no caller in any other file.
  - rule: AGENTS.md PR gate: "Keep same-file proof scaffolding private"; Public API and theorem hygiene: "A helper whose removal would only break the file where it is defined should usually be `private`."
  - evidence: As reviewed, the name occurred twice, both in PairsRegressionCoefficient.lean: at the declaration (line 218) and at one use (line 267).
  - suggested fix: Make it private, with `private theorem` on its own line and the name on the next line so that the line stays under 100 columns.
  - mechanical: false | confidence: high
  - disposition: Fixed. The lemma is private, with the name on its own line.
- **[nit]** `regressionBootstrapBetaStatisticFinSucc_sub_linearized_tendstoInBootstrapProbability_zero` (line 254) — This public lemma (the linear approximation of the refitted coefficient is exact in the limit) is used once, in the proof of the main theorem of the same file, and has no caller in any other file.
  - rule: AGENTS.md PR gate: "Keep same-file proof scaffolding private"; Public API and theorem hygiene: "A helper whose removal would only break the file where it is defined should usually be `private`."
  - evidence: As reviewed, the name occurred twice, both in PairsRegressionCoefficient.lean: at the declaration (line 254) and at one use (line 333).
  - suggested fix: Make it private, with `private theorem` on its own line and the name on the next line so that the line stays under 100 columns.
  - mechanical: false | confidence: medium
  - disposition: Fixed. The lemma is private, with the name on its own line.
- **[nit]** `chapter10_indexed_bootstrap_regression_linearizedScore_gaussian_finSucc_resampleMean_of_scoreCLTConditions` (line 129) — This public theorem name is 106 characters. It cannot share a line with `theorem`, and its declaration and its one call site exceed 100 columns and need a long-line linter exemption. It is the longest of several such names in the file.
  - rule: AGENTS.md PR gate: "Keep theorem names citeable; use namespaces and local names to avoid very long identifiers."
  - evidence: The name is the existing `chapter10_indexed_bootstrap_regression_linearizedScore_gaussian_finSucc_resampleMean` (Regression.lean) with the suffix `_of_scoreCLTConditions`; the new theorem is that theorem without its positive definiteness hypothesis, and its docstring cites the existing name. The committed library has 400 public names of 100 or more characters, 157 of them beginning with `chapter10_`.
  - suggested fix: Rename in-file to a statistic-first name, for example `regressionLinearizedScoreFinSucc_tendstoInBootstrapWeakDistribution_gaussian`, and the score theorem to match. Alternatively keep the scheme and record it as an exception to the citeable-names item in the pull request description.
  - mechanical: false | confidence: medium
  - disposition: Not changed. Recorded as an exception to the citeable-names item in the pull request description. Reason: each of the three central limit theorems without the positive definiteness hypothesis is named after the existing theorem that it strengthens, with a suffix, so that the pair is found together and the suffixed name can be retired when the hypothesis is removed in place.

### HansenEconometrics/Chapter10Bootstrap/PairsRegressionCovariance.lean

#### hygiene

- **[nit]** `chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidRobustFeasibleHCMomentConditions` (line 150) — This public theorem name is 91 characters, and its HC0 sibling is 88. The file's module docstring abbreviates both instead of citing them.
  - rule: AGENTS.md PR gate: "Keep theorem names citeable; use namespaces and local names to avoid very long identifiers."
  - evidence: The two names are the headline names `chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidAssumption72` and `chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidAssumption72` with the condition-package suffix `_of_iidRobustFeasibleHCMomentConditions`. Chapter 7 uses that suffix, and Regression.lean uses `_of_robustFeasibleHCMomentConditions` in the same way. The sibling `chapter10_indexed_bootstrap_regression_beta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions` in PairsRegressionCoefficient.lean (99 characters) uses the same scheme.
  - suggested fix: Shorten the general forms, for example to `regressionBootstrap_olsHetCovStar_tendstoInBootstrapProbability` and `regressionBootstrap_olsHetCovHC1Star_tendstoInBootstrapProbability`, together with the sibling in PairsRegressionCoefficient.lean. Alternatively keep the names and list them as a PR-gate exception.
  - mechanical: false | confidence: medium
  - disposition: Not changed. Recorded as an exception to the citeable-names item in the pull request description. Reason: each stronger form carries the name of its headline theorem with the condition-package suffix, so that the two forms of one result are found together.

### HansenEconometrics/Chapter10Bootstrap/PairsRegressionMoments.lean

#### hygiene

- **[nit]** `regressionBootstrap_sampleCrossMoment_tendstoInBootstrapProbability` (line 180) — This public theorem (the resampled average of the scores converges to zero) is used once, inside its own file, as an ingredient of the consistency proof for the refitted coefficient. It is not the counterpart of a printed source statement.
  - rule: AGENTS.md PR gate: "Keep same-file proof scaffolding private"; Public API and theorem hygiene: "A helper whose removal would only break the file where it is defined should usually be `private`."
  - evidence: As reviewed, the name occurred only in PairsRegressionMoments.lean: in the module docstring, at the declaration (line 180), and at one use (line 213) inside `regressionBootstrapBetaFinSucc_tendstoInBootstrapProbability`.
  - suggested fix: Add `private` and reword the module docstring bullet.
  - mechanical: true | confidence: medium
  - disposition: Fixed. The theorem is private and the module docstring describes it as a private step.

### HansenEconometrics/Chapter10Bootstrap/ProbabilityAlgebra.lean

#### hygiene

- **[nit]** `tendstoInBootstrapProbabilityIndexed_zero_of_integral_sq_le` (line 115) — This public `_of_...` lemma (conditional Chebyshev as a limit) has no use outside the file that defines it. Its only caller is the proof of `normalized_finSucc_resampleMean_mul_tendstoInBootstrapProbability_zero` in the same file.
  - rule: AGENTS.md PR gate: "Keep same-file proof scaffolding private"; Public API and theorem hygiene: "A helper whose removal would only break the file where it is defined should usually be `private`."
  - evidence: As reviewed, the name occurred only in ProbabilityAlgebra.lean: in the module docstring, at the declaration (line 115), and at one use (line 228). Each of the other eight public declarations of the file is used by another module. The existing conditional Markov bound `bootstrapTailProbIndexed_zero_le_integral_norm_sq_div` in WLLN.lean is private in the same way.
  - suggested fix: Add `private`. Reword the module docstring so that it does not present the lemma as public surface.
  - mechanical: true | confidence: medium
  - disposition: Fixed. The lemma is private and the module docstring describes it as a private step.

### HansenEconometrics/Chapter10Bootstrap/Slutsky.lean

#### redundancy

- **[minor]** `ballBump` (line 104) — `ballBump` and its five companion lemmas built by hand a bounded continuous function with values in [0, 1] that is 1 on a closed ball and 0 outside a larger ball. Mathlib's Urysohn lemma for bounded continuous functions, `exists_bounded_zero_one_of_closed`, supplies such a function for any two disjoint closed sets in a normal space, and the single consumer used only those separation properties.
  - rule: AGENTS.md Core principles 1, Reuse Mathlib first: "Prefer wrapping or specializing an existing Mathlib theorem over rebuilding the same infrastructure locally."
  - evidence: As reviewed, Slutsky.lean lines 104-127 defined the private `ballBump` from `max`, `min` and `dist`, with the private lemmas `ballBump_apply`, `ballBump_nonneg`, `ballBump_le_one`, `ballBump_eq_one` and `ballBump_eq_zero`. The name `ballBump` occurred in no other file. The only consumer, `exists_isCompact_bootstrap_tail_le`, used the value 1 on the closed ball, the value 0 outside the larger ball, and the bounds 0 and 1. `exists_bounded_zero_one_of_closed` is in Mathlib/Topology/UrysohnsBounded.lean; a pseudometric space is a normal space through the instance in Mathlib/Topology/GDelta/MetrizableSpace.lean.
  - suggested fix: Delete `ballBump` and its five lemmas. In `exists_isCompact_bootstrap_tail_le`, obtain the test function from `exists_bounded_zero_one_of_closed` applied to the complement of the open ball of radius `R + 1` and the closed ball of radius `R`. Import the two Mathlib modules directly and rerun the import minimizer.
  - mechanical: false | confidence: medium
  - disposition: Fixed. The six private declarations are deleted and the proof takes the test function from `exists_bounded_zero_one_of_closed`. `Mathlib.Topology.UrysohnsBounded` and `Mathlib.Topology.GDelta.MetrizableSpace` are imported directly. The statement of `exists_isCompact_bootstrap_tail_le` is unchanged.

#### hygiene

- **[nit]** `exists_isCompact_bootstrap_tail_le` (line 158) — This public theorem (tightness in probability from bootstrap weak convergence) is used once, inside Slutsky.lean, as a step of the Slutsky proof. Its conclusion is proof-shaped: an existential over a compact set and a remainder sequence. The reviewer filed it with low confidence because it is a standalone fact that a later proof could reuse.
  - rule: AGENTS.md PR gate: "Keep same-file proof scaffolding private"; Public API and theorem hygiene: "A helper whose removal would only break the file where it is defined should usually be `private`."
  - evidence: As reviewed, the name occurred three times, all in Slutsky.lean: in the module docstring, at the declaration (line 158), and at one use (line 240) inside `tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const`. The only combinator that consumes its `η + W n ω` form, `tendstoInMeasure_zero_of_abs_le_add`, is private in the same file.
  - suggested fix: Add `private` and reword the module docstring bullet. Alternatively keep it public and record the exception in the pull request description.
  - mechanical: true | confidence: low
  - disposition: Fixed. The theorem is private and the module docstring describes it as a private step. Note for a later change: `tendstoInBootstrapWeakDistributionIndexed_asymptoticallyTight` in Chapter12InstrumentalVariables/Bootstrap.lean is a private lemma that proves tightness in probability under stronger hypotheses by a similar argument. If that lemma is ever derived from this one, this one becomes public again.

## Refuted candidates

Each candidate below was filed by a reviewer pass and refuted by the verifier
pass, which defaults to refuted when a rule does not clearly apply.

| File | Declaration | Dimension | Candidate | Why refuted |
| --- | --- | --- | --- | --- |
| ProbabilityAlgebra.lean:115 | `tendstoInBootstrapProbabilityIndexed_zero_of_integral_sq_le` | redundancy (nit) | Public `_of_...` helper with no caller outside its file. | No duplicating declaration exists, so the redundancy burden is not met. The visibility point was confirmed under hygiene. |
| Slutsky.lean:158 | `exists_isCompact_bootstrap_tail_le` | redundancy (minor) | A private Chapter 12 lemma proves tightness in probability under stronger hypotheses by a similar argument. | The Chapter 12 lemma is less general, private, and downstream of Chapter 10, so this declaration could not have reused it. Deriving the Chapter 12 lemma from this one is an optional later change outside these files. |
| Slutsky.lean:135 | `TendstoInBootstrapWeakDistributionIndexed.congr_bootstrap_eventually` | redundancy (nit) | Restates `congr_bootstrap` with an eventual hypothesis; no caller in the repository. | The new lemma is strictly more general than `congr_bootstrap`, so it is not a duplicate and not a corollary of it. The lemma was removed after the review, because nothing in the repository calls it. |
| Slutsky.lean:135 | `TendstoInBootstrapWeakDistributionIndexed.congr_bootstrap_eventually` | hygiene (nit) | Public lemma with no caller anywhere in the repository. | AGENTS.md has no rule against an unused public reusable lemma, and `private` would not be a useful fix. The lemma was removed after the review, because nothing in the repository calls it. |
| PairsRegressionMoments.lean:156 | `regressionBootstrap_sqrt_sampleGram_sub_mul_tendstoInBootstrapProbability_zero` | hygiene (minor) | The proof re-derives the conversion of the weight of `empiricalMean` to a real inverse, which six existing proofs in Empirical.lean also do locally. | In this file the rewrite occurs once, and the proposed shared lemma belongs in Empirical.lean, which this change does not touch. |
| PairsRegressionCoefficient.lean:86 | `chapter10_indexed_bootstrap_weak_clt_gaussian_finSucc_resampleMean_of_iIndep` | redundancy (minor) | Same conclusion as the existing `..._of_iIndep_covMat_tail_posDef` without its `PosDef` hypothesis, so the theorem has two public surfaces. | The existing theorem is strictly less general, and the new one is a single delegation to the existing engine, not a second proof. The overlap is stated in the docstring. |
| PairsRegressionCoefficient.lean:109 | `chapter10_indexed_bootstrap_score_gaussian_finSucc_resampleMean_of_scoreCLTConditions` | redundancy (minor) | Restates the existing score CLT without its `PosDef` hypothesis. | The existing theorem is strictly less general, and the new one is a short composition of repository theorems. It cannot be derived from the existing one. |
| PairsRegressionCoefficient.lean:129 | `chapter10_indexed_bootstrap_regression_linearizedScore_gaussian_finSucc_resampleMean_of_scoreCLTConditions` | redundancy (minor) | Restates the existing linearized-coefficient CLT without its `PosDef` hypothesis. | The existing theorem is strictly less general. Any redundancy sits in the older Regression.lean theorem. |
| PairsRegressionCoefficient.lean:157 | `regressionBootstrapBetaStatisticFinSucc_ofLp_sub_eq_of_isUnit` | redundancy (nit) | Public `_of_isUnit` identity consumed by a single proof in its own file. | No duplicating declaration exists. The visibility point was confirmed under hygiene. |
| PairsRegressionCoefficient.lean:86 | `chapter10_indexed_bootstrap_weak_clt_gaussian_finSucc_resampleMean_of_iIndep` | faithfulness (nit) | The docstring does not say that the theorem is Hansen Theorem 10.4 without `Σ > 0`. | A statement that is more general than Hansen's with the same conclusion is not a faithfulness finding. The sentence was added to the docstring anyway. |
| PairsRegressionCoefficient.lean:157 | `regressionBootstrapBetaStatisticFinSucc_ofLp_sub_eq_of_isUnit` | proof-quality (nit) | The step `hT` repeats the steps of the existing `regressionBootstrapBetaStatisticFinSucc_ofLp_eq_sqrt_smul_decomposition`. | `hT` is a different statement, and what is repeated is a definitional unfolding. That falls under the rubric's exclusion for a readability `have`. |
| PairsRegressionCovariance.lean:69 | `regressionBootstrap_sampleScoreCovStar_tendstoInBootstrapProbability` | hygiene (nit) | Public theorem used once, inside its own file. | It is a self-contained consistency result (the middle matrix of the sandwich), and the module docstring lists it as public surface, so the helper rule does not clearly apply. |
| PairsRegressionCovariance.lean:180 | `chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidAssumption72` | faithfulness (nit) | The docstring cites "Hansen (2021 draft), p. 294", an edition label that nothing in the repository identifies, where other docstrings cite a section or theorem number. | The statement is faithful and a textbook reference is present, so no rule is broken. Left as written; the author can confirm the edition. |

## Follow-ups outside these files

- `tendstoInBootstrapWeakDistributionIndexed_asymptoticallyTight` in
  `Chapter12InstrumentalVariables/Bootstrap.lean` could be derived from
  `exists_isCompact_bootstrap_tail_le` once that lemma is public.
- The conversion of the `empiricalMean` weight to a real inverse is repeated as a
  local `have` in six proofs of `Empirical.lean`; a rewrite lemma beside the
  definition would replace them.
- The three existing central limit theorems that assume positive definiteness
  and use only positive semidefiniteness could lose the hypothesis in place; the
  suffixed restatements in `PairsRegressionCoefficient.lean` would then be
  retired.
