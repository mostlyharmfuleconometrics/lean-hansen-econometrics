import HansenEconometrics.Chapter10Bootstrap.PairsRegressionMoments

/-!
# Chapter 10 — Pairs bootstrap regression: robust covariance from the refit

Consistency of the heteroskedasticity-robust covariance estimators computed
*inside* each resample of the ordinary pairs bootstrap. This is the step
`V̂*_β →p* V_β` in the proof of Hansen Theorem 10.18 (Section 10.28), which the
textbook states in one line without naming the estimator. It is proved here for
HC0 and HC1.

Draw `n + 1` rows with replacement from the first `n + 1` rows `(X i, y i)`,
refit the regression on the resample, and compute the sandwich estimator from
the resampled rows and the *refitted* residuals `ê* = y* - X*ᵀ β̂*`.
`Q = E[X Xᵀ]`, and `Ω` is the covariance matrix of the score `e X`
(`scoreCovMat`), which equals `E[e² X Xᵀ]` because `E[e X] = 0`.

* `chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidAssumption72`: the
  HC0 estimator converges in bootstrap probability to `V = Q⁻¹ Ω Q⁻¹`.
* `chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidAssumption72`: so
  does HC1, which multiplies HC0 by `N / (N - p)` for `N` rows and `p`
  regressors.
* The `..._of_iidRobustFeasibleHCMomentConditions` forms reach the same
  conclusions from the weaker iid moment package; the results above are special
  cases.
* `regressionBootstrap_sampleScoreCovStar_tendstoInBootstrapProbability`: the
  middle matrix `N⁻¹ ∑ ê*² X* X*ᵀ` converges in bootstrap probability to `Ω`.

These matrices estimate the asymptotic covariance of `√N (β̂ - β)`. The standard
error of coefficient `j` is `√(V̂_jj / N)`, with `V̂_jj` the diagonal entry.
Nothing here is about the variance of the bootstrap estimates across
resamples.

## The route

With `e*` the resampled errors and `δ* = β̂* - β`, the refitted residual is
`ê* = e* - X*ᵀ δ*`, so the middle matrix is the average of `e*² X* X*ᵀ`, minus a
term linear in `δ*`, plus a term quadratic in `δ*`
(`sampleScoreCovStar_linear_model`, which holds for every design). The
coefficients of `δ*` are resampled averages of products of at most four factors
of `X` and `e`. Each converges by the bootstrap law of large numbers, and `δ*`
converges to zero in bootstrap probability. The sandwich is a continuous
function of the inverse Gram matrix and the middle matrix.

No resample is assumed to have full rank: at a singular design the refitted
coefficient and the inverse Gram matrix are zero, and the identities used here
still hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace HansenEconometrics

variable {Ω k : Type*} [MeasurableSpace Ω] [Fintype k] [DecidableEq k]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → (k → ℝ)} {e y : ℕ → Ω → ℝ} {β : k → ℝ}

/-- The pairs bootstrap law at index `n`: `n + 1` row indices drawn with
replacement from the first `n + 1`, all resampling maps equally likely. -/
local notation "resampleLaw" =>
  fun (n : ℕ) _ => (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))) :
    Measure (Fin (n + 1) → Fin (n + 1)))

/-- **The middle matrix of the refitted sandwich estimator is consistent.** The
average of `ê*² X* X*ᵀ` over the rows of a resample, with `ê*` the residuals of
the regression refitted on that resample, converges in bootstrap probability to
`Ω`, the covariance matrix of the score `e X`. -/
theorem regressionBootstrap_sampleScoreCovStar_tendstoInBootstrapProbability
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => sampleScoreCovStar (regressionBootstrapRegressorsFinSucc X n ω ωs)
        (regressionBootstrapOutcomesFinSucc y n ω ωs))
      (fun _ => scoreCovMat μ X e) := by
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  have hw := h.toFeasibleHCMomentWLLNConditions.toFeasibleHCWeightWLLNConditions
  refine tendstoInBootstrapProbabilityIndexed_matrix (fun _ _ => inferInstance) fun a b => ?_
  -- The average of `e*² X* X*ᵀ` converges to `Ω`.
  have hideal : TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => sampleScoreCovIdeal (regressionBootstrapRegressorsFinSucc X n ω ωs)
        (regressionBootstrapErrorsFinSucc e n ω ωs) a b)
      (fun _ => scoreCovMat μ X e a b) := by
    refine (regressionBootstrap_rowMoment_tendstoInBootstrapProbability h.joint_iIndep
      h.joint_identDistrib (F := fun z => (z.2 * z.1 a) * (z.2 * z.1 b)) (by fun_prop)
      (by simpa using scoreSecondMoment_integrable h.toScoreCLTConditions a b)).congr
      (fun n ω ωs => ?_) fun _ => ?_
    · simp only [sampleScoreCovIdeal, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    · simpa using (scoreCovMat_apply_eq_secondMoment h.toScoreCLTConditions a b).symm
  -- The coefficients of `δ*` and of `δ* δ*ᵀ` converge to finite limits.
  have hcross : ∀ l, TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => sampleScoreCovCrossWeight (regressionBootstrapRegressorsFinSucc X n ω ωs)
        (regressionBootstrapErrorsFinSucc e n ω ωs) a b l)
      (fun _ => ∫ ω, 2 * e 0 ω * X 0 ω l * X 0 ω a * X 0 ω b ∂μ) := fun l =>
    regressionBootstrap_rowMoment_tendstoInBootstrapProbability h.joint_iIndep
      h.joint_identDistrib (F := fun z => 2 * z.2 * z.1 l * z.1 a * z.1 b) (by fun_prop)
      (hw.crossWeight_integrable a b l)
  have hquad : ∀ l m, TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => sampleScoreCovQuadraticWeight
        (regressionBootstrapRegressorsFinSucc X n ω ωs) a b l m)
      (fun _ => ∫ ω, X 0 ω l * X 0 ω m * X 0 ω a * X 0 ω b ∂μ) := fun l m =>
    regressionBootstrap_rowMoment_tendstoInBootstrapProbability h.joint_iIndep
      h.joint_identDistrib (e := e) (F := fun z => z.1 l * z.1 m * z.1 a * z.1 b) (by fun_prop)
      (hw.quadWeight_integrable a b l m)
  -- The refitted coefficient is consistent, coordinate by coordinate.
  have hδ : ∀ l, TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => regressionBootstrapBetaFinSucc X y n ω ωs l - β l) (fun _ => 0) := fun l => by
    have hl := (regressionBootstrapBetaFinSucc_tendstoInBootstrapProbability
      h).continuousAt_const_comp hP (g := fun v : k → ℝ => v l - β l)
      (by fun_prop : Continuous fun v : k → ℝ => v l - β l).continuousAt
    simpa only [sub_self] using hl
  -- Assemble the expansion of the middle matrix.
  have hsum := (hideal.sub hP (tendstoInBootstrapProbabilityIndexed_finset_sum Finset.univ hP
    fun l _ => (hδ l).mul hP (hcross l))).add hP
    (tendstoInBootstrapProbabilityIndexed_finset_sum Finset.univ hP fun l _ =>
      tendstoInBootstrapProbabilityIndexed_finset_sum Finset.univ hP fun m _ =>
        ((hδ l).mul hP (hδ m)).mul hP (hquad l m))
  refine hsum.congr (fun n ω ωs => ?_) fun _ => by simp
  rw [regressionBootstrapOutcomesFinSucc_linear_model X e y β h.model n ω ωs,
    sampleScoreCovStar_linear_model, Matrix.add_apply, Matrix.sub_apply,
    sampleScoreCovCrossRemainder_apply_eq_sum_weight, sampleScoreCovQuadRem_apply_eq_sum_weight,
    ← regressionBootstrapOutcomesFinSucc_linear_model X e y β h.model n ω ωs,
    ← olsBetaOrZero_eq_olsBetaStar]
  rfl

/-- **The HC0 sandwich estimator from the refit is consistent, under the iid
moment package.** Under `IidRobustFeasibleHCMomentConditions`, the
HC0 estimator computed from the resampled rows and the refitted residuals
converges in bootstrap probability to `Q⁻¹ Ω Q⁻¹`. -/
theorem chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidRobustFeasibleHCMomentConditions
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω b => olsHetCovStar (regressionBootstrapRegressorsFinSucc X n ω b)
        (regressionBootstrapOutcomesFinSucc y n ω b))
      (fun _ => heteroAsymCov μ X e) := by
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  -- The sandwich `A M A` is continuous in the inverse Gram matrix `A` and the
  -- middle matrix `M`.
  have hjoint := (regressionBootstrap_sampleGramInv_tendstoInBootstrapProbability h).prodMk hP
    (regressionBootstrap_sampleScoreCovStar_tendstoInBootstrapProbability h)
  exact hjoint.continuousAt_const_comp hP
    (g := fun p : Matrix k k ℝ × Matrix k k ℝ => p.1 * p.2 * p.1)
    (by fun_prop : Continuous fun p : Matrix k k ℝ × Matrix k k ℝ => p.1 * p.2 * p.1).continuousAt

/-- **The HC1 sandwich estimator from the refit is consistent, under the iid
moment package.** HC1 multiplies HC0 by `N / (N - p)`, which tends to
one because the number of regressors `p` is fixed. -/
theorem
    chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidRobustFeasibleHCMomentConditions
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω b => olsHetCovHC1Star (regressionBootstrapRegressorsFinSucc X n ω b)
        (regressionBootstrapOutcomesFinSucc y n ω b))
      (fun _ => heteroAsymCov μ X e) := by
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  have hscale : Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - (Fintype.card k : ℝ)))
      atTop (𝓝 1) := (hc1FiniteSampleScale_tendsto_one k).comp (tendsto_add_atTop_nat 1)
  have hlim := ((tendstoInBootstrapProbabilityIndexed_of_tendsto (μ := μ) hscale).prodMk hP
    (chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidRobustFeasibleHCMomentConditions
      h)).continuousAt_const_comp hP (g := fun p : ℝ × Matrix k k ℝ => p.1 • p.2)
    (by fun_prop : Continuous fun p : ℝ × Matrix k k ℝ => p.1 • p.2).continuousAt
  exact hlim.congr (fun n ω ωs => by simp [olsHetCovHC1Star]) fun _ => one_smul ℝ _

/-- HC0 asymptotic covariance from resampled rows and refitted residuals
converges in bootstrap probability. Hansen (2021 draft), p. 294.

Let the rows `(X i, y i)` be independent and identically distributed with
finite fourth moments, `y i = X i ⬝ᵥ β + e i`, `E[e X] = 0` and an invertible
`Q = E[X Xᵀ]` (`IidAssumption72ResponseMomentConditions`). Draw `n + 1` rows
with replacement from the first `n + 1`, refit the regression, and form the
HC0 sandwich `Q*⁻¹ (N⁻¹ ∑ ê*² X* X*ᵀ) Q*⁻¹` from the resampled rows and the
refitted residuals. It converges in bootstrap probability to `V = Q⁻¹ Ω Q⁻¹`.

`Ω` need not be positive definite, and no resample is assumed to have full
rank. -/
theorem chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidAssumption72
    (h : IidAssumption72ResponseMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (fun n ω b => olsHetCovStar
        (regressionBootstrapRegressorsFinSucc X n ω b)
        (regressionBootstrapOutcomesFinSucc y n ω b))
      (fun _ => heteroAsymCov μ X e) :=
  chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidRobustFeasibleHCMomentConditions
    h.toIidRobustFeasibleHCMomentConditions

/-- HC1 has the same bootstrap probability limit as HC0 for fixed dimension.
This extends the HC0 result by the degrees-of-freedom correction `N / (N - p)`
for `N` rows and `p` regressors. -/
theorem chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidAssumption72
    (h : IidAssumption72ResponseMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (fun n ω b => olsHetCovHC1Star
        (regressionBootstrapRegressorsFinSucc X n ω b)
        (regressionBootstrapOutcomesFinSucc y n ω b))
      (fun _ => heteroAsymCov μ X e) :=
  chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidRobustFeasibleHCMomentConditions
    h.toIidRobustFeasibleHCMomentConditions

end HansenEconometrics
