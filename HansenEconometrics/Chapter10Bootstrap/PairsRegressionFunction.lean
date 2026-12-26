import HansenEconometrics.Chapter10Bootstrap.PairsRegressionCoefficient
import HansenEconometrics.Chapter10Bootstrap.PairsRegressionCovariance
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Chapter 10 — Pairs bootstrap regression: smooth functions and the t-statistic

The second and third parts of Hansen Theorem 10.18 for the ordinary pairs
bootstrap, with no premise beyond the textbook assumptions. The first part, the
central limit theorem for the refitted coefficient, is in
`Chapter10Bootstrap/PairsRegressionCoefficient.lean`.

Draw `n + 1` rows with replacement from the first `n + 1` rows `(X i, y i)` and
refit the regression. `β̂` is the coefficient of the sample and `β̂*` the
coefficient of the resample. The parameter of interest is `θ = r(β)`, estimated
by `θ̂ = r(β̂)` and `θ̂* = r(β̂*)`. `V_β = Q⁻¹ Ω Q⁻¹` is the asymptotic covariance
matrix of `β̂` (`heteroAsymCov`).

**The smoothness assumption** (Hansen Assumption 7.3). `r` is continuously
differentiable at `β`. It is stated with Hansen's derivative matrix
`R(b) = ∂r(b)ᵀ/∂β`, which has one row for each coefficient and one column for
each component of `r`:

* `hr`: at every `b` near `β`, `r` is differentiable with derivative
  `v ↦ R(b)ᵀ v`;
* `hR`: `R` is continuous at `β`.

Hansen's assumption also asks that `R(β)` have full rank. That is not used
here: without it the limit law is still normal, with a singular covariance.

**Results.**

* `chapter10_indexed_bootstrap_regression_theta_gaussian_finSucc_of_iidAssumption72`:
  the conditional law of `√(n + 1) (θ̂* - θ̂)` converges weakly in probability to
  the normal law with mean zero and covariance `V_θ = R(β)ᵀ V_β R(β)`.
* `chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_hc0_of_iidAssumption72`
  and its `hc1` twin: the bootstrap t-statistic for a component `θ_j` with
  `V_θ,jj > 0` (Hansen Assumption 7.4),
  `T* = (θ̂*_j - θ̂_j) / s(θ̂*_j)` with `s(θ̂*_j) = √(V̂*_θ,jj / (n + 1))` and
  `V̂*_θ = R(β̂*)ᵀ V̂*_β R(β̂*)`, converges weakly in probability to the standard
  normal law. `V̂*_β` is the HC0 or HC1 estimator computed from the resampled
  rows and the refitted residuals.
* The same names ending in `_of_iidRobustFeasibleHCMomentConditions`: the same
  conclusions from the weaker iid moment package. The t-statistic result in
  this form takes any covariance estimator that converges in bootstrap
  probability to `V_β`.

## The route

1. *Smooth functions.* The bootstrap delta method
   (`chapter10_indexed_bootstrap_delta_method_of_hasStrictFDerivAt`) applied to
   the central limit theorem for `√(n + 1) (β̂* - β̂)` and the consistency of
   `β̂`. The delta method needs the linear approximation of `r` to hold between
   two points near `β`, namely `β̂*` and `β̂`; that is what continuous
   differentiability at `β` gives.
2. *The t-statistic.* `V̂*_θ,jj` is a continuous function of `(β̂*, V̂*_β)`, which
   converges in bootstrap probability to `(β, V_β)`. Slutsky's theorem divides
   the `j`th component of the first result by `√V̂*_θ,jj`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace HansenEconometrics

variable {Ω k q : Type*} [MeasurableSpace Ω] [Fintype k] [DecidableEq k] [Fintype q]
  [DecidableEq q] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → (k → ℝ)} {e y : ℕ → Ω → ℝ} {β : k → ℝ}
  {r : (k → ℝ) → (q → ℝ)} {R : (k → ℝ) → Matrix k q ℝ}

/-- The pairs bootstrap law at index `n`: `n + 1` row indices drawn with
replacement from the first `n + 1`, all resampling maps equally likely. -/
local notation "resampleLaw" =>
  fun (n : ℕ) _ => (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))) :
    Measure (Fin (n + 1) → Fin (n + 1)))

omit [MeasurableSpace Ω] [Fintype q] [DecidableEq q] in
/-- The bootstrap statistic for a function of the coefficient:
`√(n + 1) (r(β̂*) - r(β̂))`, with `β̂*` the coefficient refitted on the resample
and `β̂` the coefficient of the sample. Both are zero at a singular design
(`olsBetaOrZero`). -/
noncomputable def regressionBootstrapFunctionStatisticFinSucc
    (r : (k → ℝ) → (q → ℝ)) (X : ℕ → Ω → (k → ℝ)) (y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (ωs : Fin (n + 1) → Fin (n + 1)) : EuclideanSpace ℝ q :=
  WithLp.toLp 2 (Real.sqrt (n + 1 : ℝ) •
    (r (regressionBootstrapBetaFinSucc X y n ω ωs) -
      r (olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω))))

omit [MeasurableSpace Ω] [Fintype q] [DecidableEq q] in
/-- The bootstrap t-statistic for the `j`th component of `θ = r(β)`:
`T* = √(n + 1) (r_j(β̂*) - r_j(β̂)) / √V̂*_θ,jj`, with
`V̂*_θ = R(β̂*)ᵀ V̂*_β R(β̂*)`. This is Hansen's `(θ̂* - θ̂) / s(θ̂*)` with the
standard error `s(θ̂*) = √(V̂*_θ / (n + 1))`. `Vstar` is the covariance estimator
`V̂*_β` computed in each resample, and `R(b) = ∂r(b)ᵀ/∂β`. -/
noncomputable def regressionBootstrapTStatFinSucc
    (r : (k → ℝ) → (q → ℝ)) (R : (k → ℝ) → Matrix k q ℝ)
    (Vstar : ∀ n, Ω → (Fin (n + 1) → Fin (n + 1)) → Matrix k k ℝ)
    (X : ℕ → Ω → (k → ℝ)) (y : ℕ → Ω → ℝ) (j : q)
    (n : ℕ) (ω : Ω) (ωs : Fin (n + 1) → Fin (n + 1)) : ℝ :=
  (regressionBootstrapFunctionStatisticFinSucc r X y n ω ωs).ofLp j /
    Real.sqrt (((R (regressionBootstrapBetaFinSucc X y n ω ωs))ᵀ * Vstar n ω ωs *
      R (regressionBootstrapBetaFinSucc X y n ω ωs)) j j)

/-! ### Smooth functions of the coefficient -/

set_option linter.style.longLine false in
/-- **Central limit theorem for the pairs bootstrap of a smooth function of the
least squares coefficient, under the iid moment package.** Under
`IidRobustFeasibleHCMomentConditions`, if `r` is continuously differentiable at
`β` with derivative matrix `R(b) = ∂r(b)ᵀ/∂β`, the conditional law of
`√(n + 1) (r(β̂*) - r(β̂))` converges weakly in probability to the normal law
with mean zero and covariance `R(β)ᵀ V_β R(β)`. -/
theorem
    chapter10_indexed_bootstrap_regression_theta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions
    (h : IidRobustFeasibleHCMomentConditions μ X e y β)
    (hr : ∀ᶠ b in 𝓝 β, HasFDerivAt r (R b)ᵀ.mulVecLin.toContinuousLinearMap b)
    (hR : ContinuousAt R β) :
    TendstoInBootstrapWeakDistributionIndexed μ resampleLaw
      (regressionBootstrapFunctionStatisticFinSucc r X y)
      (multivariateGaussian (0 : EuclideanSpace ℝ q) ((R β)ᵀ * heteroAsymCov μ X e * R β))
      (fun z : EuclideanSpace ℝ q => z) := by
  -- Continuous differentiability at `β` gives strict differentiability there.
  have hJ : Continuous fun M : Matrix k q ℝ => Mᵀ.mulVecLin.toContinuousLinearMap :=
    continuous_clm_apply.2 fun v => by
      simpa using (by fun_prop : Continuous fun M : Matrix k q ℝ => Mᵀ *ᵥ v)
  have hstrict := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hr (hJ.continuousAt.comp hR)
  -- `√(n + 1) (β̂* - β̂)` has the normal limit, and `β̂` is consistent.
  have hβstar := chapter10_indexed_bootstrap_continuous_mapping_distribution
    (chapter10_indexed_bootstrap_regression_beta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions
      h)
    (PiLp.continuous_ofLp 2 fun _ : k => ℝ)
  have hβ : TendstoInMeasure μ
      (fun n ω => olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω))
      atTop fun _ => β := fun ε hε =>
    (olsBetaOrZero_stack_tendstoInMeasure_beta β h.toLeastSquaresConsistencyConditions h.model
      ε hε).comp (tendsto_add_atTop_nat 1)
  -- The bootstrap delta method, then the normal law of a linear map.
  have hdelta := chapter10_indexed_bootstrap_delta_method_of_hasStrictFDerivAt hstrict
    (a := fun n : ℕ => Real.sqrt (n + 1 : ℝ)) (Tstar := regressionBootstrapBetaFinSucc X y)
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    (fun n => by positivity) hβ hβstar (fun _ _ => inferInstance)
    (fun _ _ => measurable_of_finite _) (fun _ _ => measurable_of_finite _)
    (PiLp.continuous_ofLp 2 fun _ : k => ℝ).measurable.aemeasurable
  have hlaw := hasLaw_multivariateGaussian_zero_linearMap
    (heteroAsymCov_posSemidef h.toScoreCLTConditions) (R β)ᵀ
  rw [Matrix.transpose_transpose] at hlaw
  exact ((chapter10_indexed_bootstrap_continuous_mapping_distribution hdelta
    (PiLp.continuous_toLp 2 fun _ : q => ℝ)).congr (fun _ _ _ => rfl)
      fun _ => by simp).congr_limit_law hlaw HasLaw.id

set_option linter.style.longLine false in
/-- **Ordinary pairs bootstrap for a smooth function of the least squares
coefficient.** Hansen, *Econometrics*, Theorem 10.18, second part.

Let the rows `(X i, y i)` be independent and identically distributed with
finite fourth moments, `y i = X i ⬝ᵥ β + e i`, `E[e X] = 0` and an invertible
`Q = E[X Xᵀ]` (`IidAssumption72ResponseMomentConditions`), and let `r` be
continuously differentiable at `β` with derivative matrix `R(b) = ∂r(b)ᵀ/∂β`
(Hansen Assumption 7.3, without its rank condition). Draw `n + 1` rows with
replacement from the first `n + 1` and refit the regression. Then the
conditional law of `√(n + 1) (r(β̂*) - r(β̂))` converges weakly in probability to
the normal law with mean zero and covariance `V_θ = R(β)ᵀ V_β R(β)`. -/
theorem chapter10_indexed_bootstrap_regression_theta_gaussian_finSucc_of_iidAssumption72
    (h : IidAssumption72ResponseMomentConditions μ X e y β)
    (hr : ∀ᶠ b in 𝓝 β, HasFDerivAt r (R b)ᵀ.mulVecLin.toContinuousLinearMap b)
    (hR : ContinuousAt R β) :
    TendstoInBootstrapWeakDistributionIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (regressionBootstrapFunctionStatisticFinSucc r X y)
      (multivariateGaussian (0 : EuclideanSpace ℝ q) ((R β)ᵀ * heteroAsymCov μ X e * R β))
      (fun z : EuclideanSpace ℝ q => z) :=
  chapter10_indexed_bootstrap_regression_theta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions
    h.toIidRobustFeasibleHCMomentConditions hr hR

/-! ### The t-statistic -/

omit [Fintype k] [DecidableEq k] in
/-- A component of a normal vector with mean zero, divided by its standard
deviation, is standard normal. -/
private theorem hasLaw_eval_div_sqrt_gaussianReal_zero_one {S : Matrix q q ℝ}
    (hS : S.PosSemidef) (j : q) (hj : 0 < S j j) :
    HasLaw (fun z : EuclideanSpace ℝ q => z.ofLp j / Real.sqrt (S j j)) (gaussianReal 0 1)
      (multivariateGaussian 0 S) :=
  hasLaw_gaussianReal_div_const_standard_of_variance_eq (Real.sqrt_pos.2 hj)
    (Real.sq_sqrt hj.le).symm (by simpa using multivariateGaussian_eval_hasLaw (μ := 0) hS j)

set_option linter.style.longLine false in
omit [Fintype q] [DecidableEq q] in
/-- **The bootstrap t-statistic is asymptotically standard normal, under the
iid moment package and for any consistent covariance estimator.** Under
`IidRobustFeasibleHCMomentConditions`, let `r` be continuously differentiable
at `β` with derivative matrix `R(b) = ∂r(b)ᵀ/∂β`, let the `j`th diagonal entry
of `V_θ = R(β)ᵀ V_β R(β)` be positive, and let the covariance estimator
`Vstar` computed in each resample converge in bootstrap probability to `V_β`.
Then the conditional law of the t-statistic for `θ_j` converges weakly in
probability to the standard normal law. -/
theorem
    chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_of_iidRobustFeasibleHCMomentConditions
    [Finite q] (h : IidRobustFeasibleHCMomentConditions μ X e y β)
    (hr : ∀ᶠ b in 𝓝 β, HasFDerivAt r (R b)ᵀ.mulVecLin.toContinuousLinearMap b)
    (hR : ContinuousAt R β) (j : q)
    (hVθ : 0 < ((R β)ᵀ * heteroAsymCov μ X e * R β) j j)
    {Vstar : ∀ n, Ω → (Fin (n + 1) → Fin (n + 1)) → Matrix k k ℝ}
    (hVstar : TendstoInBootstrapProbabilityIndexed μ resampleLaw Vstar
      fun _ => heteroAsymCov μ X e) :
    TendstoInBootstrapWeakDistributionIndexed μ resampleLaw
      (regressionBootstrapTStatFinSucc r R Vstar X y j) (gaussianReal 0 1) fun z : ℝ => z := by
  classical
  have := Fintype.ofFinite q
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  -- `V̂*_θ,jj` is consistent: it is continuous in `(β̂*, V̂*_β)` at `(β, V_β)`.
  have hS := ((regressionBootstrapBetaFinSucc_tendstoInBootstrapProbability h).prodMk hP
    hVstar).continuousAt_const_comp hP
      (g := fun p : (k → ℝ) × Matrix k k ℝ => ((R p.1)ᵀ * p.2 * R p.1) j j)
      (ContinuousAt.comp (f := fun p : (k → ℝ) × Matrix k k ℝ => (R p.1, p.2))
        (by fun_prop : Continuous fun p : Matrix k q ℝ × Matrix k k ℝ =>
          (p.1ᵀ * p.2 * p.1) j j).continuousAt (hR.fst'.prodMk continuousAt_snd))
  -- Slutsky: divide the `j`th component of `√(n + 1) (θ̂* - θ̂)` by `√V̂*_θ,jj`.
  have hlim := tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const
    (chapter10_indexed_bootstrap_regression_theta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions
      h hr hR)
    hS hP (fun _ _ => measurable_of_finite _) (fun _ _ => measurable_of_finite _) aemeasurable_id
    (g := fun p : EuclideanSpace ℝ q × ℝ => p.1.ofLp j / Real.sqrt p.2)
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ q × ℝ => p.1.ofLp j).measurable.div
      (Real.continuous_sqrt.measurable.comp measurable_snd))
    fun z => ContinuousAt.div (by fun_prop) (by fun_prop) (Real.sqrt_ne_zero'.2 hVθ)
  -- A component of a normal vector, divided by its standard deviation, is standard normal.
  have hVθpsd : ((R β)ᵀ * heteroAsymCov μ X e * R β).PosSemidef := by
    simpa using (heteroAsymCov_posSemidef h.toScoreCLTConditions).conjTranspose_mul_mul_same (R β)
  exact hlim.congr_limit_law (hasLaw_eval_div_sqrt_gaussianReal_zero_one hVθpsd j hVθ)
    HasLaw.id

set_option linter.style.longLine false in
omit [Fintype q] [DecidableEq q] in
/-- **The bootstrap t-statistic with HC0 standard errors is asymptotically
standard normal.** Hansen, *Econometrics*, Theorem 10.18, third part.

Let the rows `(X i, y i)` be independent and identically distributed with
finite fourth moments, `y i = X i ⬝ᵥ β + e i`, `E[e X] = 0` and an invertible
`Q = E[X Xᵀ]` (`IidAssumption72ResponseMomentConditions`); let `r` be
continuously differentiable at `β` with derivative matrix `R(b) = ∂r(b)ᵀ/∂β`
(Hansen Assumption 7.3, without its rank condition); and let the asymptotic
variance of `θ̂_j`, the `j`th diagonal entry of `V_θ = R(β)ᵀ V_β R(β)`, be
positive (Hansen Assumption 7.4). Draw `n + 1` rows with replacement from the
first `n + 1`, refit the regression, and form

`T* = √(n + 1) (r_j(β̂*) - r_j(β̂)) / √V̂*_θ,jj`, with `V̂*_θ = R(β̂*)ᵀ V̂*_β R(β̂*)`

and `V̂*_β` the HC0 estimator from the resampled rows and the refitted
residuals. Then the conditional law of `T*` converges weakly in probability to
the standard normal law. -/
theorem chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_hc0_of_iidAssumption72
    [Finite q] (h : IidAssumption72ResponseMomentConditions μ X e y β)
    (hr : ∀ᶠ b in 𝓝 β, HasFDerivAt r (R b)ᵀ.mulVecLin.toContinuousLinearMap b)
    (hR : ContinuousAt R β) (j : q)
    (hVθ : 0 < ((R β)ᵀ * heteroAsymCov μ X e * R β) j j) :
    TendstoInBootstrapWeakDistributionIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (regressionBootstrapTStatFinSucc r R
        (fun n ω ωs => olsHetCovStar (regressionBootstrapRegressorsFinSucc X n ω ωs)
          (regressionBootstrapOutcomesFinSucc y n ω ωs)) X y j)
      (gaussianReal 0 1) fun z : ℝ => z :=
  chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_of_iidRobustFeasibleHCMomentConditions
    h.toIidRobustFeasibleHCMomentConditions hr hR j hVθ
    (chapter10_indexed_bootstrap_olsHetCovStar_finSucc_of_iidAssumption72 h)

set_option linter.style.longLine false in
omit [Fintype q] [DecidableEq q] in
/-- **The bootstrap t-statistic with HC1 standard errors is asymptotically
standard normal.** The HC1 form of
`chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_hc0_of_iidAssumption72`:
the covariance estimator `V̂*_β` in each resample is HC0 multiplied by
`N / (N - p)` for `N` rows and `p` regressors. -/
theorem chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_hc1_of_iidAssumption72
    [Finite q] (h : IidAssumption72ResponseMomentConditions μ X e y β)
    (hr : ∀ᶠ b in 𝓝 β, HasFDerivAt r (R b)ᵀ.mulVecLin.toContinuousLinearMap b)
    (hR : ContinuousAt R β) (j : q)
    (hVθ : 0 < ((R β)ᵀ * heteroAsymCov μ X e * R β) j j) :
    TendstoInBootstrapWeakDistributionIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (regressionBootstrapTStatFinSucc r R
        (fun n ω ωs => olsHetCovHC1Star (regressionBootstrapRegressorsFinSucc X n ω ωs)
          (regressionBootstrapOutcomesFinSucc y n ω ωs)) X y j)
      (gaussianReal 0 1) fun z : ℝ => z :=
  chapter10_indexed_bootstrap_regression_tstat_standardNormal_finSucc_of_iidRobustFeasibleHCMomentConditions
    h.toIidRobustFeasibleHCMomentConditions hr hR j hVθ
    (chapter10_indexed_bootstrap_olsHetCovHC1Star_finSucc_of_iidAssumption72 h)

end HansenEconometrics
