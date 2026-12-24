import HansenEconometrics.Chapter10Bootstrap.PairsRegressionMoments
import HansenEconometrics.Chapter10Bootstrap.Slutsky

/-!
# Chapter 10 — Pairs bootstrap regression: the refitted coefficient

The coefficient part of Hansen Theorem 10.18 for the ordinary pairs bootstrap,
with no premise beyond the iid moment conditions. The result is due to Freedman
(1981, *Annals of Statistics* 9(6), Theorem 3.1(b), p. 1226), who proves the
stronger almost sure form and allows the resample size to differ from the
sample size.

Draw `n + 1` rows with replacement from the first `n + 1` rows `(X i, y i)` and
refit the regression. Write `β̂` for the coefficient of the sample and `β̂*` for
the coefficient of the resample. `Q = E[X Xᵀ]`, and `Ω` is the covariance
matrix of the score `e X` (`scoreCovMat`), which equals `E[e² X Xᵀ]` because
`E[e X] = 0`.

* `chapter10_indexed_bootstrap_regression_beta_gaussian_finSucc_of_iidAssumption72`:
  the conditional law of `√(n + 1) (β̂* - β̂)` converges weakly in probability to
  the normal law with mean zero and covariance `V = Q⁻¹ Ω Q⁻¹`.
  `olsBetaStar_vector_tendstoInDistribution_heteroAsymCov` gives the same law
  as the limit of `√n (β̂ - β)`; that fact is not restated here.
* The same name ending in `_of_iidRobustFeasibleHCMomentConditions`: the same
  conclusion from the weaker iid moment package, which asks for second moments
  of the error and of the scores instead of a fourth moment of the outcome. The
  first result is a special case.

Neither assumes a positive definite `Ω`, and neither assumes that a resample has
full rank. Both coefficients are zero at a singular design (`olsBetaOrZero`).

The existing transfer theorems from the linearized statistic to the refitted
coefficient (in `Chapter10Bootstrap/Regression.lean`, with names ending in
`_of_linearizedScore_tight` and `_of_gapEnvelope_tight`) take a premise that
asks for one compact set outside which the bootstrap mass vanishes in
probability. A normal limit with a nonzero covariance does not satisfy it. The
proof here uses Slutsky's theorem from `Chapter10Bootstrap/Slutsky.lean`
instead.

## The route

1. *Linear term.* `L* = Q⁻¹ √(n + 1) (ḡ* - ḡ)`, with `ḡ` the sample average and
   `ḡ*` the resampled average of the scores `e i • X i`, has the normal limit by
   the bootstrap central limit theorem for means. The existing statements of
   that theorem assume a positive definite covariance and use only that it is
   positive semidefinite; the three results of the first section restate it
   without the extra hypothesis.
2. *Normal equations.* When the sample and the resample both have full rank,
   `√(n + 1) (β̂* - β̂) = Q*⁻¹ Q L* - Q*⁻¹ √(n + 1) (Q* - Q̂) (β̂ - β)`,
   with `Q*` and `Q̂` the Gram matrices of the resample and of the sample
   (`regressionBootstrapBetaStatisticFinSucc_ofLp_sub_eq_of_isUnit`).
3. *The correction vanishes.* The conditional second moment of each entry of
   `√(n + 1) (Q* - Q̂)` is bounded by a sample fourth moment of the regressors,
   which converges, and `β̂ - β` converges to zero in probability.
4. *Singular designs.* Their probability vanishes, in the sample and in
   bootstrap probability, so they do not affect the limit.
5. *Slutsky.* `Q*⁻¹ Q` converges in bootstrap probability to the identity and
   the remainder to zero, so Slutsky's theorem gives the limit.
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

/-! ### Bootstrap central limit theorems without positive definiteness -/

/-- **Bootstrap central limit theorem for the mean of independent and
identically distributed vectors with finite second moments.** The conditional
law of `√(n + 1) (Ȳ* - Ȳ)` converges weakly in probability to the normal law
with the covariance matrix of `Y 0`. This is Hansen Theorem 10.4 without its
hypothesis that the covariance matrix is positive definite.

`chapter10_indexed_bootstrap_weak_clt_gaussian_finSucc_resampleMean_of_iIndep_covMat_tail_posDef`
also assumes that this covariance matrix is positive definite, and uses only
that it is positive semidefinite, which always holds. -/
theorem chapter10_indexed_bootstrap_weak_clt_gaussian_finSucc_resampleMean_of_iIndep
    (Y : ℕ → Ω → k → ℝ) (hYmem : ∀ a, MemLp (fun ω => Y 0 ω a) 2 μ)
    (hindep : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    TendstoInBootstrapWeakDistributionIndexed μ resampleLaw
      (fun n ω ωs a => Real.sqrt (n + 1 : ℝ) *
        (empiricalBootstrapResampleMean (fun i : Fin (n + 1) => Y i.val ω)
            (fun ωs t => ωs t) ωs a -
          empiricalMean (fun i : Fin (n + 1) => Y i.val ω) a))
      (multivariateGaussian (0 : EuclideanSpace ℝ k) (covMat μ (Y 0)))
      (fun z : EuclideanSpace ℝ k => (z : k → ℝ)) :=
  chapter10_indexed_bootstrap_weak_clt_gaussian_finSucc_resampleMean_of_ae_covMat_tail
    (covMat_posSemidef (MemLp.of_eval hYmem))
    (fun i a => ((hident i).comp (measurable_pi_apply a)).aemeasurable_fst)
    (covMat_uniformOn_finSucc_tendsto_ae_of_iIndep Y hYmem hindep hident)
    (centeredEmpiricalTailSqFinSucc_dotProduct_tendsto_ae_of_iIndep Y hYmem hindep hident)

/-- **Bootstrap central limit theorem for the scores of a regression.** The
conditional law of `√(n + 1) (ḡ* - ḡ)`, with `ḡ` the sample average and `ḡ*`
the resampled average of the scores `e i • X i`, converges weakly in
probability to the normal law with covariance `Ω`.

This is `chapter10_indexed_bootstrap_score_gaussian_finSucc_resampleMean`
without its hypothesis that `Ω` is positive definite. -/
theorem chapter10_indexed_bootstrap_score_gaussian_finSucc_resampleMean_of_scoreCLTConditions
    (h : ScoreCLTConditions μ X e) :
    TendstoInBootstrapWeakDistributionIndexed μ resampleLaw
      (fun n ω ωs => regressionBootstrapScoreFinSucc (Ω := Ω) X e n ω ωs)
      (multivariateGaussian (0 : EuclideanSpace ℝ k) (scoreCovMat μ X e))
      (fun z : EuclideanSpace ℝ k => z) :=
  (chapter10_indexed_bootstrap_continuous_mapping_distribution
    (chapter10_indexed_bootstrap_weak_clt_gaussian_finSucc_resampleMean_of_iIndep
      (fun i ω => e i ω • X i ω) (fun a => scoreCoordinate_memLp_two h a) h.iIndep_cross
      h.ident_cross)
    (PiLp.continuous_toLp 2 fun _ : k => ℝ)).congr (fun _ _ _ => rfl) fun z => by simp

set_option linter.style.longLine false in
/-- **Bootstrap central limit theorem for the linearized coefficient
statistic.** The conditional law of `L* = Q⁻¹ √(n + 1) (ḡ* - ḡ)` converges
weakly in probability to the normal law with covariance `Q⁻¹ Ω Q⁻¹`.

This is
`chapter10_indexed_bootstrap_regression_linearizedScore_gaussian_finSucc_resampleMean`
without its hypothesis that `Ω` is positive definite. -/
theorem
    chapter10_indexed_bootstrap_regression_linearizedScore_gaussian_finSucc_resampleMean_of_scoreCLTConditions
    (h : ScoreCLTConditions μ X e) :
    TendstoInBootstrapWeakDistributionIndexed μ resampleLaw
      (fun n ω ωs => regressionLinearizedScoreFinSucc μ X e n ω ωs)
      (multivariateGaussian (0 : EuclideanSpace ℝ k) (heteroAsymCov μ X e))
      (fun z : EuclideanSpace ℝ k => z) := by
  have hDelta := chapter10_indexed_bootstrap_delta_method_gaussian ((popGram μ X)⁻¹)
    (scoreCovMat_posSemidef h)
    (chapter10_indexed_bootstrap_score_gaussian_finSucc_resampleMean_of_scoreCLTConditions h)
  -- `Q⁻¹` is symmetric, so the covariance `Q⁻¹ Ω (Q⁻¹)ᵀ` is `Q⁻¹ Ω Q⁻¹`.
  have hsymm : ((popGram μ X)⁻¹)ᵀ = (popGram μ X)⁻¹ := (popGram_inv_isSymm μ X h.int_outer).eq
  rw [hsymm] at hDelta
  exact hDelta

/-! ### The normal equations on full-rank designs -/

omit [IsProbabilityMeasure μ] in
/-- **The refitted coefficient on full-rank designs.** When the Gram matrices
of the sample and of the resample are both invertible,

`√(n + 1) (β̂* - β̂) - Q*⁻¹ Q L* = -Q*⁻¹ √(n + 1) (Q* - Q̂) (β̂ - β)`,

where `L*` is the linearized statistic, `Q*` and `Q̂` are the Gram matrices of
the resample and of the sample, and `Q` is invertible. The left side is the
error of the linear approximation and the right side is the correction that
comes from centring at `β̂` instead of `β`. This is algebra: both coefficients
solve their normal equations. -/
private theorem regressionBootstrapBetaStatisticFinSucc_ofLp_sub_eq_of_isUnit
    (hmodel : ∀ i ω, y i ω = (X i ω) ⬝ᵥ β + e i ω) (hQ : IsUnit (popGram μ X).det)
    (n : ℕ) (ω : Ω) (ωs : Fin (n + 1) → Fin (n + 1))
    (hs : IsUnit (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs)).det)
    (h0 : IsUnit (sampleGram (stackRegressors X (n + 1) ω)).det) :
    (regressionBootstrapBetaStatisticFinSucc X y n ω ωs).ofLp -
        ((sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ * popGram μ X) *ᵥ
          (regressionLinearizedScoreFinSucc μ X e n ω ωs).ofLp =
      -((sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ *ᵥ
        ((Real.sqrt (n + 1 : ℝ) •
            (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs) -
              sampleGram (stackRegressors X (n + 1) ω))) *ᵥ
          (olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω) - β))) := by
  -- `β̂* - β = Q*⁻¹ ḡ*` and `β̂ - β = Q̂⁻¹ ḡ`, so `Q̂ (β̂ - β) = ḡ`.
  have hβs : regressionBootstrapBetaFinSucc X y n ω ωs - β =
      (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ *ᵥ
        sampleCrossMoment (regressionBootstrapRegressorsFinSucc X n ω ωs)
          (regressionBootstrapErrorsFinSucc e n ω ωs) := by
    rw [regressionBootstrapBetaFinSucc_sub_beta_eq_sampleGramInv_score_add_remainder X e y β
      hmodel n ω ωs, Matrix.nonsing_inv_mul _ hs, sub_self, Matrix.zero_mulVec, zero_add]
  have hd : olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω) - β =
      (sampleGram (stackRegressors X (n + 1) ω))⁻¹ *ᵥ
        sampleCrossMoment (stackRegressors X (n + 1) ω) (stackErrors e (n + 1) ω) := by
    rw [olsBetaOrZero_stack_finSucc_sub_beta_eq_sampleGramInv_score_add_remainder X e y β
      hmodel n ω, Matrix.nonsing_inv_mul _ h0, sub_self, Matrix.zero_mulVec, zero_add]
  have hQ0d : sampleGram (stackRegressors X (n + 1) ω) *ᵥ
      (olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω) - β) =
      sampleCrossMoment (stackRegressors X (n + 1) ω) (stackErrors e (n + 1) ω) := by
    rw [hd, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h0, Matrix.one_mulVec]
  -- The statistic and the linear term in sample-moment form.
  have hT : (regressionBootstrapBetaStatisticFinSucc X y n ω ωs).ofLp =
      Real.sqrt (n + 1 : ℝ) •
        ((sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ *ᵥ
            sampleCrossMoment (regressionBootstrapRegressorsFinSucc X n ω ωs)
              (regressionBootstrapErrorsFinSucc e n ω ωs) -
          (olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω) - β)) := by
    rw [← hβs]
    change Real.sqrt (n + 1 : ℝ) • (regressionBootstrapBetaFinSucc X y n ω ωs -
      olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω)) = _
    congr 1
    abel
  have hL : ((sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ * popGram μ X) *ᵥ
      (regressionLinearizedScoreFinSucc μ X e n ω ωs).ofLp =
      Real.sqrt (n + 1 : ℝ) •
        ((sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ *ᵥ
          (sampleCrossMoment (regressionBootstrapRegressorsFinSucc X n ω ωs)
              (regressionBootstrapErrorsFinSucc e n ω ωs) -
            sampleCrossMoment (stackRegressors X (n + 1) ω) (stackErrors e (n + 1) ω))) := by
    rw [regressionLinearizedScoreFinSucc_ofLp_eq_popGramInv_sqrt_smul_sampleCrossMoment_sub,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one,
      Matrix.mulVec_smul]
  rw [hT, hL, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.sub_mulVec, hQ0d, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs, Matrix.one_mulVec]
  module

/-! ### The correction vanishes in bootstrap probability -/

/-- **The centring correction vanishes.** `√(n + 1) (Q* - Q̂) (β̂ - β)` converges
to zero in bootstrap probability: the first factor is bounded in bootstrap
probability and the second converges to zero in probability, by consistency of
least squares. -/
private theorem
    regressionBootstrap_sqrt_sampleGram_sub_mulVec_betaError_tendstoInBootstrapProbability_zero
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs =>
        (Real.sqrt (n + 1 : ℝ) •
            (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs) -
              sampleGram (stackRegressors X (n + 1) ω))) *ᵥ
          (olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω) - β))
      (fun _ => 0) := by
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  -- Consistency of least squares, at sample size `n + 1`, coordinate by coordinate.
  have hβ : TendstoInMeasure μ
      (fun n ω => olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω))
      atTop fun _ => β := fun ε hε =>
    (olsBetaOrZero_stack_tendstoInMeasure_beta β h.toLeastSquaresConsistencyConditions h.model
      ε hε).comp (tendsto_add_atTop_nat 1)
  have hd : ∀ b, TendstoInMeasure μ
      (fun n ω => olsBetaOrZero (stackRegressors X (n + 1) ω) (stackOutcomes y (n + 1) ω) b - β b)
      atTop fun _ => 0 := fun b =>
    TendstoInMeasure.sub_limit_zero_real (TendstoInMeasure.pi_apply hβ b)
  refine tendstoInBootstrapProbabilityIndexed_pi (fun _ _ => inferInstance) fun a => ?_
  have hsum := tendstoInBootstrapProbabilityIndexed_finset_sum (μ := μ) Finset.univ hP
    fun b _ => regressionBootstrap_sqrt_sampleGram_sub_mul_tendstoInBootstrapProbability_zero
      h a b (hd b)
  refine hsum.congr (fun n ω ωs => ?_) fun _ => by simp
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply, mul_assoc]

/-- **The linear approximation of the refitted coefficient is exact in the
limit.** The difference between `√(n + 1) (β̂* - β̂)` and `Q*⁻¹ Q L*`, with `L*`
the linearized statistic, converges to zero in bootstrap probability.

On full-rank designs the difference is the centring correction, multiplied by
`Q*⁻¹`. Singular designs, of the sample or of the resample, have vanishing
probability and are set aside by
`TendstoInBootstrapProbabilityIndexed.congr_off`. -/
private theorem
    regressionBootstrapBetaStatisticFinSucc_sub_linearized_tendstoInBootstrapProbability_zero
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs =>
        (regressionBootstrapBetaStatisticFinSucc X y n ω ωs).ofLp -
          ((sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹ * popGram μ X) *ᵥ
            (regressionLinearizedScoreFinSucc μ X e n ω ωs).ofLp)
      (fun _ => 0) := by
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  have hQ : IsUnit (popGram μ X).det := h.Q_nonsing
  -- The correction, multiplied by `Q*⁻¹`, vanishes at every design.
  have hcorr := ((regressionBootstrap_sampleGramInv_tendstoInBootstrapProbability h).prodMk hP
    (regressionBootstrap_sqrt_sampleGram_sub_mulVec_betaError_tendstoInBootstrapProbability_zero
      h)).continuousAt_const_comp hP (g := fun p : Matrix k k ℝ × (k → ℝ) => -(p.1 *ᵥ p.2))
    (by fun_prop : Continuous fun p : Matrix k k ℝ × (k → ℝ) => -(p.1 *ᵥ p.2)).continuousAt
  simp only [Matrix.mulVec_zero, neg_zero] at hcorr
  -- Singular designs have vanishing probability.
  have hQ0 : TendstoInMeasure μ (fun n ω => sampleGram (stackRegressors X (n + 1) ω)) atTop
      fun _ => popGram μ X := fun ε hε =>
    (sampleGram_stackRegressors_tendstoInMeasure_popGram h.toLeastSquaresConsistencyConditions
      ε hε).comp (tendsto_add_atTop_nat 1)
  have hsing0 := tendstoInMeasure_measureReal_notMem_of_mem_nhds (fun _ _ => inferInstance)
    (tendstoInBootstrapProbabilityIndexed_of_tendstoInMeasure hP hQ0)
    (setOf_isUnit_det_mem_nhds hQ)
  have hB : TendstoInMeasure μ
      (fun n ω => (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))).real
        ({ωs | ¬ IsUnit (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs)).det} ∪
          {_ωs | ¬ IsUnit (sampleGram (stackRegressors X (n + 1) ω)).det}))
      atTop fun _ => 0 :=
    tendstoInMeasure_zero_of_nonneg_le (fun _ _ => measureReal_nonneg)
      (fun _ _ => measureReal_union_le _ _)
      (TendstoInMeasure.add_zero_real
        (regressionBootstrap_sampleGram_singular_tendstoInMeasure_zero h) hsing0)
  refine hcorr.congr_off (fun _ _ => inferInstance) hB fun n ω ωs hωs => ?_
  rw [Set.mem_union, not_or, Set.mem_setOf_eq, Set.mem_setOf_eq, not_not, not_not] at hωs
  exact regressionBootstrapBetaStatisticFinSucc_ofLp_sub_eq_of_isUnit h.model hQ n ω ωs
    hωs.1 hωs.2

/-! ### The central limit theorem -/

-- The Borel sets of matrices (`matrixBorelMeasurableSpace`), so that a
-- matrix-valued statistic can be passed to Slutsky's theorem.
set_option linter.style.longLine false in
attribute [local instance] matrixBorelMeasurableSpace in
/-- **Central limit theorem for the pairs bootstrap of the least squares
coefficient, under the iid moment package.** Let the rows `(X i, e i)` be
independent and identically distributed with `y i = X i ⬝ᵥ β + e i`,
`E[e X] = 0`, an invertible `Q = E[X Xᵀ]`, finite fourth moments of the
regressors, a finite second moment of the error and finite second moments of
the scores `e i • X i` (`IidRobustFeasibleHCMomentConditions`). Draw `n + 1`
rows with replacement from the first `n + 1` and refit. Then the conditional
law of `√(n + 1) (β̂* - β̂)` converges weakly in probability to the normal law
with mean zero and covariance `Q⁻¹ Ω Q⁻¹`, where `Ω` is the covariance matrix of
the score `e X`.

`Ω` need not be positive definite, and no resample is assumed to have full
rank: `β̂` and `β̂*` are zero at a singular design. -/
theorem
    chapter10_indexed_bootstrap_regression_beta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapWeakDistributionIndexed μ resampleLaw
      (regressionBootstrapBetaStatisticFinSucc X y)
      (multivariateGaussian (0 : EuclideanSpace ℝ k) (heteroAsymCov μ X e))
      (fun z : EuclideanSpace ℝ k => z) := by
  haveI : BorelSpace (Matrix k k ℝ) := matrixBorelSpace k k
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  have hQ : IsUnit (popGram μ X).det := h.Q_nonsing
  -- The linear term has the normal limit.
  have hL :=
    chapter10_indexed_bootstrap_regression_linearizedScore_gaussian_finSucc_resampleMean_of_scoreCLTConditions
      h.toScoreCLTConditions
  -- `Q*⁻¹ Q` converges to the identity and the remainder to zero.
  have hA := (regressionBootstrap_sampleGramInv_tendstoInBootstrapProbability
    h).continuousAt_const_comp hP (g := fun M : Matrix k k ℝ => M * popGram μ X)
    (by fun_prop : Continuous fun M : Matrix k k ℝ => M * popGram μ X).continuousAt
  simp only [Matrix.nonsing_inv_mul _ hQ] at hA
  have hS := hA.prodMk hP
    (regressionBootstrapBetaStatisticFinSucc_sub_linearized_tendstoInBootstrapProbability_zero h)
  -- Slutsky: the statistic is `A z + r` at `z = L*`, `A = Q*⁻¹ Q` and the remainder `r`.
  have hg : Continuous fun p : EuclideanSpace ℝ k × Matrix k k ℝ × (k → ℝ) =>
      (WithLp.toLp 2 (p.2.1 *ᵥ p.1.ofLp + p.2.2) : EuclideanSpace ℝ k) := by fun_prop
  have hlim := tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const hL hS hP
    (fun _ _ => measurable_of_finite _) (fun _ _ => measurable_of_finite _) aemeasurable_id
    hg.measurable fun _ => hg.continuousAt
  exact hlim.congr (fun n ω ωs => by simp) fun z => by simp

set_option linter.style.longLine false in
/-- **Ordinary pairs bootstrap for the refitted least squares coefficient
vector.** Freedman (1981), Theorem 3.1(b), p. 1226, with equal sample sizes and
weak convergence in probability; Hansen, *Econometrics*, Theorem 10.18.

Let the rows `(X i, y i)` be independent and identically distributed with
finite fourth moments, `y i = X i ⬝ᵥ β + e i`, `E[e X] = 0` and an invertible
`Q = E[X Xᵀ]` (`IidAssumption72ResponseMomentConditions`). Draw `n + 1` rows
with replacement from the first `n + 1` and refit the regression. Then the
conditional law of `√(n + 1) (β̂* - β̂)` converges weakly in probability to the
normal law with mean zero and covariance `V = Q⁻¹ Ω Q⁻¹`, where `Ω` is the
covariance matrix of the score `e X`, equal to `E[e² X Xᵀ]` because
`E[e X] = 0`. By
`olsBetaStar_vector_tendstoInDistribution_heteroAsymCov`, this is the limit law
of `√n (β̂ - β)`.

Heteroskedasticity is allowed and `Ω` need not be positive definite. Singular
fits return zero; no resample is assumed to have full rank. -/
theorem chapter10_indexed_bootstrap_regression_beta_gaussian_finSucc_of_iidAssumption72
    (h : IidAssumption72ResponseMomentConditions μ X e y β) :
    TendstoInBootstrapWeakDistributionIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (regressionBootstrapBetaStatisticFinSucc X y)
      (multivariateGaussian (0 : EuclideanSpace ℝ k) (heteroAsymCov μ X e))
      (fun z : EuclideanSpace ℝ k => z) :=
  chapter10_indexed_bootstrap_regression_beta_gaussian_finSucc_of_iidRobustFeasibleHCMomentConditions
    h.toIidRobustFeasibleHCMomentConditions

end HansenEconometrics
