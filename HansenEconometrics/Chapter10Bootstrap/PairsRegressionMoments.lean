import HansenEconometrics.Chapter10Bootstrap.ProbabilityAlgebra
import HansenEconometrics.Chapter10Bootstrap.Regression

/-!
# Chapter 10 — Pairs bootstrap regression: resampled moments

The moment layer behind Hansen Section 10.28 (Bootstrap Regression Asymptotic
Theory) for the ordinary pairs bootstrap, in which a resample draws whole rows
and the regression is refitted on them.

The sample is the first `n + 1` rows `(X i, y i)`. A resample draws `n + 1` row
indices with replacement, each index equally likely, and keeps the regressors
and the outcome of each drawn row together. The data are independent and
identically distributed rows with `y i = X i ⬝ᵥ β + e i`, under the condition
package `IidRobustFeasibleHCMomentConditions`: finite fourth moments of the
regressors, a finite second moment of the error, finite second moments of the
scores `e i • X i`, an invertible `Q = E[X Xᵀ]`, and `E[e X] = 0`. The results
about the Gram matrix use only the conditions on the regressors; they take the
whole package to match the Chapter 7 theorems.

Convergence in bootstrap probability means: the conditional probability, given
the sample, of a deviation of at least `η` converges to zero in probability
over the sample.

* `regressionBootstrap_rowMoment_tendstoInBootstrapProbability`: the bootstrap
  law of large numbers for the resampled average of any integrable function of
  a row and its error. The other results apply it.
* `regressionBootstrap_sampleGram_tendstoInBootstrapProbability`,
  `regressionBootstrap_sampleGramInv_tendstoInBootstrapProbability`: the
  resampled Gram matrix converges to `Q` and its inverse to `Q⁻¹`.
* `regressionBootstrap_sampleGram_singular_tendstoInMeasure_zero`: the
  conditional probability of drawing a singular design converges to zero in
  probability. No result here assumes that every resample has full rank. It
  rests on `setOf_isUnit_det_mem_nhds`, a fact about matrices with no
  probability in it: the invertible matrices are a neighbourhood of each of
  them.
* `regressionBootstrap_sqrt_sampleGram_sub_mul_tendstoInBootstrapProbability_zero`:
  each entry of `√(n + 1) (Q* - Q̂)`, the scaled difference between the Gram
  matrices of the resample and of the sample, times a sequence that vanishes
  in probability, vanishes in bootstrap probability.
* `regressionBootstrapBetaFinSucc_tendstoInBootstrapProbability`: the
  coefficient refitted on the resample is consistent for `β`. Its proof uses
  that the resampled average of the scores converges to zero, which is kept
  as a private lemma.

The singular case. `olsBetaOrZero` is zero at a singular design, and Mathlib's
matrix inverse (`Matrix.nonsingInv`) is zero at a singular matrix. The
identities used here hold at every design, singular or not.

Freedman (1981, *Annals of Statistics* 9(6), Theorem 3.1(a), p. 1226) states
the convergence of the resampled Gram matrix, along almost every sample path.
Here it is in probability over samples.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace HansenEconometrics

variable {Ω k : Type*} [MeasurableSpace Ω] [Fintype k] [DecidableEq k]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → (k → ℝ)} {e y : ℕ → Ω → ℝ} {β : k → ℝ}

/-- The pairs bootstrap law at index `n`: `n + 1` row indices drawn with
replacement from the first `n + 1`, all resampling maps equally likely. It does
not depend on the sample point. -/
local notation "resampleLaw" =>
  fun (n : ℕ) _ => (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))) :
    Measure (Fin (n + 1) → Fin (n + 1)))

omit [Fintype k] [DecidableEq k] in
/-- **Bootstrap law of large numbers for a moment of the resampled rows.** Let
the pairs `(X i, e i)` be independent and identically distributed and let
`F (X 0, e 0)` be integrable. Then the average of `F` over the rows of a
resample converges in bootstrap probability to `E[F (X 0, e 0)]`.

This is the bootstrap law of large numbers
(`chapter10_indexed_bootstrap_wlln_level_real_finSucc_resampleMean_of_iid_integrable`)
written for the resampled regression data. -/
theorem regressionBootstrap_rowMoment_tendstoInBootstrapProbability
    (hindep : iIndepFun (fun i ω => (X i ω, e i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω => (X i ω, e i ω)) (fun ω => (X 0 ω, e 0 ω)) μ μ)
    {F : (k → ℝ) × ℝ → ℝ} (hF : Measurable F)
    (hint : Integrable (fun ω => F (X 0 ω, e 0 ω)) μ) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ *
        ∑ t, F (regressionBootstrapRegressorsFinSucc X n ω ωs t,
          regressionBootstrapErrorsFinSucc e n ω ωs t))
      (fun _ => ∫ ω, F (X 0 ω, e 0 ω) ∂μ) :=
  chapter10_indexed_bootstrap_wlln_level_real_finSucc_resampleMean_of_iid_integrable
    (fun i ω => F (X i ω, e i ω)) (memLp_one_iff_integrable.2 hint)
    (hindep.comp (fun _ => F) fun _ => hF) fun i => (hident i).comp hF

/-- **The resampled Gram matrix converges in bootstrap probability to
`Q = E[X Xᵀ]`.** -/
theorem regressionBootstrap_sampleGram_tendstoInBootstrapProbability
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))
      (fun _ => popGram μ X) := by
  refine tendstoInBootstrapProbabilityIndexed_matrix (fun _ _ => inferInstance) fun a b => ?_
  have hint : Integrable (fun ω => X 0 ω a * X 0 ω b) μ := by
    simpa [Matrix.vecMulVec_apply] using Integrable.eval (Integrable.eval h.int_outer a) b
  refine (regressionBootstrap_rowMoment_tendstoInBootstrapProbability h.joint_iIndep
    h.joint_identDistrib (F := fun z => z.1 a * z.1 b) (by fun_prop) hint).congr
    (fun n ω ωs => ?_) fun _ => ?_
  · simp [sampleGram, Matrix.mul_apply]
  · simpa [popGram, Matrix.vecMulVec_apply] using
      (integral_apply_apply (μ := μ) h.int_outer a b).symm

/-- **The inverse of the resampled Gram matrix converges in bootstrap
probability to `Q⁻¹`.** Inversion is continuous at the invertible matrix `Q`.
At a singular resampled design the inverse is zero (Mathlib's
`Matrix.nonsingInv`). -/
theorem regressionBootstrap_sampleGramInv_tendstoInBootstrapProbability
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs))⁻¹)
      (fun _ => (popGram μ X)⁻¹) := by
  have hQ : IsUnit (popGram μ X).det := h.Q_nonsing
  exact (regressionBootstrap_sampleGram_tendstoInBootstrapProbability h).continuousAt_const_comp
    (fun _ _ => inferInstance) (g := fun M : Matrix k k ℝ => M⁻¹)
    (continuousAt_matrix_inv_of_isUnit (popGram μ X) hQ)

omit [MeasurableSpace Ω] in
/-- The matrices with a nonzero determinant form a neighbourhood of each of
them, because the determinant is continuous. -/
theorem setOf_isUnit_det_mem_nhds {A : Matrix k k ℝ} (hA : IsUnit A.det) :
    {M : Matrix k k ℝ | IsUnit M.det} ∈ 𝓝 A := by
  have hopen : IsOpen {M : Matrix k k ℝ | IsUnit M.det} := by
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne_fun (Continuous.matrix_det continuous_id) continuous_const
  exact hopen.mem_nhds hA

/-- **The probability of drawing a singular design vanishes.** The conditional
probability, given the sample, that the resampled Gram matrix is singular
converges to zero in probability. -/
theorem regressionBootstrap_sampleGram_singular_tendstoInMeasure_zero
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInMeasure μ
      (fun n ω => (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))).real
        {ωs | ¬ IsUnit (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs)).det})
      atTop fun _ => 0 := by
  have hlim := tendstoInMeasure_measureReal_notMem_of_mem_nhds (fun _ _ => inferInstance)
    (regressionBootstrap_sampleGram_tendstoInBootstrapProbability h)
    (setOf_isUnit_det_mem_nhds (show IsUnit (popGram μ X).det from h.Q_nonsing))
  exact hlim

/-- **The scaled fluctuation of the resampled Gram matrix, times a vanishing
sequence, vanishes in bootstrap probability.** Write `Q*` for the resampled
Gram matrix and `Q̂` for the Gram matrix of the sample. If `c n` converges to
zero in probability, then each entry of `√(n + 1) (Q* - Q̂)`, multiplied by
`c n`, converges to zero in bootstrap probability. This is the form in which
"`√(n + 1) (Q* - Q̂)` is bounded in bootstrap probability" is used, and it is
where the fourth moments of the regressors enter. -/
theorem regressionBootstrap_sqrt_sampleGram_sub_mul_tendstoInBootstrapProbability_zero
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) (a b : k)
    {c : ℕ → Ω → ℝ} (hc : TendstoInMeasure μ c atTop fun _ => 0) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => Real.sqrt (n + 1 : ℝ) *
        (sampleGram (regressionBootstrapRegressorsFinSucc X n ω ωs) a b -
          sampleGram (stackRegressors X (n + 1) ω) a b) * c n ω)
      (fun _ => 0) := by
  have hF : Measurable fun z : (k → ℝ) × ℝ => z.1 a * z.1 b := by fun_prop
  have hY2 : Integrable (fun ω => (X 0 ω a * X 0 ω b) ^ 2) μ :=
    (h.toFeasibleHCMomentWLLNConditions.toFeasibleHCWeightWLLNConditions.quadWeight_integrable
      a b a b).congr (ae_of_all μ fun ω => by ring)
  refine (normalized_finSucc_resampleMean_mul_tendstoInBootstrapProbability_zero
    (Y := fun i ω => X i ω a * X i ω b) hY2 (h.joint_iIndep.comp (fun _ => _) fun _ => hF)
    (fun i => (h.joint_identDistrib i).comp hF) hc).congr (fun n ω ωs => ?_) fun _ => rfl
  have htoReal : ((Fintype.card (Fin (n + 1)) : ENNReal)⁻¹).toReal =
      (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [empiricalMean, htoReal]
  simp [sampleGram, Matrix.mul_apply, empiricalBootstrapResampleMean, stackRegressors,
    regressionBootstrapRegressorsFinSucc]

/-- **The resampled average of the scores converges in bootstrap probability to
zero**, because `E[e X] = 0`. -/
private theorem regressionBootstrap_sampleCrossMoment_tendstoInBootstrapProbability
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => sampleCrossMoment (regressionBootstrapRegressorsFinSucc X n ω ωs)
        (regressionBootstrapErrorsFinSucc e n ω ωs))
      (fun _ => 0) := by
  refine tendstoInBootstrapProbabilityIndexed_pi (fun _ _ => inferInstance) fun a => ?_
  have hint : Integrable (fun ω => e 0 ω * X 0 ω a) μ := by
    simpa using Integrable.eval h.int_cross a
  refine (regressionBootstrap_rowMoment_tendstoInBootstrapProbability h.joint_iIndep
    h.joint_identDistrib (F := fun z => z.2 * z.1 a) (by fun_prop) hint).congr
    (fun n ω ωs => ?_) fun _ => ?_
  · simp [sampleCrossMoment, Matrix.mulVec, dotProduct, mul_comm]
  · have h0 := congrFun h.orthogonality a
    rw [integral_apply h.int_cross a] at h0
    simpa using h0

/-- **The coefficient refitted on a resample is consistent.** The least squares
coefficient computed from the resampled rows converges in bootstrap probability
to `β`. It is zero at a singular resampled design.

The coefficient error is `(Q*⁻¹ Q* - 1) β + Q*⁻¹ ḡ*` at every design, with `Q*`
the resampled Gram matrix and `ḡ*` the resampled average of the scores. This is
a continuous function of `(Q*⁻¹, Q*, ḡ*)`, which converges to `(Q⁻¹, Q, 0)`. -/
theorem regressionBootstrapBetaFinSucc_tendstoInBootstrapProbability
    (h : IidRobustFeasibleHCMomentConditions μ X e y β) :
    TendstoInBootstrapProbabilityIndexed μ resampleLaw
      (fun n ω ωs => regressionBootstrapBetaFinSucc X y n ω ωs) (fun _ => β) := by
  have hP : ∀ (n : ℕ) (_ : Ω), IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))) := fun _ _ => inferInstance
  have hQ : IsUnit (popGram μ X).det := h.Q_nonsing
  have hjoint := (regressionBootstrap_sampleGramInv_tendstoInBootstrapProbability h).prodMk hP
    ((regressionBootstrap_sampleGram_tendstoInBootstrapProbability h).prodMk hP
      (regressionBootstrap_sampleCrossMoment_tendstoInBootstrapProbability h))
  have hcont : Continuous fun p : Matrix k k ℝ × Matrix k k ℝ × (k → ℝ) =>
      β + ((p.1 * p.2.1 - 1) *ᵥ β + p.1 *ᵥ p.2.2) := by fun_prop
  refine (hjoint.continuousAt_const_comp hP hcont.continuousAt).congr (fun n ω ωs => ?_)
    fun _ => ?_
  · rw [← regressionBootstrapBetaFinSucc_sub_beta_eq_sampleGramInv_score_add_remainder X e y β
      h.model n ω ωs]
    abel
  · simp [Matrix.nonsing_inv_mul _ hQ]

end HansenEconometrics
