import HansenEconometrics.Chapter10Bootstrap.WLLN

/-!
# Chapter 10 — Convergence in bootstrap probability: algebra and exceptional events

Reusable helpers that extend the `TendstoInBootstrapProbabilityIndexed` API of
`Chapter10Bootstrap/WLLN.lean`. They are not numbered results of the textbook
and have no regression content.

A bootstrap statistic `Zstar n` converges in bootstrap probability to `Z` when,
for every `η > 0`, the conditional probability that it is at least `η` away
from `Z` converges to zero in probability over the sample.

* `tendstoInBootstrapProbabilityIndexed_pi`: a vector converges in bootstrap
  probability if each of its finitely many coordinates does.
* `TendstoInBootstrapProbabilityIndexed.congr_off`: the limit is unaffected by
  changing the statistic on bootstrap events whose conditional probability
  vanishes in probability. This is how exceptional draws, such as singular
  designs, are set aside.
* `tendstoInMeasure_measureReal_notMem_of_mem_nhds`: a statistic that converges
  in bootstrap probability to a constant leaves a neighbourhood of that constant
  with vanishing conditional probability.
* `TendstoInBootstrapProbabilityIndexed.mul`,
  `tendstoInBootstrapProbabilityIndexed_finset_sum`,
  `tendstoInBootstrapProbabilityIndexed_matrix`,
  `tendstoInBootstrapProbabilityIndexed_of_tendsto`: products, finite sums,
  matrices read entry by entry, and nonrandom sequences.
* `normalized_finSucc_resampleMean_mul_tendstoInBootstrapProbability_zero`: for
  the ordinary bootstrap of a mean, with independent and identically
  distributed observations and a finite second moment, `√N (Ȳ* - Ȳ)` times a
  sequence that vanishes in probability vanishes in bootstrap probability.
  This one is about the uniform resampling law, not a general bootstrap law.
  Its proof is a conditional Chebyshev inequality, kept as a private lemma: a
  statistic whose conditional second moment is bounded by a sequence that
  vanishes in probability converges to zero in bootstrap probability.
-/

open MeasureTheory ProbabilityTheory Filter Topology
-- Distances between matrices use the entrywise norm, as elsewhere in the library.
open scoped Matrix.Norms.Elementwise

namespace HansenEconometrics

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Ωboot : ℕ → Type*} [∀ n, MeasurableSpace (Ωboot n)]
  {Pstar : ∀ n, Ω → Measure (Ωboot n)}

/-- **A vector converges in bootstrap probability if each coordinate does.**
The index set is finite and the distance on vectors is the largest coordinate
distance. -/
theorem tendstoInBootstrapProbabilityIndexed_pi {β : Type*} [Fintype β] {X : β → Type*}
    [∀ b, PseudoMetricSpace (X b)] {Sstar : ∀ n, Ω → Ωboot n → ∀ b, X b}
    {c : Ω → ∀ b, X b} (hPstar : ∀ n ω, IsFiniteMeasure (Pstar n ω))
    (h : ∀ b, TendstoInBootstrapProbabilityIndexed μ Pstar
      (fun n ω ωs => Sstar n ω ωs b) fun ω => c ω b) :
    TendstoInBootstrapProbabilityIndexed μ Pstar Sstar c := by
  refine tendstoInBootstrapProbabilityIndexed_of_tail_bound
    (bound := fun η n ω => ∑ b, bootstrapTailProbIndexed Pstar
      (fun n ω ωs => Sstar n ω ωs b) (fun ω => c ω b) η n ω)
    (fun η hη => tendstoInMeasure_finset_sum_zero_real Finset.univ fun b _ => h b η hη)
    fun η hη n ω => ?_
  haveI := hPstar n ω
  -- A vector is at distance at least `η` only if some coordinate is.
  refine (measureReal_mono fun ωs hωs => ?_).trans (measureReal_iUnion_fintype_le _)
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hnot
  exact absurd hωs (not_le.2 ((dist_pi_lt_iff hη).2 hnot))

/-- **Exceptional bootstrap events do not affect a limit in bootstrap
probability.** If `Zstar' n` equals `Zstar n` outside an event `B n ω` of the
resampling space, and the conditional probability of `B n ω` converges to zero
in probability, then `Zstar'` has the same limit in bootstrap probability as
`Zstar`. The events may depend on the sample. -/
theorem TendstoInBootstrapProbabilityIndexed.congr_off [PseudoMetricSpace E]
    {Zstar Zstar' : ∀ n, Ω → Ωboot n → E} {Z : Ω → E} {B : ∀ n, Ω → Set (Ωboot n)}
    (hPstar : ∀ n ω, IsFiniteMeasure (Pstar n ω))
    (hZ : TendstoInBootstrapProbabilityIndexed μ Pstar Zstar Z)
    (hB : TendstoInMeasure μ (fun n ω => (Pstar n ω).real (B n ω)) atTop fun _ => 0)
    (heq : ∀ n ω ωs, ωs ∉ B n ω → Zstar' n ω ωs = Zstar n ω ωs) :
    TendstoInBootstrapProbabilityIndexed μ Pstar Zstar' Z := by
  refine tendstoInBootstrapProbabilityIndexed_of_tail_bound
    (bound := fun η n ω =>
      bootstrapTailProbIndexed Pstar Zstar Z η n ω + (Pstar n ω).real (B n ω))
    (fun η hη => TendstoInMeasure.add_zero_real (hZ η hη) hB) fun η _ n ω => ?_
  haveI := hPstar n ω
  -- A draw at which `Zstar'` is far from `Z` is in `B`, or `Zstar` is far there too.
  refine (measureReal_mono fun ωs hωs => ?_).trans (measureReal_union_le _ _)
  by_cases hmem : ωs ∈ B n ω
  · exact Or.inr hmem
  · exact Or.inl (by simpa only [Set.mem_setOf_eq, heq n ω ωs hmem] using hωs)

/-- **A statistic that converges in bootstrap probability to a constant leaves
each neighbourhood of it with vanishing probability.** If `Zstar n` converges
in bootstrap probability to `c` and `U` is a neighbourhood of `c`, then the
conditional probability that `Zstar n` is outside `U` converges to zero in
probability. -/
theorem tendstoInMeasure_measureReal_notMem_of_mem_nhds [PseudoMetricSpace E]
    {Zstar : ∀ n, Ω → Ωboot n → E} {c : E} {U : Set E}
    (hPstar : ∀ n ω, IsFiniteMeasure (Pstar n ω))
    (hZ : TendstoInBootstrapProbabilityIndexed μ Pstar Zstar fun _ => c) (hU : U ∈ 𝓝 c) :
    TendstoInMeasure μ (fun n ω => (Pstar n ω).real {ωs | Zstar n ω ωs ∉ U}) atTop
      fun _ => 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine tendstoInMeasure_zero_of_nonneg_le (fun _ _ => measureReal_nonneg) (fun n ω => ?_)
    (hZ δ hδ)
  haveI := hPstar n ω
  refine measureReal_mono fun ωs hωs => ?_
  by_contra hlt
  exact hωs (hball (Metric.mem_ball.2 (not_le.1 hlt)))

/-- **Conditional Chebyshev inequality, as a limit.** A real bootstrap statistic
whose conditional second moment is at most `u n`, where `u n` converges to zero
in probability, converges to zero in bootstrap probability. -/
private theorem tendstoInBootstrapProbabilityIndexed_zero_of_integral_sq_le
    {Zstar : ∀ n, Ω → Ωboot n → ℝ} {u : ℕ → Ω → ℝ}
    (hPstar : ∀ n ω, IsFiniteMeasure (Pstar n ω))
    (hint : ∀ n ω, Integrable (fun ωs => Zstar n ω ωs ^ 2) (Pstar n ω))
    (hle : ∀ n ω, ∫ ωs, Zstar n ω ωs ^ 2 ∂Pstar n ω ≤ u n ω)
    (hu : TendstoInMeasure μ u atTop fun _ => 0) :
    TendstoInBootstrapProbabilityIndexed μ Pstar Zstar fun _ => 0 := by
  refine tendstoInBootstrapProbabilityIndexed_of_tail_bound
    (bound := fun η n ω => (η ^ 2)⁻¹ * u n ω)
    (fun η _ => TendstoInMeasure.const_mul_zero_real _ hu) fun η hη n ω => ?_
  haveI := hPstar n ω
  -- Markov's inequality for the square.
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (Pstar n ω) fun ωs => sq_nonneg (Zstar n ω ωs)) (hint n ω) (η ^ 2)
  have hsub : (Pstar n ω).real {ωs | η ≤ dist (Zstar n ω ωs) 0} ≤
      (Pstar n ω).real {ωs | η ^ 2 ≤ Zstar n ω ωs ^ 2} := by
    refine measureReal_mono fun ωs hωs => ?_
    rw [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hωs
    rw [Set.mem_setOf_eq, ← sq_abs (Zstar n ω ωs)]
    exact pow_le_pow_left₀ hη.le hωs 2
  have hη2 : 0 < η ^ 2 := by positivity
  change (Pstar n ω).real {ωs | η ≤ dist (Zstar n ω ωs) 0} ≤ (η ^ 2)⁻¹ * u n ω
  rw [inv_mul_eq_div, le_div_iff₀' hη2]
  exact (mul_le_mul_of_nonneg_left hsub hη2.le).trans (hmarkov.trans (hle n ω))

/-- A nonrandom convergent sequence converges in bootstrap probability to its
limit, whatever the bootstrap laws are: once the sequence is within `η` of the
limit, the event of a deviation of at least `η` is empty. -/
theorem tendstoInBootstrapProbabilityIndexed_of_tendsto [PseudoMetricSpace E]
    {r : ℕ → E} {c : E} (hr : Tendsto r atTop (𝓝 c)) :
    TendstoInBootstrapProbabilityIndexed μ Pstar (fun n _ _ => r n) fun _ => c := by
  intro η hη
  refine (tendstoInMeasure_const_of_tendsto (μ := μ)
    (tendsto_const_nhds (x := (0 : ℝ)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [Metric.tendsto_nhds.1 hr η hη] with n hn
  exact ae_of_all μ fun ω => by simp [bootstrapTailProbIndexed, not_le.2 hn]

/-- **Products.** If two real bootstrap statistics converge in bootstrap
probability to the constants `a` and `b`, their product converges in bootstrap
probability to `a * b`. -/
theorem TendstoInBootstrapProbabilityIndexed.mul
    {Xstar Ystar : ∀ n, Ω → Ωboot n → ℝ} {a b : ℝ}
    (hPstar : ∀ n ω, IsProbabilityMeasure (Pstar n ω))
    (hX : TendstoInBootstrapProbabilityIndexed μ Pstar Xstar fun _ => a)
    (hY : TendstoInBootstrapProbabilityIndexed μ Pstar Ystar fun _ => b) :
    TendstoInBootstrapProbabilityIndexed μ Pstar
      (fun n ω ωs => Xstar n ω ωs * Ystar n ω ωs) fun _ => a * b :=
  (hX.prodMk hPstar hY).continuousAt_const_comp hPstar (g := fun p : ℝ × ℝ => p.1 * p.2)
    continuous_mul.continuousAt

/-- **Finite sums.** If each of finitely many bootstrap statistics converges in
bootstrap probability to a constant, their sum converges in bootstrap
probability to the sum of the constants. -/
theorem tendstoInBootstrapProbabilityIndexed_finset_sum {ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) {Zstar : ι → ∀ n, Ω → Ωboot n → E} {c : ι → E}
    (hPstar : ∀ n ω, IsProbabilityMeasure (Pstar n ω))
    (h : ∀ i ∈ s, TendstoInBootstrapProbabilityIndexed μ Pstar (Zstar i) fun _ => c i) :
    TendstoInBootstrapProbabilityIndexed μ Pstar
      (fun n ω ωs => ∑ i ∈ s, Zstar i n ω ωs) fun _ => ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      tendstoInBootstrapProbabilityIndexed_of_tendsto (μ := μ) (Pstar := Pstar)
        (tendsto_const_nhds (x := (0 : E)))
  | insert i s hi ih =>
    have hsum := (h i (Finset.mem_insert_self i s)).add hPstar
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hsum

/-- **Matrices, entry by entry.** A matrix of bootstrap statistics converges in
bootstrap probability if each entry does. The distance between matrices is the
largest entrywise distance. -/
theorem tendstoInBootstrapProbabilityIndexed_matrix {m n : Type*} [Fintype m] [Fintype n]
    {Mstar : ∀ N, Ω → Ωboot N → Matrix m n ℝ} {M : Ω → Matrix m n ℝ}
    (hPstar : ∀ N ω, IsFiniteMeasure (Pstar N ω))
    (h : ∀ i j, TendstoInBootstrapProbabilityIndexed μ Pstar
      (fun N ω ωs => Mstar N ω ωs i j) fun ω => M ω i j) :
    TendstoInBootstrapProbabilityIndexed μ Pstar Mstar M :=
  tendstoInBootstrapProbabilityIndexed_pi (X := fun _ : m => n → ℝ) hPstar fun i =>
    tendstoInBootstrapProbabilityIndexed_pi (X := fun _ : n => ℝ) hPstar fun j => h i j

/-- **The scaled fluctuation of a resampled mean, times a vanishing sequence,
vanishes in bootstrap probability.** Let `Y i` be independent and identically
distributed with a finite second moment, let `Ȳ` be the mean of the first
`n + 1` observations and `Ȳ*` the mean of `n + 1` draws with replacement from
them. If `c n` converges to zero in probability, then `√(n + 1) (Ȳ* - Ȳ) c n`
converges to zero in bootstrap probability. This is the form in which "the
scaled fluctuation is bounded in bootstrap probability" is used.

The conditional second moment of `√(n + 1) (Ȳ* - Ȳ)` is at most the sample
second moment of `Y`, which converges in probability by the law of large
numbers. The rest is the conditional Chebyshev inequality. -/
theorem normalized_finSucc_resampleMean_mul_tendstoInBootstrapProbability_zero
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY : Integrable (fun ω => Y 0 ω ^ 2) μ)
    (hindep : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    {c : ℕ → Ω → ℝ} (hc : TendstoInMeasure μ c atTop fun _ => 0) :
    TendstoInBootstrapProbabilityIndexed μ
      (fun n _ => uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))))
      (fun n ω ωs => Real.sqrt (n + 1 : ℝ) *
        (empiricalBootstrapResampleMean (fun i : Fin (n + 1) => Y i.val ω) (fun ωs t => ωs t) ωs -
          empiricalMean (fun i : Fin (n + 1) => Y i.val ω)) * c n ω)
      (fun _ => 0) := by
  -- The sample second moment of the first `n + 1` observations converges.
  have hw : TendstoInMeasure μ
      (fun n ω => ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), Y i ω ^ 2) atTop
      fun _ => ∫ ω, Y 0 ω ^ 2 ∂μ := fun ε hε =>
    (tendstoInMeasure_wlln (fun i ω => Y i ω ^ 2) hY
      (fun i j hij => (hindep.indepFun hij).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2))
      (fun i => (hident i).comp (measurable_id.pow_const 2)) ε hε).comp (tendsto_add_atTop_nat 1)
  have hu := TendstoInMeasure.mul_limits_real hw (TendstoInMeasure.mul_zero_real hc hc)
  rw [mul_zero] at hu
  refine tendstoInBootstrapProbabilityIndexed_zero_of_integral_sq_le (fun _ _ => inferInstance)
    (fun _ _ => .of_finite) (fun n ω => ?_) hu
  -- The conditional second moment, by the Marcinkiewicz bound for a resampled mean.
  have hle := integral_sq_finSucc_resampleMean_sub_empiricalMean_le_marcinkiewicz Y n ω
  have hn : (0 : ℝ) < n + 1 := by positivity
  calc ∫ ωs, (Real.sqrt (n + 1 : ℝ) *
          (empiricalBootstrapResampleMean (fun i : Fin (n + 1) => Y i.val ω) (fun ωs t => ωs t) ωs -
            empiricalMean (fun i : Fin (n + 1) => Y i.val ω)) * c n ω) ^ 2
        ∂uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1)))
      = ((n + 1 : ℝ) * c n ω ^ 2) *
          ∫ ωs, (empiricalBootstrapResampleMean (fun i : Fin (n + 1) => Y i.val ω)
              (fun ωs t => ωs t) ωs - empiricalMean (fun i : Fin (n + 1) => Y i.val ω)) ^ 2
            ∂uniformOn (Set.univ : Set (Fin (n + 1) → Fin (n + 1))) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ωs => ?_)
        simp only [mul_pow, Real.sq_sqrt hn.le]
        ring
    _ ≤ ((n + 1 : ℝ) * c n ω ^ 2) * marcinkiewiczWLLNStatisticNat Y 2 (n + 1) ω :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), Y i ω ^ 2) * (c n ω * c n ω) := by
        have h1 : (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹) ^ 2 = (n + 1 : ℝ)⁻¹ := by field_simp
        simp only [marcinkiewiczWLLNStatisticNat, sq_abs, Nat.cast_add, Nat.cast_one, smul_eq_mul]
        linear_combination (c n ω ^ 2 * ∑ i ∈ Finset.range (n + 1), Y i ω ^ 2) * h1

end HansenEconometrics
