import HansenEconometrics.Chapter10Bootstrap.WeakDistribution
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UrysohnsBounded

/-!
# Chapter 10 — Slutsky's theorem and the delta method for the bootstrap

Reusable results for the indexed bootstrap weak-convergence layer. The first
two are not numbered results of the textbook; the third is Hansen Theorem 10.6.

Let `Zstar n` be a bootstrap statistic whose bootstrap law converges weakly in
probability to the law of `Z`, and let `Sstar n` be a second bootstrap
statistic that converges in bootstrap probability to a constant `c`.

* `tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const`: this is
  Slutsky's theorem. If `g` is measurable and continuous at every point
  `(z, c)`, the bootstrap law of `g (Zstar n, Sstar n)` converges weakly in
  probability to the law of `g (Z, c)`. Division by a statistic that converges
  to a nonzero constant is the leading case. Its proof first shows that the
  bootstrap laws of `Zstar n` are tight in probability: for every `η > 0`
  there is a compact set outside which the bootstrap mass is at most `η` plus
  a term that vanishes in probability. That step is kept as a private lemma.
* `TendstoInBootstrapWeakDistributionIndexed.tendstoInBootstrapProbabilityIndexed_const`:
  convergence in bootstrap distribution to a constant is convergence in
  bootstrap probability.
* `chapter10_indexed_bootstrap_delta_method_of_hasStrictFDerivAt`: the
  bootstrap delta method. If `That n` is consistent for `θ`, the bootstrap law
  of `a n • (Tstar n - That n)` converges weakly in probability to the law of
  `Z` with `a n → ∞`, and `g` is strictly differentiable at `θ` with derivative
  `g'` (continuous differentiability at `θ` is enough), then the bootstrap law
  of `a n • (g (Tstar n) - g (That n))` converges weakly in probability to the
  law of `g' Z`. It is two applications of Slutsky's theorem.

`TendstoInBootstrapWeakDistributionIndexed.of_bootstrap_dist_tendsto_zero_tight`
and `chapter10_indexed_bootstrap_weakDistribution_prod_const_of_probability_tight`
reach a similar conclusion from a premise that asks for one compact set
outside which the bootstrap mass vanishes in probability. A limit with
unbounded support, such as a normal limit, does not satisfy that premise. The
results here derive the tightness that is needed from the weak convergence
itself, in a space whose closed balls are compact.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace HansenEconometrics

variable {Ω Ωlim E E' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωlim]
  {Ωboot : ℕ → Type*} [∀ n, MeasurableSpace (Ωboot n)]
  {μ : Measure Ω} {ν : Measure Ωlim} {Pstar : ∀ n, Ω → Measure (Ωboot n)}

section Helpers

variable {Ωs : Type*} [MeasurableSpace Ωs] {P : Measure Ωs}

/-- Two functions bounded by `M` that are within `ε` of each other outside an
event `A` have integrals within `ε + 2 M P(A)` of each other. -/
private theorem abs_integral_sub_integral_le [IsProbabilityMeasure P] {u v : Ωs → ℝ}
    {M ε : ℝ} {A : Set Ωs} (hu : Measurable u) (hv : Measurable v)
    (hMu : ∀ ω, |u ω| ≤ M) (hMv : ∀ ω, |v ω| ≤ M) (hA : MeasurableSet A) (hε : 0 ≤ ε)
    (h : ∀ ω, ω ∉ A → |u ω - v ω| ≤ ε) :
    |∫ ω, u ω ∂P - ∫ ω, v ω ∂P| ≤ ε + 2 * M * P.real A := by
  have hui : Integrable u P := Integrable.of_bound hu.aestronglyMeasurable M (ae_of_all _ hMu)
  have hvi : Integrable v P := Integrable.of_bound hv.aestronglyMeasurable M (ae_of_all _ hMv)
  have hind : Integrable (A.indicator fun _ => (1 : ℝ)) P := (integrable_const 1).indicator hA
  have hbound : ∀ ω, |u ω - v ω| ≤ ε + 2 * M * A.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      linarith [abs_sub (u ω) (v ω), hMu ω, hMv ω]
    · rw [Set.indicator_of_notMem hω]
      linarith [h ω hω]
  calc |∫ ω, u ω ∂P - ∫ ω, v ω ∂P| = |∫ ω, (u ω - v ω) ∂P| := by rw [integral_sub hui hvi]
    _ ≤ ∫ ω, |u ω - v ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε + 2 * M * A.indicator (fun _ => (1 : ℝ)) ω) ∂P :=
        integral_mono (hui.sub hvi).abs ((integrable_const ε).add (hind.const_mul _)) hbound
    _ = ε + 2 * M * P.real A := by
        rw [integral_add (integrable_const ε) (hind.const_mul _), integral_const_mul,
          integral_indicator_const _ hA]
        simp

/-- Markov's inequality at level one: an event on which a nonnegative
integrable function is at least `1` has probability at most its integral. The
event need not be measurable. -/
private theorem measureReal_le_integral [IsFiniteMeasure P] {A : Set Ωs} {u : Ωs → ℝ}
    (hu : Integrable u P) (h1 : ∀ ω ∈ A, 1 ≤ u ω) (h0 : ∀ ω, 0 ≤ u ω) :
    P.real A ≤ ∫ ω, u ω ∂P := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all P h0) hu 1
  rw [one_mul] at h
  exact (measureReal_mono h1).trans h

/-- A real sequence that is bounded, for every `a > 0`, by `a` plus a sequence
that converges to zero in probability, converges to zero in probability. -/
private theorem tendstoInMeasure_zero_of_abs_le_add {D : ℕ → Ω → ℝ}
    (h : ∀ a : ℝ, 0 < a → ∃ W : ℕ → Ω → ℝ,
      TendstoInMeasure μ W atTop (fun _ => 0) ∧ ∀ n ω, |D n ω| ≤ a + W n ω) :
    TendstoInMeasure μ D atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨W, hW, hle⟩ := h (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInMeasure_iff_dist.1 hW (ε / 2) (half_pos hε)) (fun _ => zero_le _)
    fun n => measure_mono fun ω hω => ?_
  rw [Set.mem_setOf_eq, Real.dist_eq, sub_zero] at hω ⊢
  linarith [hle n ω, le_abs_self (W n ω)]

end Helpers

section Tightness

variable [PseudoMetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [IsProbabilityMeasure ν] {Zstar : ∀ n, Ω → Ωboot n → E} {Z : Ωlim → E}

/-- **Weak convergence of the bootstrap law gives tightness in probability.**
For every `η > 0` there are a compact, closed set `K` and a sequence `W n` that
converges to zero in probability such that the bootstrap probability that
`Zstar n` falls outside `K` is at most `η + W n`.

The set is a closed ball that carries all but `η` of the limit law. A
continuous function that is `1` on a smaller ball and `0` outside the set,
supplied by Urysohn's lemma, turns the weak convergence into this bound. -/
private theorem exists_isCompact_bootstrap_tail_le
    (hZ : TendstoInBootstrapWeakDistributionIndexed μ Pstar Zstar ν Z)
    (hPstar : ∀ n ω, IsProbabilityMeasure (Pstar n ω))
    (hZstar : ∀ n ω, Measurable (Zstar n ω)) (hZm : AEMeasurable Z ν)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ IsClosed K ∧ ∃ W : ℕ → Ω → ℝ,
      TendstoInMeasure μ W atTop (fun _ => 0) ∧
        ∀ n ω, (Pstar n ω).real {ωs | Zstar n ω ωs ∉ K} ≤ η + W n ω := by
  obtain ⟨ωl⟩ := nonempty_of_isProbabilityMeasure ν
  haveI : IsProbabilityMeasure (ν.map Z) := Measure.isProbabilityMeasure_map hZm
  -- A closed ball around `Z ωl` that carries all but `η` of the limit law.
  have hballs : Tendsto (fun R : ℕ => (ν.map Z).real (Metric.closedBall (Z ωl) R)) atTop
      (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := ν.map Z)
      (s := fun R : ℕ => Metric.closedBall (Z ωl) (R : ℝ))
      fun a b hab => Metric.closedBall_subset_closedBall (Nat.cast_le.2 hab)
    rw [Metric.iUnion_closedBall_nat, measure_univ] at h
    simpa using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  obtain ⟨R, hR⟩ := (hballs.eventually_const_lt (show 1 - η < 1 by linarith)).exists
  -- A test function with values in `[0, 1]` that is `1` on that ball and `0`
  -- outside the open ball of radius `R + 1`, and its integral under the limit law.
  obtain ⟨b, hb0, hb1, hb01⟩ := exists_bounded_zero_one_of_closed
    (s := (Metric.ball (Z ωl) ((R : ℝ) + 1))ᶜ) (t := Metric.closedBall (Z ωl) (R : ℝ))
    Metric.isOpen_ball.isClosed_compl Metric.isClosed_closedBall
    (Set.disjoint_left.2 fun _ hz hz' => hz (Metric.closedBall_subset_ball (lt_add_one _) hz'))
  have hlim : 1 - η < ∫ ωl, b (Z ωl) ∂ν := by
    rw [← integral_map hZm b.continuous.aestronglyMeasurable]
    exact hR.trans_le (measureReal_le_integral (b.integrable _)
      (fun z hz => (hb1 hz).ge) fun z => (hb01 z).1)
  refine ⟨Metric.closedBall (Z ωl) (R + 1), isCompact_closedBall _ _, Metric.isClosed_closedBall,
    fun n ω => ∫ ωl, b (Z ωl) ∂ν - bootstrapBoundedContinuousIntegralIndexed Pstar Zstar b n ω,
    ?_, fun n ω => ?_⟩
  · -- The bootstrap integral of the test function converges in probability.
    have h := TendstoInMeasure.neg_zero_real (TendstoInMeasure.sub_limit_zero_real (hZ b))
    simpa only [neg_sub] using h
  · -- Outside the larger ball the test function vanishes.
    haveI := hPstar n ω
    have hint : Integrable (fun ωs => b (Zstar n ω ωs)) (Pstar n ω) :=
      (b.integrable _).comp_measurable (hZstar n ω)
    have hzero : ∀ z, z ∉ Metric.closedBall (Z ωl) ((R : ℝ) + 1) → b z = 0 := fun z hz =>
      hb0 (Set.mem_compl fun hball => hz (Metric.ball_subset_closedBall hball))
    have h1 := measureReal_le_integral (P := Pstar n ω)
      (A := {ωs | Zstar n ω ωs ∉ Metric.closedBall (Z ωl) (R + 1)})
      (u := fun ωs => 1 - b (Zstar n ω ωs)) ((integrable_const (1 : ℝ)).sub hint)
      (fun ωs hωs => by simp only [hzero _ hωs, sub_zero, le_refl])
      (fun ωs => sub_nonneg.2 (hb01 _).2)
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at h1
    change _ ≤ η + (∫ ωl, b (Z ωl) ∂ν - ∫ ωs, b (Zstar n ω ωs) ∂(Pstar n ω))
    linarith

end Tightness

section Slutsky

variable [PseudoMetricSpace E] [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [PseudoMetricSpace E'] [MeasurableSpace E'] [OpensMeasurableSpace E']
  [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
  [IsProbabilityMeasure ν] {Zstar : ∀ n, Ω → Ωboot n → E} {Sstar : ∀ n, Ω → Ωboot n → E'}
  {Z : Ωlim → E} {c : E'} {g : E × E' → F}

/-- **Slutsky's theorem for convergence in bootstrap distribution.** Suppose
the bootstrap law of `Zstar n` converges weakly in probability to the law of
`Z`, and `Sstar n` converges in bootstrap probability to the constant `c`. If
`g` is measurable and continuous at every point `(z, c)`, then the bootstrap
law of `g (Zstar n, Sstar n)` converges weakly in probability to the law of
`g (Z, c)`.

`g` need not be continuous elsewhere, so division by a statistic that converges
to a nonzero constant is covered. The space of `Zstar` must have compact closed
balls, as `ℝ^k` does. `hPstar`, `hZstar`, `hSstar` and `hZm` are regularity
conditions. -/
theorem tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const
    (hZ : TendstoInBootstrapWeakDistributionIndexed μ Pstar Zstar ν Z)
    (hS : TendstoInBootstrapProbabilityIndexed μ Pstar Sstar fun _ => c)
    (hPstar : ∀ n ω, IsProbabilityMeasure (Pstar n ω))
    (hZstar : ∀ n ω, Measurable (Zstar n ω)) (hSstar : ∀ n ω, Measurable (Sstar n ω))
    (hZm : AEMeasurable Z ν) (hg : Measurable g) (hgc : ∀ z, ContinuousAt g (z, c)) :
    TendstoInBootstrapWeakDistributionIndexed μ Pstar
      (fun n ω ωs => g (Zstar n ω ωs, Sstar n ω ωs)) ν fun ωl => g (Z ωl, c) := by
  -- With `Sstar` replaced by its limit `c`, this is the continuous mapping theorem.
  have hgc' : Continuous fun z => g (z, c) := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z : E => (z, c)) (hgc z)
      (continuous_id.prodMk continuous_const).continuousAt
  refine (chapter10_indexed_bootstrap_continuous_mapping_distribution hZ
    hgc').of_integral_difference_zero fun f => tendstoInMeasure_zero_of_abs_le_add fun a ha => ?_
  -- It remains to show that the replacement changes each bootstrap integral by
  -- at most `a` plus a term that vanishes in probability. Take a compact set
  -- that carries most of the bootstrap mass of `Zstar`.
  obtain ⟨K, hK, hKclosed, W, hW, hKW⟩ := exists_isCompact_bootstrap_tail_le hZ hPstar hZstar hZm
    (η := a / (4 * (‖f‖ + 1))) (by positivity)
  -- Near the compact set `K × {c}` the function `f ∘ g` is uniformly continuous.
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ z ∈ K, ∀ s, dist s c < δ →
      |f (g (z, s)) - f (g (z, c))| ≤ a / 2 := by
    have hunif := (hK.prod isCompact_singleton).uniformContinuousAt_of_continuousAt
      (fun p : E × E' => f (g p)) (s := K ×ˢ {c})
      (fun p hp => by
        obtain ⟨z, s⟩ := p
        obtain rfl : s = c := hp.2
        exact f.continuous.continuousAt.comp (hgc z))
      (Metric.dist_mem_uniformity (half_pos ha))
    obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 hunif
    refine ⟨δ, hδ, fun z hz s hs => ?_⟩
    have hclose : dist (f (g (z, c))) (f (g (z, s))) < a / 2 :=
      @h (z, c) (z, s) (by simpa [Prod.dist_eq, dist_comm] using hs) ⟨hz, rfl⟩
    rw [← Real.dist_eq, dist_comm]
    exact hclose.le
  refine ⟨fun n ω => 2 * ‖f‖ *
      (W n ω + bootstrapTailProbIndexed Pstar Sstar (fun _ => c) δ n ω),
    TendstoInMeasure.const_mul_zero_real _ (TendstoInMeasure.add_zero_real hW (hS δ hδ)),
    fun n ω => ?_⟩
  haveI := hPstar n ω
  -- Outside the event that `Zstar` leaves `K` or `Sstar` is far from `c`, the
  -- two integrands are within `a / 2` of each other.
  have hint := abs_integral_sub_integral_le (P := Pstar n ω)
    (u := fun ωs => f (g (Zstar n ω ωs, Sstar n ω ωs)))
    (v := fun ωs => f (g (Zstar n ω ωs, c))) (M := ‖f‖) (ε := a / 2)
    (A := {ωs | Zstar n ω ωs ∉ K} ∪ {ωs | δ ≤ dist (Sstar n ω ωs) c})
    (f.continuous.measurable.comp (hg.comp ((hZstar n ω).prodMk (hSstar n ω))))
    (f.continuous.measurable.comp (hg.comp ((hZstar n ω).prodMk measurable_const)))
    (fun ωs => f.norm_coe_le_norm _) (fun ωs => f.norm_coe_le_norm _)
    ((hKclosed.measurableSet.compl.preimage (hZstar n ω)).union
      (measurableSet_le measurable_const
        ((continuous_id.dist continuous_const).measurable.comp (hSstar n ω))))
    (half_pos ha).le
    (fun ωs hωs => hδK _ (not_not.1 fun hz => hωs (Or.inl hz)) _
      (not_le.1 fun hs => hωs (Or.inr hs)))
  have hA := measureReal_union_le (μ := Pstar n ω) {ωs | Zstar n ω ωs ∉ K}
    {ωs | δ ≤ dist (Sstar n ω ωs) c}
  have hKn := hKW n ω
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  have hη : 2 * ‖f‖ * (a / (4 * (‖f‖ + 1))) ≤ a / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hmul : 2 * ‖f‖ * (Pstar n ω).real
        ({ωs | Zstar n ω ωs ∉ K} ∪ {ωs | δ ≤ dist (Sstar n ω ωs) c}) ≤
      2 * ‖f‖ * (a / (4 * (‖f‖ + 1)) + W n ω +
        bootstrapTailProbIndexed Pstar Sstar (fun _ => c) δ n ω) :=
    mul_le_mul_of_nonneg_left (hA.trans (add_le_add hKn (le_of_eq rfl))) (by positivity)
  simp only [bootstrapBoundedContinuousIntegralIndexed]
  linarith

end Slutsky

section ConstantLimit

variable [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Zstar : ∀ n, Ω → Ωboot n → E} {c : E}

/-- **Convergence in bootstrap distribution to a constant is convergence in
bootstrap probability.** -/
theorem TendstoInBootstrapWeakDistributionIndexed.tendstoInBootstrapProbabilityIndexed_const
    (hZ : TendstoInBootstrapWeakDistributionIndexed μ Pstar Zstar ν fun _ => c)
    (hPstar : ∀ n ω, IsProbabilityMeasure (Pstar n ω))
    (hZstar : ∀ n ω, Measurable (Zstar n ω)) :
    TendstoInBootstrapProbabilityIndexed μ Pstar Zstar fun _ => c := by
  intro ε hε
  -- A test function with values in `[0, 1]` that is `0` at `c` and `1` at
  -- distance `ε` or more from `c`.
  obtain ⟨b, hb0, hb1, hb01⟩ := exists_bounded_zero_one_of_closed
    (s := Metric.closedBall c (ε / 2)) (t := (Metric.ball c ε)ᶜ) Metric.isClosed_closedBall
    Metric.isOpen_ball.isClosed_compl
    (Set.disjoint_left.2 fun _ hz hz' =>
      hz' (Metric.closedBall_subset_ball (half_lt_self hε) hz))
  have hbc : b c = 0 := hb0 (Metric.mem_closedBall_self (half_pos hε).le)
  have hlim : TendstoInMeasure μ
      (fun n ω => bootstrapBoundedContinuousIntegralIndexed Pstar Zstar b n ω) atTop
      fun _ => 0 := by
    simpa [hbc] using hZ b
  -- Its bootstrap integral bounds the tail probability and vanishes in probability.
  refine tendstoInMeasure_zero_of_nonneg_le (fun _ _ => measureReal_nonneg) (fun n ω => ?_) hlim
  haveI := hPstar n ω
  exact measureReal_le_integral ((b.integrable _).comp_measurable (hZstar n ω))
    (fun ωs hωs => (hb1 (Set.mem_compl fun hball => (Metric.mem_ball.1 hball).not_ge hωs)).ge)
    fun ωs => (hb01 _).1

end ConstantLimit

section DeltaMethod

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure ν]
  {g : E → F} {g' : E →L[ℝ] F} {θ : E} {a : ℕ → ℝ}
  {That : ℕ → Ω → E} {Tstar : ∀ n, Ω → Ωboot n → E} {Z : Ωlim → E}

/-- **Bootstrap delta method** (Hansen Theorem 10.6). Let the estimator
`That n` converge in probability to `θ`, let the bootstrap law of
`a n • (Tstar n - That n)` converge weakly in probability to the law of `Z`,
with `a n → ∞`, and let `g` be strictly differentiable at `θ` with derivative
`g'`. Then the bootstrap law of `a n • (g (Tstar n) - g (That n))` converges
weakly in probability to the law of `g' Z`.

A function that is continuously differentiable at `θ` is strictly
differentiable there (`hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt`), so
this covers Hansen's hypothesis. Strict differentiability is what the proof
uses: the linear approximation
`g x - g y = g' (x - y) + o(‖x - y‖)` holds for `x` and `y` both near `θ`, and
here `x = Tstar n` and `y = That n`, neither of which is `θ`.

`ha0` says that the scale is positive, as `√n` is. `hPstar`, `hTstar`,
`hgTstar` and `hZm` are regularity conditions. -/
theorem chapter10_indexed_bootstrap_delta_method_of_hasStrictFDerivAt
    (hg : HasStrictFDerivAt g g' θ) (ha : Tendsto a atTop atTop) (ha0 : ∀ n, 0 < a n)
    (hθ : TendstoInMeasure μ That atTop fun _ => θ)
    (hZ : TendstoInBootstrapWeakDistributionIndexed μ Pstar
      (fun n ω ωs => a n • (Tstar n ω ωs - That n ω)) ν Z)
    (hPstar : ∀ n ω, IsProbabilityMeasure (Pstar n ω))
    (hTstar : ∀ n ω, Measurable (Tstar n ω))
    (hgTstar : ∀ n ω, Measurable fun ωs => g (Tstar n ω ωs)) (hZm : AEMeasurable Z ν) :
    TendstoInBootstrapWeakDistributionIndexed μ Pstar
      (fun n ω ωs => a n • (g (Tstar n ω ωs) - g (That n ω))) ν fun ωl => g' (Z ωl) := by
  have hZstar : ∀ n ω, Measurable fun ωs => a n • (Tstar n ω ωs - That n ω) := fun n ω =>
    ((continuous_id.sub continuous_const).const_smul (a n)).measurable.comp (hTstar n ω)
  -- The resampled estimator is consistent: `Tstar - That` is the scaled
  -- statistic divided by `a n`, which diverges.
  have hθ' := tendstoInBootstrapProbabilityIndexed_of_tendstoInMeasure (Pstar := Pstar) hPstar hθ
  have hsmul : Continuous fun p : E × ℝ => p.2 • p.1 := by fun_prop
  have hθstar : TendstoInBootstrapProbabilityIndexed μ Pstar Tstar fun _ => θ := by
    have hd := ((tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const hZ
      (tendstoInBootstrapProbabilityIndexed_of_tendstoInMeasure (Pstar := Pstar) hPstar
        (tendstoInMeasure_const_of_tendsto (μ := μ) (tendsto_inv_atTop_zero.comp ha)))
      hPstar hZstar (fun _ _ => measurable_const) hZm hsmul.measurable
      fun _ => hsmul.continuousAt).congr
        (fun n ω ωs => inv_smul_smul₀ (ha0 n).ne' (Tstar n ω ωs - That n ω))
        fun _ => zero_smul ℝ _).tendstoInBootstrapProbabilityIndexed_const hPstar
      fun n ω => (hTstar n ω).sub_const _
    exact (hd.add hPstar hθ').congr (fun _ _ _ => sub_add_cancel _ _) fun _ => zero_add θ
  -- The error of the linear approximation, relative to `‖x - y‖`. It vanishes
  -- as `x` and `y` approach `θ`.
  let ρ : E × E → F := fun p => ‖p.1 - p.2‖⁻¹ • (g p.1 - g p.2 - g' (p.1 - p.2))
  have hρ0 : ρ (θ, θ) = 0 := by simp [ρ]
  have hρ : ContinuousAt ρ (θ, θ) := by
    rw [ContinuousAt, hρ0]
    exact hg.isLittleO.norm_right.tendsto_inv_smul_nhds_zero
  have hS := (hθstar.prodMk hPstar hθ').continuousAt_const_comp hPstar hρ
  rw [hρ0] at hS
  -- Slutsky: the statistic is `g' z + ‖z‖ • s` at the scaled statistic `z` and
  -- the relative error `s`, which converges to zero.
  have hG : Continuous fun p : E × F => g' p.1 + ‖p.1‖ • p.2 := by fun_prop
  refine (tendstoInBootstrapWeakDistributionIndexed_comp_prodMk_const hZ hS hPstar hZstar
    (fun n ω => ?_) hZm hG.measurable fun _ => hG.continuousAt).congr (fun n ω ωs => ?_)
    fun _ => by simp
  · have hd : Measurable fun ωs => Tstar n ω ωs - That n ω := (hTstar n ω).sub_const _
    exact hd.norm.inv.smul
      (((hgTstar n ω).sub_const (g (That n ω))).sub (g'.continuous.measurable.comp hd))
  · simp only [ρ, norm_smul, Real.norm_of_nonneg (ha0 n).le, map_smul]
    by_cases h0 : ‖Tstar n ω ωs - That n ω‖ = 0
    · simp [sub_eq_zero.1 (norm_eq_zero.1 h0)]
    · rw [smul_smul, mul_assoc, mul_inv_cancel₀ h0, mul_one, ← smul_add]
      congr 1
      abel

end DeltaMethod

end HansenEconometrics
