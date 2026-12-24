import HansenEconometrics.Chapter10Bootstrap.FiniteReplication
import HansenEconometrics.Chapter10Bootstrap.HigherOrder
import HansenEconometrics.Chapter10Bootstrap.PairsRegressionCoefficient
import HansenEconometrics.Chapter10Bootstrap.PairsRegressionCovariance

/-!
# Chapter 10 — Resampling Methods

This compatibility module re-exports the Chapter 10 resampling formalization.
The development is split by proof layer and textbook topic:

* `Empirical`: finite empirical distributions, jackknife identities, bootstrap
  inclusion probabilities, and exact finite-resampling moments.
* `WLLN`: bootstrap convergence in probability, Marcinkiewicz WLLN support, and
  fixed/indexed bootstrap WLLN wrappers.
* `Distribution` and `WeakDistribution`: bootstrap CDF convergence,
  bounded-continuous weak convergence, event/CDF bridges, and CLT-facing routes.
* `DeltaMethod`: bootstrap continuous mapping and delta-method wrappers.
* `Variance` and `Covariance`: bootstrap variance, covariance, trimming, tail,
  and smooth-function consistency routes.
* `Studentization` and `Regression`: studentized statistics and finite OLS
  bootstrap regression wrappers.
* `ProbabilityAlgebra` and `Slutsky`: products, sums, exceptional events and
  the scaled fluctuation of a resampled mean for convergence in bootstrap
  probability, and Slutsky's theorem for convergence in bootstrap distribution.
* `PairsRegressionMoments`, `PairsRegressionCoefficient` and
  `PairsRegressionCovariance`: the ordinary pairs bootstrap for least squares
  under iid moment conditions, with the central limit theorem for the refitted
  coefficient and consistency of the HC0 and HC1 covariance estimators computed
  inside each resample.
* `FiniteReplication`: finite simulation variance/covariance estimators and
  their consistency transfers.
* `Quantiles`, `Percentile`, and `PercentileT`: lower-quantile convergence,
  percentile intervals, bias-corrected interval definitions, and percentile-`t`
  coverage.
* `Tests` and `HigherOrder`: bootstrap tests and Edgeworth-style second-order
  refinement bridges.

The theorem-by-theorem crosswalk and completeness notes live in
`inventory/ch10-inventory.md`.
-/
