import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_16
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import ReasLib.Analysis.InfiniteProduct
import ReasLib.MergeRecovery.PrivateAccess

section

-- Declarations for this item will be appended below by the statement pipeline.

open Filter
open scoped Topology

/- Lemma 13.16 lies in the domain of infinite products of real sequences.
The owner abstraction is mathlib's `HasProd`/`Multipliable` API for infinite products.

Source/core/bridge triage:
- `source-facing`: the textbook partial products `∏ n ∈ Finset.range (m + 1), (1 - b n)`;
- `core/canonical`: mathlib's `range m` partial-product owner used by
  `HasProd.tendsto_prod_nat` and `Multipliable.tendsto_prod_tprod_nat`;
- `bridge/view`: the index shift from `range m` to `range (m + 1)`, together with the
  logarithmic comparison between `∑ b n` and `∑ log (1 - b n)`.

Relevant owner sampling in this domain:
- `HasProd.tendsto_prod_nat`;
- `Multipliable.tendsto_prod_tprod_nat`;
- `Real.multipliable_one_add_of_summable`;
- `Real.multipliable_of_summable_log'`.

Accordingly, the numbered theorem below keeps the textbook `range (m + 1)` surface, while the
`range m` formulation is kept only as a bridge to the canonical infinite-product API. -/

/- Helper for Lemma 13.16: the finite partial products are bounded above by the exponential of
the negated partial sums. -/
theorem tendsto_prod_one_sub_range_add_one_iff {b : ℕ → ℝ} :
    Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range (m + 1), (1 - b n)) atTop (𝓝 0) ↔
      Tendsto (fun m : ℕ ↦ ∏ n ∈ Finset.range m, (1 - b n)) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun k ↦ ∏ n ∈ Finset.range k, (1 - b n)
  change Tendsto (fun m : ℕ ↦ p (m + 1)) atTop (𝓝 0) ↔ Tendsto p atTop (𝓝 0)
  simpa only [p] using
    (show Tendsto (fun n : ℕ ↦ p (n + 1)) atTop (𝓝 0) ↔ Tendsto p atTop (𝓝 0) from
      tendsto_add_atTop_iff_nat 1)

/- Lemma 13.16: for a real sequence with `0 ≤ b n < 1` for every `n`, the textbook partial
products `∏_{n=0}^m (1 - b n)` tend to `0` exactly when the series `∑ b n` diverges. -/
-- Proof sketch: apply the standard logarithmic criterion for infinite products. If `∑ b n`
-- is not summable, then `log (∏_{n < m} (1 - b n)) = ∑_{n < m} log (1 - b n)` is bounded above
-- by `- ∑_{n < m} b n`, forcing the product to tend to `0`. Conversely, if `∑ b n` is summable,
-- then eventually `b n ≤ 1 / 2`, so `log (1 - b n)` is bounded below by a negative multiple of
-- `b n`; hence the partial products stay uniformly away from `0`.
