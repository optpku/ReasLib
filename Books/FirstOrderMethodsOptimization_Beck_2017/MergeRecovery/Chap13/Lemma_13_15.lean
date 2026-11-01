import FirstOrderMethodsOptimization_Beck_2017.Chap13.Lemma_13_15
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ReasLib.Analysis.Series.SquareTail
import ReasLib.Analysis.SumIntegralComparisons
import ReasLib.MergeRecovery.PrivateAccess

section

-- Declarations for this item will be appended below by the statement pipeline.

/- Lemma 13.15 is `source-facing`: the primitive data are only the real sequence `a : ℕ → ℝ`, the
non-summability hypothesis `¬ Summable (fun n ↦ |a n|)`, and the exponent `ε > 0`.

The domain-style owner sampling here is:
- `_root_.summable_nat_add_iff` for canonical tail/shift control of series on `ℕ`;
- `ENNReal.ofReal_tsum_of_nonneg` for nonnegative real series recorded in `ℝ≥0∞`;
- `Filter.frequently_atTop'` for the canonical `atTop` formulation of "infinitely often";
- `Set.Infinite.exists_gt` for the source-facing infinite-set view on `ℕ`.

The square tail itself is genuinely a nonnegative infinite sum that need not be summable in `ℝ`, so
the canonical owner remains the `ENNReal` series. The textbook conclusion speaks about infinitely
many indices, so the main public statement stays `Set.Infinite`; the filter-level `atTop` view is
kept only as a thin bridge theorem below. -/

/- Helper for Lemma 13.15: if the good-index set is not infinite, then beyond some positive index
every square tail is strictly below the claimed lower bound. -/
lemma source0_shifted_sq_nonneg {a : ℕ → ℝ} (k n : ℕ) : 0 ≤ (a (n + k)) ^ 2 :=
  sq_nonneg _

/- Helper for Lemma 13.15: a strict `ENNReal` tail estimate yields the corresponding strict real
bound on the square tail. -/
