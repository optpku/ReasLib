module

public import ReasLib.Algebra.BigOperators.SummationByParts
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

open scoped BigOperators

/-- For two convergent real sequences, summability of one weighted difference determines the limit of the ordered partial sums of the complementary weighted difference. -/
public theorem Real.tendsto_sum_range_mul_forwardDiff
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n)) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
      Filter.atTop
      (nhds (A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) := by
  have hprod : Filter.Tendsto (fun N : ℕ => a N * b N) Filter.atTop (nhds (A * B)) :=
    ha.mul hb
  have hsum :
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n)
        Filter.atTop
        (nhds (∑' n : ℕ, (a (n + 1) - a n) * b n)) :=
    hconv.hasSum.tendsto_sum_nat
  have hright :
      Filter.Tendsto
        (fun N : ℕ =>
          a N * b N - a 0 * b 0 - ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n)
        Filter.atTop
        (nhds (A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n)) := by
    exact (hprod.sub tendsto_const_nhds).sub hsum
  have hEq :
      (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n)) =
        (fun N : ℕ =>
          a N * b N - a 0 * b 0 - ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n) := by
    funext N
    have hfinite := Finset.sum_range_forwardDiff_mul a b N
    linarith
  simpa [hEq] using hright

/-- For convergent real sequences, a prescribed sum of the complementary weighted difference yields the infinite summation-by-parts identity. -/
public theorem Real.tsum_forwardDiff_mul_eq_of_hasSum
    (a b : ℕ → ℝ) (A B S : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hhasSumForward : HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n)) S) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - S := by
  have hpartial := Real.tendsto_sum_range_mul_forwardDiff a b A B ha hb hconv
  have hforward :
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n))
        Filter.atTop
        (nhds S) :=
    hhasSumForward.tendsto_sum_nat
  have hlimitEq :
      A * B - a 0 * b 0 - ∑' n : ℕ, (a (n + 1) - a n) * b n = S :=
    tendsto_nhds_unique hpartial hforward
  linarith

/-- For two convergent real sequences with both weighted differences summable, their sums satisfy summation by parts. -/
public theorem Real.tsum_forwardDiff_mul_eq
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds A))
    (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hconv : Summable (fun n : ℕ => (a (n + 1) - a n) * b n))
    (hsummableForward : Summable (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))) :
    (∑' n : ℕ, (a (n + 1) - a n) * b n) =
      A * B - a 0 * b 0 - ∑' n : ℕ, a (n + 1) * (b (n + 1) - b n) := by
  have hhasSumForward :
      HasSum (fun n : ℕ => a (n + 1) * (b (n + 1) - b n))
        (∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) :=
    hsummableForward.hasSum
  exact Real.tsum_forwardDiff_mul_eq_of_hasSum
    a b A B (∑' n : ℕ, a (n + 1) * (b (n + 1) - b n)) ha hb hconv hhasSumForward

