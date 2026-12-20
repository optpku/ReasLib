/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.BoundedFunction
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Pointwise and uniform convergence of function series

The convergence predicates use partial sums starting at index one.
Uniform convergence implies pointwise convergence. Summability of the
supremum norms gives uniform convergence to the pointwise infinite sum,
and the sum is continuous when the terms are continuous.

## References

* Terence Tao, *Analysis II*, Chapter 3, Section 3.5.
-/

@[expose] public section

namespace ReasLib

/-- Convergence mode for a series of functions: pointwise or uniform. -/
inductive SeriesConvergenceMode
  | pointwise
  | uniform

/-- Partial sum function `S_N(x) = ∑_{n=1}^N f^{(n)}(x)`. -/
def seriesPartialSum {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) : X → ℝ :=
  fun x => (Finset.Icc 1 N).sum (fun n => f n x)

/-- A series converges pointwise or uniformly when its one-based partial sums converge in that mode. -/
def seriesConverges {X : Type*}
    (f : ℕ → X → ℝ) (g : X → ℝ) (mode : SeriesConvergenceMode) : Prop :=
  match mode with
  | SeriesConvergenceMode.pointwise =>
      ∀ x, Filter.Tendsto (fun N => seriesPartialSum f N x) Filter.atTop (nhds (g x))
  | SeriesConvergenceMode.uniform =>
      TendstoUniformly (fun N => seriesPartialSum f N) g Filter.atTop

/-- Uniform convergence of one-based partial sums implies pointwise convergence. -/
theorem seriesConverges_pointwise_of_uniform {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (g : X → ℝ) :
    seriesConverges f g SeriesConvergenceMode.uniform →
      seriesConverges f g SeriesConvergenceMode.pointwise := by
  intro hunif
  simp [seriesConverges] at hunif ⊢
  intro x
  simpa using (TendstoUniformly.tendsto_at hunif x)

/-- The sum over indices from one to `N` equals the range sum of the shifted family. -/
lemma seriesPartialSum_eq_sum_range_succ
    {X : Type*} (f : ℕ → X → ℝ) (N : ℕ) (x : X) :
    seriesPartialSum f N x = (Finset.range N).sum (fun n => f (n + 1) x) := by
  classical
  have hIcc : (Finset.Icc 1 N) = Finset.Ico 1 (N + 1) := by
    simpa using (Finset.Ico_succ_right_eq_Icc (a := 1) (b := N)).symm
  simp [seriesPartialSum, hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_comm]

/-- Summability of the supremum norms implies uniform convergence of one-based partial sums
to the shifted pointwise infinite sum. -/
lemma tendstoUniformly_seriesPartialSum_tsum
    {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hbounded : ∀ n, IsBoundedRealFunction (f n))
    (hsum : Summable (fun n => supNorm ⟨f n, hbounded n⟩)) :
    TendstoUniformly (fun N => seriesPartialSum f N)
      (fun x => ∑' n, f (n + 1) x) Filter.atTop := by
  have hsum' : Summable (fun n => supNorm ⟨f (n + 1), hbounded (n + 1)⟩) := by
    simpa [Function.comp] using! (Summable.comp_injective hsum Nat.succ_injective)
  have hbound :
      ∀ n x, ‖f (n + 1) x‖ ≤ supNorm ⟨f (n + 1), hbounded (n + 1)⟩ := by
    intro n x
    simpa only [Real.norm_eq_abs] using!
      abs_le_supNorm ⟨f (n + 1), hbounded (n + 1)⟩ x
  have hunif :
      TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, f (n + 1) x)
        (fun x => ∑' n, f (n + 1) x) Filter.atTop :=
    tendstoUniformly_tsum_nat hsum' hbound
  have hcongr :
      (fun N => seriesPartialSum f N) =ᶠ[Filter.atTop]
        (fun N x => ∑ n ∈ Finset.range N, f (n + 1) x) := by
    refine Filter.Eventually.of_forall ?_
    intro N
    funext x
    exact seriesPartialSum_eq_sum_range_succ f N x
  exact (tendstoUniformly_congr hcongr).2 hunif

/-- Every one-based partial sum of a family of continuous real-valued functions is continuous. -/
lemma seriesPartialSum_continuous
    {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (f n)) :
    ∀ N, Continuous (seriesPartialSum f N) := by
  intro N
  unfold seriesPartialSum
  refine (continuous_finsetSum (s := Finset.Icc 1 N) ?_)
  intro n hn
  exact hcont n

/-- A series of bounded continuous real-valued functions with summable supremum norms
converges uniformly to a continuous function. -/
theorem weierstrass_M_test {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)
    (hcont : ∀ n, Continuous (f n))
    (hbounded : ∀ n, IsBoundedRealFunction (f n))
    (hsum : Summable (fun n => supNorm ⟨f n, hbounded n⟩)) :
    ∃ g : X → ℝ,
      seriesConverges f g SeriesConvergenceMode.uniform ∧
      Continuous g := by
  let g : X → ℝ := fun x => ∑' n, f (n + 1) x
  have hunif :
      TendstoUniformly (fun N => seriesPartialSum f N) g Filter.atTop :=
    tendstoUniformly_seriesPartialSum_tsum f hbounded hsum
  have hpartial : ∀ N, Continuous (seriesPartialSum f N) :=
    seriesPartialSum_continuous f hcont
  have hcontg : Continuous g := by
    have h_eventually :
        ∃ᶠ N in Filter.atTop, Continuous (seriesPartialSum f N) :=
      Filter.Frequently.of_forall hpartial
    exact TendstoUniformly.continuous hunif h_eventually
  refine ⟨g, ?_, hcontg⟩
  simpa [seriesConverges] using hunif

end ReasLib
