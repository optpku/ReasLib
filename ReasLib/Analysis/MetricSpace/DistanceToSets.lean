/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Fintype.Basic
public import ReasLib.Analysis.Real.Sqrt

/-!
# Infimum distances to sets

Convergence to a point is equivalent to convergence of the distance to
its singleton to zero. If a sequence converges and its distances to a
nonempty closed set tend to zero, its limit belongs to the set.

The maximum of the distance functions of a finite nonempty family of
sets is 1-Lipschitz. The module also rewrites a distance-based
square-root error bound as an iteration threshold for a given positive
tolerance.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces* (2017), Chapters 2 and 5.
-/

universe u v

@[expose] public section

section

open Filter
open scoped Topology

variable {X : Type u} [PseudoMetricSpace X]
/-- A function into a pseudometric space tends to `x` along `l` if and only if its
infimum distance to the singleton `{x}` tends to zero along `l`. -/
theorem Metric.tendsto_iff_infDist_singleton_tendsto_zero
    {ι : Type v} {l : Filter ι} {f : ι → X} {x : X} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i ↦ Metric.infDist (f i) ({x} : Set X)) l (𝓝 0) := by
  simpa only [Metric.infDist_singleton] using
    (tendsto_iff_dist_tendsto_zero : Tendsto f l (𝓝 x) ↔ _)

variable {C : Set X} {xₙ : ℕ → X}

/-- If a sequence converges and its infimum distances to a nonempty closed set tend to zero,
then its limit belongs to the set. -/
theorem Metric.mem_of_tendsto_of_infDist_tendsto_zero
    {z : X} (hz : Tendsto xₙ atTop (𝓝 z))
    (hzero : Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0))
    (hC_closed : IsClosed C) (hC_nonempty : C.Nonempty) :
    z ∈ C := by
  -- Continuity of `Metric.infDist` transports the sequence limit to the limit distance.
  have hz_infDist :
      Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 (Metric.infDist z C)) := by
    exact (Metric.continuous_infDist_pt C).tendsto z |>.comp hz
  have hz_zero : Metric.infDist z C = 0 := tendsto_nhds_unique hz_infDist hzero
  exact (hC_closed.mem_iff_infDist_zero hC_nonempty).2 hz_zero

end

section

open Metric

variable {α : Type u} [PseudoMetricSpace α]
variable {ι : Type v} [Finite ι] [Nonempty ι]

/-- The pointwise indexed supremum of the distance functions of a family of sets. -/
noncomputable def max_distance_to_sets (S : ι → Set α) : α → ℝ :=
  fun x ↦ ⨆ i, Metric.infDist x (S i)

omit [Finite ι] [Nonempty ι] in
/-- The supremum of the distance functions evaluates to the indexed supremum of their values. -/
theorem max_distance_to_sets_eq_iSup (S : ι → Set α) (x : α) :
    max_distance_to_sets S x = ⨆ i, Metric.infDist x (S i) := by
  rfl

omit [Finite ι] in
/-- For a finite nonempty family, the supremum of the distance functions is the finite maximum
over all indices. -/
lemma max_distance_to_sets_eq_sup'_univ (S : ι → Set α) [Fintype ι] (x : α) :
    max_distance_to_sets S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  classical
  rw [max_distance_to_sets_eq_iSup]
  symm
  exact Finset.sup'_univ_eq_ciSup (f := fun i ↦ Metric.infDist x (S i))

/-- The maximum distance to a finite nonempty family of sets satisfies a one-sided triangle
inequality. -/
lemma max_distance_to_sets_le_add_dist (S : ι → Set α) (x y : α) :
    max_distance_to_sets S x ≤ max_distance_to_sets S y + dist x y := by
  rw [max_distance_to_sets_eq_iSup, max_distance_to_sets_eq_iSup]
  refine ciSup_le fun i ↦ ?_
  calc
    Metric.infDist x (S i) ≤ Metric.infDist y (S i) + dist x y :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ (⨆ j, Metric.infDist y (S j)) + dist x y :=
      add_le_add_left
        (le_ciSup (Set.finite_range (fun j ↦ Metric.infDist y (S j))).bddAbove i) _

/-- The maximum distance to a finite nonempty family of sets is globally Lipschitz with
constant one. -/
theorem lipschitzWith_max_distance_to_sets (S : ι → Set α) :
    LipschitzWith 1 (max_distance_to_sets S) := by
  exact
    LipschitzWith.of_le_add (f := max_distance_to_sets S)
      (fun x y ↦ max_distance_to_sets_le_add_dist (S := S) (x := x) (y := y))

end

section

variable {E : Type u} [PseudoMetricSpace E]

/-- For a nonnegative coefficient and positive tolerance, a square-root rate bound involving
the distance to a set is equivalent to the corresponding squared iteration threshold. -/
theorem rate_bound_le_epsilon_iff_iteration_count_lb
    (x0 : E) (XStar : Set E) (Lf ε : ℝ) (k : ℕ)
    (hLf : 0 ≤ Lf) (hε : 0 < ε) :
    Lf * Metric.infDist x0 XStar / Real.sqrt (k + 1) ≤ ε ↔
      Lf ^ (2 : ℕ) * Metric.infDist x0 XStar ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
  let M : ℝ := Lf * Metric.infDist x0 XStar
  have hM : 0 ≤ M := by
    -- Package the numerator into a single nonnegative scalar.
    simpa [M] using mul_nonneg hLf (Metric.infDist_nonneg (x := x0) (s := XStar))
  have h_expand : M ^ (2 : ℕ) = Lf ^ (2 : ℕ) * Metric.infDist x0 XStar ^ (2 : ℕ) := by
    -- Expanding the product gives the squared distance numerator.
    dsimp [M]
    ring
  constructor
  · intro h_bound
    -- Convert the displayed rate bound into the scalar form and square it.
    have h_iter_M :
        M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
      exact iteration_count_lb_of_rate_bound M ε k hM hε (by simpa [M] using h_bound)
    rw [h_expand] at h_iter_M
    exact h_iter_M
  · intro h_iter
    -- Rewrite the iteration threshold in terms of the scalar numerator `M`.
    have h_iter_M : M ^ (2 : ℕ) / ε ^ (2 : ℕ) - 1 ≤ (k : ℝ) := by
      simpa [h_expand] using h_iter
    -- Recover the displayed rate bound from the scalar iteration threshold.
    simpa [M] using rate_bound_of_iteration_count_lb M ε k hM hε h_iter_M

end

end
