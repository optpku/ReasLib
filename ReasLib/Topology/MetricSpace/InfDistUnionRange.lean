/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Infimum distances to punctured unions

These lemmas bound the infimum distance from an indexed point to the union
of a background set and the indexed family, with the point itself removed.
A common lower bound on the distances to the remaining points in each part
bounds the infimum distance to the union. When the background set is nonempty
and contains none of the indexed points, positive bounds at each index give
positive infimum distances.
-/

public section

universe u v

namespace Metric

/-- Pointwise lower bounds to a background set and an indexed family combine into a
lower bound for the distance to their union after removing the distinguished point. -/
theorem le_infDist_union_range_diff_singleton
    {ι : Type u} {X : Type v} [PseudoMetricSpace X]
    {Γ : Set X} {x : ι → X} {i : ι} {r : ℝ}
    (hnonempty : ((Γ ∪ Set.range x) \ {x i}).Nonempty)
    (hbackground : ∀ y ∈ Γ, y ≠ x i → r ≤ dist (x i) y)
    (hfamily : ∀ j, j ≠ i → r ≤ dist (x i) (x j)) :
    r ≤ infDist (x i) ((Γ ∪ Set.range x) \ {x i}) := by
  refine (le_infDist hnonempty).mpr ?_
  intro y hy
  have hyne : y ≠ x i := by
    intro hyi
    apply hy.2
    exact Set.mem_singleton_iff.mpr hyi
  rcases hy.1 with hyΓ | ⟨j, hj⟩
  · exact hbackground y hyΓ hyne
  · subst y
    apply hfamily j
    intro hji
    subst j
    exact hyne rfl

/-- If the distinguished point is outside a nonempty background set, lower bounds to that
set and to every other indexed point bound the corresponding punctured infimum distance. -/
theorem le_infDist_union_range_diff_singleton_of_not_mem
    {ι : Type u} {X : Type v} [PseudoMetricSpace X]
    {Γ : Set X} {x : ι → X} {i : ι} {r : ℝ}
    (hΓ : Γ.Nonempty) (hi : x i ∉ Γ)
    (hbackground : ∀ y ∈ Γ, r ≤ dist (x i) y)
    (hfamily : ∀ j, j ≠ i → r ≤ dist (x i) (x j)) :
    r ≤ infDist (x i) ((Γ ∪ Set.range x) \ {x i}) := by
  have hnonempty : ((Γ ∪ Set.range x) \ {x i}).Nonempty := by
    rcases hΓ with ⟨y, hy⟩
    refine ⟨y, Or.inl hy, ?_⟩
    intro hyi
    apply hi
    have hyEq : y = x i := Set.mem_singleton_iff.mp hyi
    rwa [← hyEq]
  apply le_infDist_union_range_diff_singleton hnonempty
  · intro y hy _
    exact hbackground y hy
  · exact hfamily

/-- Pointwise, index-dependent lower bounds to a nonempty background set and to the other
points of an indexed family bound the infimum distance at each index to the punctured union,
provided every family point lies outside the background set. -/
theorem le_infDist_punctured_union_range
    {ι : Type u} {X : Type v} [PseudoMetricSpace X]
    {Γ : Set X} {x : ι → X} {b : ι → ℝ}
    (hΓ : Γ.Nonempty) (hnotmem : ∀ i, x i ∉ Γ)
    (hbackground : ∀ i y, y ∈ Γ → b i ≤ dist (x i) y)
    (hfamily : ∀ i j, i ≠ j → b i ≤ dist (x i) (x j)) :
    ∀ i, b i ≤ infDist (x i) ((Γ ∪ Set.range x) \ {x i}) := by
  intro i
  apply le_infDist_union_range_diff_singleton_of_not_mem hΓ (hnotmem i)
  · intro y hy
    exact hbackground i y hy
  · intro j hji
    exact hfamily i j hji.symm

/-- For an indexed family outside a nonempty background set, positive separation bounds to
the background and to the other indexed points give positive infimum distances to the union
with the point at each index removed. -/
theorem infDist_punctured_union_range_pos
    {ι : Type u} {X : Type v} [PseudoMetricSpace X]
    {Γ : Set X} {x : ι → X} {b : ι → ℝ}
    (hΓ : Γ.Nonempty) (hnotmem : ∀ i, x i ∉ Γ)
    (hpositive : ∀ i, 0 < b i)
    (hbackground : ∀ i y, y ∈ Γ → b i ≤ dist (x i) y)
    (hfamily : ∀ i j, i ≠ j → b i ≤ dist (x i) (x j)) :
    ∀ i, 0 < infDist (x i) ((Γ ∪ Set.range x) \ {x i}) := by
  intro i
  exact lt_of_lt_of_le (hpositive i)
    (le_infDist_punctured_union_range hΓ hnotmem hbackground hfamily i)

end Metric
