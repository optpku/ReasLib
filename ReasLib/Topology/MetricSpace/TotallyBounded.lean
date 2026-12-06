/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Total boundedness from compact approximations

A pseudometric set admits finite nets if it can be approximated uniformly
by a compact set at each positive tolerance.
-/

public section

namespace Metric

/-- A set in a pseudometric space is totally bounded if, for every positive tolerance,
one compact set contains a point within that tolerance of each point of the set. -/
theorem totallyBounded_of_compactApproximation
    {α : Type*}
    [PseudoMetricSpace α]
    {s : Set α}
    (happrox :
      ∀ ε > 0, ∃ K : Set α, IsCompact K ∧ ∀ ⦃x : α⦄, x ∈ s → ∃ y ∈ K, dist x y < ε) :
    TotallyBounded s := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hε_half : 0 < ε / 2 := half_pos hε
  rcases happrox (ε / 2) hε_half with ⟨K, hK_compact, hKapprox⟩
  rcases
      Metric.finite_approx_of_totallyBounded
        hK_compact.totallyBounded (ε / 2) hε_half with
    ⟨t, _ht_subset, ht_finite, ht_cover⟩
  refine ⟨t, ht_finite, ?_⟩
  intro x hx
  rcases hKapprox hx with ⟨y, hyK, hxy⟩
  rcases Set.mem_iUnion.1 (ht_cover hyK) with ⟨z, hz⟩
  rcases Set.mem_iUnion.1 hz with ⟨hzT, hyz⟩
  refine Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨hzT, ?_⟩⟩
  calc
    dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy hyz
    _ = ε := add_halves ε

end Metric
