/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Total boundedness by approximation and distance control

A pseudometric set admits finite nets if it can be approximated uniformly
by a compact set at each positive tolerance. Total boundedness also transfers
between two images of a set when there is uniform control of their distances.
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

/-- If the image under `g` is totally bounded and small distances between `g`-images
uniformly force small distances between `f`-images on `s`, then `f '' s` is totally bounded. -/
lemma totallyBounded_image_of_dist_control
    {α β γ : Type*}
    [PseudoMetricSpace β]
    [PseudoMetricSpace γ]
    {s : Set α}
    {g : α → β}
    {f : α → γ}
    (hg : TotallyBounded (g '' s))
    (hmod :
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃u v : α⦄, u ∈ s → v ∈ s →
        dist (g u) (g v) < δ → dist (f u) (f v) < ε) :
    TotallyBounded (f '' s) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases hmod ε hε with ⟨δ, hδ, hmodδ⟩
  rcases Metric.finite_approx_of_totallyBounded hg δ hδ with ⟨t, ht_subset, ht_finite, ht_cover⟩
  let center : {y // y ∈ t} → α := fun y ↦ Classical.choose (ht_subset y.property)
  have hcenter_mem : ∀ y : {y // y ∈ t}, center y ∈ s := by
    intro y
    exact (Classical.choose_spec (ht_subset y.property)).1
  have hcenter_eq : ∀ y : {y // y ∈ t}, g (center y) = y.1 := by
    intro y
    exact (Classical.choose_spec (ht_subset y.property)).2
  have hfinite : (Set.range center).Finite :=
    @Set.finite_range _ _ center ht_finite.to_subtype
  refine ⟨f '' Set.range center, hfinite.image f, ?_⟩
  intro z hz
  rcases hz with ⟨u, hu, rfl⟩
  have hgu : g u ∈ g '' s := ⟨u, hu, rfl⟩
  rcases Set.mem_iUnion.1 (ht_cover hgu) with ⟨y, hy⟩
  rcases Set.mem_iUnion.1 hy with ⟨hyt, hyball⟩
  let y' : {y // y ∈ t} := ⟨y, hyt⟩
  have hycenter : dist (g u) (g (center y')) < δ := by
    -- Replace the abstract center by the chosen preimage of the finite `g`-cover point.
    simpa [y', hcenter_eq y'] using hyball
  have hdist : dist (f u) (f (center y')) < ε := hmodδ hu (hcenter_mem y') hycenter
  have hcenter_image : f (center y') ∈ f '' Set.range center := by
    exact ⟨center y', ⟨y', rfl⟩, rfl⟩
  -- Use the same chosen preimage as the `f`-center covering `f u`.
  refine Set.mem_iUnion.2 ⟨f (center y'), ?_⟩
  refine Set.mem_iUnion.2 ⟨hcenter_image, ?_⟩
  exact hdist

end Metric
