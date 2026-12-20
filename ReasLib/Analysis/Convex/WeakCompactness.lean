/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import ReasLib.Analysis.Convex.Compactness
import ReasLib.Analysis.Convex.WeakClosed
import ReasLib.Analysis.InnerProductSpace.WeakTopology
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness

/-!
# Weak compactness of convex sets

Bounded norm-closed convex subsets of a real Hilbert space are compact
and sequentially compact in the weak topology. In particular, every
sequence in such a set has a weakly convergent subsequence with limit in
the set. The convex hull of a finite union of weakly compact convex sets
is also weakly compact.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 3.
-/

public section

namespace WeakSpace

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

-- Proof sketch: transport the family to `WeakSpace ℝ 𝓗`, where each image
-- `(toWeakSpace ℝ 𝓗) '' C i` is compact and convex. The canonical linear map
-- commutes with convex hulls, so compactness of the transported hull suffices.
/-- The convex hull of a finite family of weakly compact convex subsets of a real inner product
space is compact in the canonical weak topology, represented by `WeakSpace ℝ 𝓗`. -/
theorem isCompact_image_convexHull_iUnion_of_finite
    {ι : Type*} [Finite ι] (C : ι → Set 𝓗) (hconv : ∀ i, Convex ℝ (C i))
    (hweaklyCompact : ∀ i, IsCompact ((toWeakSpace ℝ 𝓗) '' C i)) :
    IsCompact ((toWeakSpace ℝ 𝓗) '' convexHull ℝ (⋃ i, C i)) := by
  classical
  -- Transport convexity to the weak space via the canonical linear map.
  have hconvWeak : ∀ i, Convex ℝ ((toWeakSpace ℝ 𝓗) '' C i) := by
    intro i
    exact (hconv i).linear_image (toWeakSpace ℝ 𝓗).toLinearMap
  -- The canonical map to `WeakSpace` commutes with convex hull and finite unions.
  have himage :
      (toWeakSpace ℝ 𝓗) '' convexHull ℝ (⋃ i, C i) =
        convexHull ℝ (⋃ i, (toWeakSpace ℝ 𝓗) '' C i) := by
    simpa [Set.image_iUnion] using
      (LinearMap.image_convexHull (toWeakSpace ℝ 𝓗).toLinearMap (⋃ i, C i))
  rw [himage]
  exact isCompact_convexHull_iUnion_of_finite
    (fun i ↦ (toWeakSpace ℝ 𝓗) '' C i) hconvWeak hweaklyCompact

end WeakSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Proof sketch: a Hilbert space is reflexive, so closed bounded sets are weakly compact after
-- passing to the weak topology. A norm-closed convex subset is weakly closed, hence a weakly
-- closed subset of a weakly compact closed ball and therefore weakly compact.
/-- A bounded closed convex subset of a real Hilbert space has compact image in
`WeakSpace ℝ H`, which expresses compactness in the weak topology. -/
theorem weaklyCompact_of_bounded_closed_convex
    {C : Set H} (hCbdd : Bornology.IsBounded C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    IsCompact (toWeakSpace ℝ H '' C) := by
  have hweakClosed : IsClosed ((toWeakSpace ℝ H) '' C) :=
    (isClosed_iff_weak_image_isClosed_of_convex hCconv).1 hCclosed
  -- The Hilbert-space weak compactness criterion finishes once weak closedness and boundedness
  -- are available.
  exact
    (weaklyCompact_iff_weaklyClosed_and_bounded :
      IsCompact ((toWeakSpace ℝ H) '' C) ↔
        IsClosed ((toWeakSpace ℝ H) '' C) ∧ Bornology.IsBounded C).2
      ⟨hweakClosed, hCbdd⟩

-- Proof sketch: apply weak compactness from the previous theorem, then use the Hilbert-space
-- form of the Eberlein-Smulian theorem to identify weak compactness with weak sequential
-- compactness on subsets of `H`.
/-- A bounded closed convex subset of a real Hilbert space has sequentially compact image in
`WeakSpace ℝ H`, which expresses sequential compactness in the weak topology. -/
theorem weaklySeqCompact_of_bounded_closed_convex
    {C : Set H} (hCbdd : Bornology.IsBounded C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) :
    IsSeqCompact (toWeakSpace ℝ H '' C) := by
  -- First obtain weak compactness from the closed-convex bounded criterion.
  have hcompact : IsCompact (toWeakSpace ℝ H '' C) :=
    weaklyCompact_of_bounded_closed_convex hCbdd hCclosed hCconv
  -- Then apply the Hilbert-space Eberlein-Smulian equivalence on the same weak image.
  exact (WeakSpace.isCompact_image_iff_isSeqCompact C).1 hcompact

open Filter

-- Weak sequential compactness produces a convergent subsequence in the weak-space image.
-- Image membership supplies a limit in the original set.
/-- Every sequence in a bounded, norm-closed convex subset of a real Hilbert space has a
weakly convergent subsequence whose limit belongs to that subset. -/
theorem Convex.exists_subseq_tendsto_weakly_mem {C : Set H}
    (hC_bounded : Bornology.IsBounded C) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (u : ℕ → H) (hu : ∀ n, u n ∈ C) :
    ∃ x ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (u (φ n))) atTop (nhds (toWeakSpace ℝ H x)) := by
  have hseqCompact : IsSeqCompact ((toWeakSpace ℝ H) '' C) :=
    weaklySeqCompact_of_bounded_closed_convex hC_bounded hC_closed hC_convex
  have hu_mem : ∀ n, toWeakSpace ℝ H (u n) ∈ (toWeakSpace ℝ H) '' C :=
    fun n ↦ ⟨u n, hu n, rfl⟩
  obtain ⟨w, hw, φ, hφ, hφw⟩ := hseqCompact hu_mem
  rcases hw with ⟨x, hxC, hwx⟩
  subst w
  exact ⟨x, hxC, φ, hφ, hφw⟩

/-- A closed convex relation with Hilbert-space values passes to limits of the
first coordinate under convergent upper bounds on the norms of the second.
This applies in particular to graphs of closed, possibly unbounded operators. -/
theorem Convex.exists_snd_of_tendsto_of_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set (X × H)}
    (hconv : Convex ℝ S) (hclosed : IsClosed S)
    {x : ℕ → X} {x₀ : X} {y : ℕ → H} {b : ℕ → ℝ} {b₀ : ℝ}
    (hxy : ∀ n, (x n, y n) ∈ S)
    (hx : Tendsto x atTop (nhds x₀)) (hb : Tendsto b atTop (nhds b₀))
    (hle : ∀ n, ‖y n‖ ≤ b n) :
    ∃ y₀ : H, (x₀, y₀) ∈ S ∧ ‖y₀‖ ≤ b₀ := by
  obtain ⟨R, hR⟩ := hb.bddAbove_range
  obtain ⟨y₀, -, φ, hφ, hy⟩ := (convex_closedBall (0 : H) R).exists_subseq_tendsto_weakly_mem
    (Metric.isBounded_closedBall) Metric.isClosed_closedBall y (fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hle n).trans (hR (Set.mem_range_self n)))
  refine ⟨y₀, ?_, ?_⟩
  · let L := toWeakSpace ℝ (X × H)
    have hcs : IsClosed (L '' S) := by
      rw [← closure_eq_iff_isClosed]
      simpa [L, hclosed.closure_eq] using (hconv.toWeakSpace_closure ℝ).symm
    have h₁ := (((toWeakSpaceCLM ℝ (X × H)).comp (ContinuousLinearMap.inl ℝ X H)).continuous.tendsto
      x₀).comp (hx.comp hφ.tendsto_atTop)
    have h₂ := ((WeakSpace.map (ContinuousLinearMap.inr ℝ X H)).continuous.tendsto _).comp hy
    have he (a : X) (z : H) :
        L (a, 0) + L (0, z) = L (a, z) := by rw [← map_add]; simp
    have ht := h₁.add h₂
    change Tendsto (fun n => L (x (φ n), 0) + L (0, y (φ n))) atTop
      (nhds (L (x₀, 0) + L (0, y₀))) at ht
    simp only [he] at ht
    have hm := hcs.mem_of_tendsto ht (Eventually.of_forall fun n =>
      Set.mem_image_of_mem L (hxy (φ n)))
    obtain ⟨w, hw, he⟩ := hm
    exact L.injective he ▸ hw
  · refine le_of_forall_gt fun t ht => ?_
    obtain ⟨r, hr, hrt⟩ := exists_between ht
    have hcs := (isClosed_iff_weak_image_isClosed_of_convex
      (convex_closedBall (0 : H) r)).mp Metric.isClosed_closedBall
    have hmem := hcs.mem_of_tendsto hy (by
      filter_upwards [(hb.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hr)] with n hn
      apply Set.mem_image_of_mem
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hle (φ n)).trans (le_of_lt hn))
    obtain ⟨z, hz, he⟩ := hmem
    have he' : z = y₀ := (toWeakSpace ℝ H).injective he
    rw [he', Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans_lt hrt
