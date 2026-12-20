/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Chengliang Tan, sendov
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Directed excess in pseudometric spaces

The directed excess is the real supremum of the distances from points in the
source set to the target set. This module gives a pointwise bound, a radius
criterion for nonempty compact sets, outer attainment on a nonempty compact
source, and the value from a pair to a singleton.
-/

@[expose] public section

universe u

namespace Metric

variable {α : Type u} [PseudoMetricSpace α]

/-- The directed distance from `E` to `F` is the real supremum of the distances
from points of `E` to `F`. It is an attained max–min when both sets are
nonempty and compact. -/
noncomputable def excess (E F : Set α) : ℝ :=
  sSup ((fun x ↦ infDist x F) '' E)

/-- If every point of `E` has a witness in `F` within a nonnegative radius `r`,
then the directed distance from `E` to `F` is at most `r`. This includes empty `E`. -/
theorem excess_le_of_witness {E F : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ E, ∃ y ∈ F, dist x y ≤ r) : excess E F ≤ r := by
  by_cases hE : E.Nonempty
  · apply csSup_le (hE.image _)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact (infDist_le_dist_of_mem hy).trans hxy
  · rw [Set.not_nonempty_iff_eq_empty.mp hE]
    simpa [excess] using hr

/-- For nonempty compact sets `E` and `F`, the directed distance from `E` to `F`
is at most `r` exactly when every point of `E` has a point of `F` within distance `r`. -/
theorem excess_le_iff (E F : Set α) (hE : IsCompact E) (hneE : E.Nonempty)
    (hF : IsCompact F) (hneF : F.Nonempty) (r : ℝ) :
    excess E F ≤ r ↔ ∀ x ∈ E, ∃ y ∈ F, dist x y ≤ r := by
  -- Compactness bounds the image of the continuous distance function.
  have hbounded := hE.bddAbove_image (continuous_infDist_pt F).continuousOn
  constructor
  · intro h x hx
    -- A nearest point realizes the infimum, which lies below the supremum.
    obtain ⟨y, hy, hdist⟩ := hF.exists_infDist_eq_dist hneF x
    refine ⟨y, hy, ?_⟩
    rw [← hdist]
    exact (le_csSup hbounded (Set.mem_image_of_mem _ hx)).trans h
  · intro h
    obtain ⟨x, hx⟩ := hneE
    obtain ⟨y, _, hxy⟩ := h x hx
    exact excess_le_of_witness (dist_nonneg.trans hxy) h

/-- The supremum defining directed distance is attained on a nonempty compact source. -/
theorem excess_exists_max (E F : Set α) (hE : IsCompact E) (hneE : E.Nonempty) :
    ∃ x ∈ E, excess E F = infDist x F := by
  -- The continuous distance function attains its supremum on the compact source.
  exact hE.exists_sSup_image_eq hneE (continuous_infDist_pt F).continuousOn

/-- Directed distance from a pair to a singleton is the larger of the two distances. -/
theorem excess_pair_singleton (a b c : α) :
    excess {a, b} {c} = max (dist a c) (dist b c) := by
  -- The image consists of the two singleton distances, whose supremum is their maximum.
  rw [excess, Set.image_pair, infDist_singleton, infDist_singleton, csSup_pair]

end Metric
