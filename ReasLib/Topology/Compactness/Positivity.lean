/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Uniform positivity near a compact slice

If a continuous function `f : ℝ × X → ℝ` is strictly positive on
`{L} × K` for a compact set `K`, there is a single `δ > 0` such that
`f` stays strictly positive on `[L, L + δ] × K`. The interval can be
chosen with `L + δ < U` for any prescribed `U > L`.
-/

public section

open Filter Set
open scoped Topology

/-- If a jointly continuous real-valued function is strictly positive on `{L} × K`
for a compact set `K`, it remains strictly positive on `[L, L + δ] × K` for
some common radius `δ > 0` with `L + δ < U`, for every prescribed `U > L`. -/
theorem IsCompact.exists_pos_forall_pos_on_Icc {X : Type} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : ℝ × X → ℝ) (hf : Continuous f)
    (L U : ℝ) (hLU : L < U) (hpos : ∀ x ∈ K, 0 < f (L, x)) :
    ∃ δ : ℝ, 0 < δ ∧ L + δ < U ∧
      ∀ γ ∈ Icc L (L + δ), ∀ x ∈ K, 0 < f (γ, x) := by
  have he : ∀ᶠ γ in 𝓝 L, ∀ x ∈ K, 0 < f (γ, x) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact (isOpen_lt continuous_const hf).mem_nhds (hpos x hx)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp he
  let δ := min (ε / 2) ((U - L) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨δ, hδ, ?_, ?_⟩
  · have hδU : δ ≤ (U - L) / 2 := min_le_right _ _
    linarith
  · intro γ hγ x hx
    have hdist : dist γ L < ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hγ.1)]
      have hγδ : γ - L ≤ δ := by linarith [hγ.2]
      exact hγδ.trans_lt hδε
    exact he hdist x hx
