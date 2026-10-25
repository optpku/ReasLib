/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real

namespace Continuous

/-- A continuous real-valued function on a compact space is bounded in absolute value
and, if the space is nonempty, attains both a maximum and a minimum. -/
public theorem bounded_and_exists_extrema {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) :
    (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧
      (Nonempty X → ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧
        (∀ x : X, f x_min ≤ f x)) := by
  have hcompact : IsCompact (Set.univ : Set X) := isCompact_univ
  have hcont : ContinuousOn f (Set.univ : Set X) := hf.continuousOn
  constructor
  · rcases hcompact.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro x
    simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x)
  · intro hne
    have hne_univ : (Set.univ : Set X).Nonempty := by
      rcases hne with ⟨x⟩
      exact ⟨x, Set.mem_univ x⟩
    rcases hcompact.exists_isMaxOn hne_univ hcont with ⟨x_max, _, hx_max⟩
    rcases hcompact.exists_isMinOn hne_univ hcont with ⟨x_min, _, hx_min⟩
    refine ⟨x_max, x_min, ?_, ?_⟩
    · simpa [isMaxOn_univ_iff] using hx_max
    · simpa [isMinOn_univ_iff] using hx_min

end Continuous
