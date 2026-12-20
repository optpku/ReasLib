/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Bounded subsequences in a linear order

A sequence bounded below that fails to tend to `atTop` has infinitely many
terms below some threshold. The module extracts a strictly increasing sequence
of indices whose terms stay between the original lower bound and that threshold.
-/

public section

namespace Filter

/-- A sequence in a linear order that is bounded below by `lower` and does not
tend to `atTop` has a strictly increasing reindexing along which it is bounded
above by some `R ≥ lower`. -/
theorem exists_bounded_subsequence_of_not_tendsto_atTop {α : Type*} [LinearOrder α]
    (a : ℕ → α) {lower : α} (ha : ∀ i, lower ≤ a i)
    (h : ¬ Tendsto a atTop atTop) :
    ∃ R ≥ lower, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, a (φ k) ≤ R := by
  rw [tendsto_atTop] at h
  obtain ⟨R, hR⟩ := not_forall.mp h
  have hfreq : ∃ᶠ i : ℕ in atTop, a i < R := by
    simpa only [not_le] using Filter.not_eventually.mp hR
  obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hfreq
  exact ⟨R, (ha (φ 0)).trans (hφR 0).le, φ, hφ, fun k => (hφR k).le⟩

end Filter
