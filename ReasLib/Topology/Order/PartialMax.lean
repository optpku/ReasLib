/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Order.PartialMax
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence of partial maxima

At a point where a sequence of real-valued functions is bounded above, the
maximum of its first `n + 1` values increases with `n` and converges to the
supremum of all the values at that point.
-/

public section

open scoped Topology

universe u

/-- At a point where the sequence is bounded above, the partial maxima converge
to the supremum of the sequence at that point. -/
lemma tendsto_partialMax_atTop_ciSup {α : Type u} (g : ℕ → α → ℝ) (x : α)
    (hbddg : BddAbove (Set.range (fun n ↦ g n x))) :
    Filter.Tendsto (fun n ↦ partialMax g n x) Filter.atTop (𝓝 (⨆ n, g n x)) := by
  have hmono : Monotone (fun n ↦ partialMax g n x) := partialMax_monotone g x
  have hbdd : BddAbove (Set.range (fun n ↦ partialMax g n x)) := by
    refine ⟨⨆ n, g n x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact partialMax_le_ciSup g x hbddg n
  have hlim : Filter.Tendsto (fun n ↦ partialMax g n x) Filter.atTop
      (𝓝 (⨆ n, partialMax g n x)) := tendsto_atTop_ciSup hmono hbdd
  have hiSup_eq : (⨆ n, partialMax g n x) = ⨆ n, g n x := by
    apply le_antisymm
    · exact ciSup_le fun n ↦ partialMax_le_ciSup g x hbddg n
    · exact ciSup_le fun n ↦ (le_partialMax g x n).trans (le_ciSup hbdd n)
  simpa [hiSup_eq] using hlim
