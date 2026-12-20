/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Open sets as unions of balls

A subset of a pseudometric space is open exactly when it is a union of open
balls of positive radius. The balls can be indexed by pairs consisting of a
center and a radius.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 1.
-/

public section

universe u

namespace Metric

variable {Ω : Type u} [PseudoMetricSpace Ω] {s : Set Ω}

/-- A set in a pseudometric space is open exactly when it is a union of open balls of strictly
positive radius. This is a union formulation of `Metric.isOpen_iff`. -/
theorem isOpen_iff_exists_biUnion_ball :
    IsOpen s ↔ ∃ F : Set (Ω × ℝ), (∀ p ∈ F, 0 < p.2) ∧ s = ⋃ p ∈ F, Metric.ball p.1 p.2 := by
  constructor
  · intro hs
    let F : Set (Ω × ℝ) := {p | p.1 ∈ s ∧ 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ s}
    refine ⟨F, ?_, ?_⟩
    · intro p hp
      exact hp.2.1
    · ext x
      constructor
      · intro hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
        have hpF : (x, r) ∈ F := ⟨hx, hr, hball⟩
        exact Set.mem_biUnion hpF (Metric.mem_ball_self hr)
      · intro hx
        rw [Set.mem_iUnion] at hx
        rcases hx with ⟨p, hx⟩
        rw [Set.mem_iUnion] at hx
        rcases hx with ⟨hpF, hxp⟩
        exact hpF.2.2 hxp
  · rintro ⟨F, hFpos, rfl⟩
    exact isOpen_biUnion fun p hp ↦ Metric.isOpen_ball

end Metric
