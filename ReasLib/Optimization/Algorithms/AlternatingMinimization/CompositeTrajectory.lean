/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.ExactStep
public import ReasLib.Optimization.Problems.TwoBlockObjective

/-!
# Exact alternating minimization for a two-block composite objective

For two proper lower semicontinuous block terms and a continuously differentiable
coupling, a run of exact alternating minimization can be expressed by two
whole-block minimization conditions. The first minimization fixes the old
second block. The second minimization fixes the newly selected first block.

The equivalence applies at every step of the prescribed trajectory.
-/

public section

/-- For proper lower semicontinuous block terms `f` and `g` and a C¹ coupling `H`, a trajectory
`p` starting at `p₀` follows exact alternating minimization of the composite objective if and
only if each step minimizes over the whole first block with the second block fixed at its old
value, then over the whole second block with the first block fixed at its new value. -/
theorem PALM.exactAlternatingRun_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (g : EuclideanSpace ℝ (Fin m) → WithTop ℝ)
    (hfProper : WithTop.IsProper f) (hfLsc : LowerSemicontinuous f)
    (hgProper : WithTop.IsProper g) (hgLsc : LowerSemicontinuous g)
    (H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hH : ContDiff ℝ 1 H)
    (p₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (p : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (hStart : p 0 = p₀) :
    (∀ k : ℕ, p (k + 1) ∈ AlternatingMinimization.exactStep (PALM.objective f g H) (p k)) ↔
      ∀ k : ℕ, IsMinOn (fun x ↦ PALM.objective f g H (x, (p k).2)) Set.univ (p (k + 1)).1 ∧
        IsMinOn (fun y ↦ PALM.objective f g H ((p (k + 1)).1, y)) Set.univ (p (k + 1)).2 := by
  constructor
  · intro h k
    exact (AlternatingMinimization.mem_exactStep_iff (PALM.objective f g H) (p k) (p (k + 1))).mp (h k)
  · intro h k
    exact (AlternatingMinimization.mem_exactStep_iff (PALM.objective f g H) (p k) (p (k + 1))).mpr (h k)
