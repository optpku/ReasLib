/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl

/-!
# The Dirichlet problem in Euclidean space

A Dirichlet solution on a set `G` is harmonic near each point of `G`,
continuous on its closure, and equal to the prescribed datum on its
frontier. For an open set, the harmonicity condition is equivalent to
twice continuous differentiability and vanishing Laplacian on `G`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

public section

open InnerProductSpace Topology Laplacian

open scoped InnerProductSpace

/-- A real-valued function `u` on Euclidean space solves the Dirichlet problem on `G` with
boundary datum `f` if it is harmonic in a neighborhood of every point of `G`, is continuous on
`closure G`, and agrees with `f` on `frontier G`. On an open set, the harmonicity condition is
equivalent to `C²` regularity and `Δ u = 0` on `G`. -/
@[expose]
def SolvesDirichletProblem
    {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d))) (f : frontier G → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  HarmonicContOnCl u G ∧ ∀ x : frontier G, u x = f x

namespace SolvesDirichletProblem

variable {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} {f : frontier G → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A Dirichlet solution is harmonic in a neighborhood of each point of `G` and continuous on
`closure G`. -/
theorem harmonicContOnCl (hu : SolvesDirichletProblem G f u) :
    HarmonicContOnCl u G :=
  hu.1

/-- The solution matches the prescribed boundary datum on `frontier G`. -/
theorem boundary_eq (hu : SolvesDirichletProblem G f u) (x : frontier G) :
    u x = f x :=
  hu.2 x

/-- A Dirichlet solution is harmonic in a neighborhood of every point of `G`. -/
theorem harmonicOnNhd (hu : SolvesDirichletProblem G f u) :
    HarmonicOnNhd u G :=
  hu.harmonicContOnCl.harmonicOnNhd

/-- The ambient Dirichlet solution `u` is continuous on `closure G`. -/
theorem continuousOn_closure (hu : SolvesDirichletProblem G f u) :
    ContinuousOn u (closure G) :=
  hu.harmonicContOnCl.continuousOn

/-- A Dirichlet solution is twice continuously differentiable on `G`. -/
theorem contDiffOn (hu : SolvesDirichletProblem G f u) :
    ContDiffOn ℝ 2 u G :=
  hu.harmonicOnNhd.contDiffOn

/-- A Dirichlet solution is harmonic on `G`, written as vanishing Laplacian. -/
theorem laplacian_eq_zero (hu : SolvesDirichletProblem G f u) :
    ∀ x ∈ G, Δ u x = 0 := by
  intro x hx
  exact (hu.harmonicOnNhd x hx).2.self_of_nhds

/-- If `G` is open, `u` solves the Dirichlet problem with boundary datum `f` exactly when it is
continuous on `closure G`, is `C²` with vanishing Laplacian on `G`, and agrees with `f` on
`frontier G`. -/
theorem iff
    (hG : IsOpen G) :
    SolvesDirichletProblem G f u ↔
      ContinuousOn u (closure G) ∧
        ContDiffOn ℝ 2 u G ∧
        (∀ x ∈ G, Δ u x = 0) ∧
        ∀ x : frontier G, u x = f x := by
  constructor
  · intro hu
    exact ⟨hu.continuousOn_closure, hu.contDiffOn, hu.laplacian_eq_zero, hu.boundary_eq⟩
  · rintro ⟨hu_cont, hu_diff, hu_lap, hu_boundary⟩
    refine ⟨?_, hu_boundary⟩
    refine ⟨?_, hu_cont⟩
    intro x hx
    refine ⟨hu_diff.contDiffAt (hG.mem_nhds hx), ?_⟩
    filter_upwards [hG.mem_nhds hx] with y hy
    exact hu_lap y hy

end SolvesDirichletProblem
