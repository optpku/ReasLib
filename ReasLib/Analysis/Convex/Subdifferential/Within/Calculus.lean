/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Fréchet derivatives and subdifferentials within a set

At an interior point of a convexity set where a real-valued function has a
Fréchet derivative, the continuous-dual subdifferential within the set is the
singleton containing that derivative. In particular, the derivative of a
globally convex function at a differentiability point is a subgradient.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
-/

@[expose] public section

open Set
open scoped Topology

/-- At an interior differentiability point of a convex function, the support is its derivative. -/
theorem subdifferentialWithinAt_eq_singleton {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} {x : E} {fx' : StrongDual ℝ E}
    (hx : x ∈ interior s) (hf : ConvexOn ℝ s f) (hd : HasFDerivAt f fx' x) :
    subdifferentialWithinAt f s x = {fx'} := by
  ext p
  constructor
  · intro hp
    have hmin : IsMinOn (fun y => f y - p y) s x := by
      intro y hy
      have h := hp y hy
      rw [map_sub] at h
      dsimp
      linarith
    have heq := (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hx)).hasFDerivAt_eq_zero
      (hd.sub p.hasFDerivAt)
    exact (sub_eq_zero.mp heq).symm
  · rintro rfl
    intro y hy
    exact hf.firstOrder_of_hasFDerivAt hd (interior_subset hx) hy

/-- For a globally convex real-valued function, the Fréchet derivative at a differentiability
point belongs to the continuous-dual subdifferential. -/
theorem fderiv_mem_subdifferentialAt_of_convexOn_univ {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf_convex : ConvexOn ℝ Set.univ f) {x : E} (hdiff : DifferentiableAt ℝ f x) :
    fderiv ℝ f x ∈ subdifferentialAt f x := by
  rw [← subdifferentialWithinAt_univ f x,
    subdifferentialWithinAt_eq_singleton (by simp) hf_convex hdiff.hasFDerivAt]
  exact Set.mem_singleton _
