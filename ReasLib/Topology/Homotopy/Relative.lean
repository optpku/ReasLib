/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Homotopy.Path

/-!
# Tracks of homotopies relative to a point

A homotopy relative to a singleton fixes the image of that point throughout
the homotopy. After identifying the initial and final images with a common
basepoint, the path traced by the point is the constant path there.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 2, Section 4.
-/

public section

namespace ContinuousMap.HomotopyRel

/-- The track of the fixed point of a singleton-relative homotopy is the constant path after
transporting both endpoints to a common basepoint. -/
theorem evalAt_singleton_cast_eq_refl
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} {x : X} {y : Y}
    (H : f.HomotopyRel g ({x} : Set X)) (hf : f x = y) (hg : g x = y) :
    (H.evalAt x).cast hf.symm hg.symm = Path.refl y := by
  -- The relative condition says the entire track of `x` stays at the initial endpoint.
  have hx : x ∈ ({x} : Set X) := by
    simp
  ext t
  simp [ContinuousMap.HomotopyRel.eq_fst, hx, hf]

end ContinuousMap.HomotopyRel
