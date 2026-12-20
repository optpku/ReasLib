/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.Sets.Opens

/-!
# The negative Laplacian on an open Euclidean domain

`InnerProductSpace.negLaplacianWithin` takes an ambient real-valued function
and gives a function on an open subset of Euclidean space. At a point of the
domain it evaluates the within-set Laplacian with a minus sign.
-/

public section

noncomputable section

namespace InnerProductSpace

variable {d : ℕ}
variable (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

/-- The pointwise negative Laplacian of an ambient real-valued function `f`
within an open Euclidean domain `Ω`, restricted to points of `Ω`. -/
@[expose]
def negLaplacianWithin
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Ω → ℝ :=
  fun x ↦ -InnerProductSpace.laplacianWithin f Ω x

/-- At a point `x : Ω`, the restricted negative Laplacian equals the
negative of the within-set Laplacian of `f` evaluated at `x`. -/
theorem negLaplacianWithin_apply
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Ω) :
    negLaplacianWithin Ω f x =
      -InnerProductSpace.laplacianWithin f Ω x := rfl

end InnerProductSpace
