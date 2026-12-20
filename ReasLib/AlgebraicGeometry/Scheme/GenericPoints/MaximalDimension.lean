/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Dimension
public import ReasLib.Topology.Specialization.Dimension

/-!
# Irreducible components of maximal dimension

Given an integer-valued dimension function on a scheme,
`maximalDimensionComponents` selects the irreducible components whose generic
points attain the greatest value among the generic points of all irreducible
components. `maximalDimensionComponentSupport` is their union as a set of
points of the scheme.
-/

@[expose] public section

open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The irreducible components whose generic points have greatest value under the dimension
function `δ`. -/
noncomputable def maximalDimensionComponents (X : Scheme.{u}) (δ : X → ℤ)
    [IsDimensionFunction δ] : Set (irreducibleComponents X) :=
  {Z | ∀ W : irreducibleComponents X,
    δ (genericPoints.ofComponent W).1 ≤ δ (genericPoints.ofComponent Z).1}

/-- The union of the irreducible components with greatest generic-point value under `δ`. -/
noncomputable def maximalDimensionComponentSupport (X : Scheme.{u}) (δ : X → ℤ)
    [IsDimensionFunction δ] : Set X :=
  ⋃ Z ∈ maximalDimensionComponents X δ, (Z : Set X)

end AlgebraicGeometry.Scheme
