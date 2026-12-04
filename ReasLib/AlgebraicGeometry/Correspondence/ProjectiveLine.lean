/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern
public import ReasLib.AlgebraicGeometry.ChowGroup.Degree
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Invertible
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Variety
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The product of the projective line with itself

This module names the self-product of the projective line over a field `k`,
the space on which its self-correspondences are defined. A rational point
`x` defines a constant endomorphism by composing the projection to
`Spec k` with the point `x`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence.ProjectiveLine

variable {k : Type u} [Field k]

/-- The self-product `ℙ¹_k ×ₖ ℙ¹_k`. -/
abbrev Product (k : Type u) [Field k] : SchemeOverField k :=
  ProjectiveSpace.schemeOver k 1 ⨯ ProjectiveSpace.schemeOver k 1

/-- The constant endomorphism of `ℙ¹_k` with value the rational point `x`. -/
def constant
    (x : SchemeOverField.point k ⟶ ProjectiveSpace.schemeOver k 1) :
    ProjectiveSpace.schemeOver k 1 ⟶ ProjectiveSpace.schemeOver k 1 :=
  terminal.from (ProjectiveSpace.schemeOver k 1) ≫ x

end AlgebraicGeometry.Correspondence.ProjectiveLine
