/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Tensor
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Transpose
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated.Product

/-!
# Degrees for graph and transpose evaluation

This module checks the degrees of the two composites in the comparison
between a graph correspondence and its transpose under evaluation. One
composite adds degree `-e` to degree-zero terms. In the other, the transpose
degree `d - e` combines with evaluation degree `-d` to give the same degree
`-e`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- The degree of the upper evaluation path simplifies to `-e`. -/
theorem graphTranspose_upperDegree (e : ℕ) :
    (((0 + 0 : ℤ) + 0) + (-(e : ℤ))) = -(e : ℤ) := by
  ring

/-- The degree of the lower evaluation path simplifies to `-e`. -/
theorem graphTranspose_lowerDegree (d e : ℕ) :
    (((0 + ((d : ℤ) - (e : ℤ) + 0)) + 0) + (-(d : ℤ))) = -(e : ℤ) := by
  ring

end AlgebraicGeometry.Correspondence
