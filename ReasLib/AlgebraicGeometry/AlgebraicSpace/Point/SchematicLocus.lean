/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace

/-- A section of the functor of points determines a morphism from its representing scheme. -/
def ofYonedaSection {S : Scheme.{u}} {X : AlgebraicSpace S} {U : (Over S)ᵒᵖ}
    (α : X.functorOfPoints.obj U) : ofOver U.unop ⟶ X := yonedaEquiv.symm α

end AlgebraicGeometry.AlgebraicSpace
