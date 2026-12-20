/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# Morphisms from scheme-valued points

For an algebraic space `X` over a scheme `S`, the Yoneda lemma identifies a
section of its functor of points at a scheme over `S` with a morphism from the
associated algebraic space to `X`. The definition `ofYonedaSection` sends a
section to this morphism.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace

/-- A section of the functor of points determines a morphism from its representing scheme. -/
def ofYonedaSection {S : Scheme.{u}} {X : AlgebraicSpace S} {U : (Over S)ᵒᵖ}
    (α : X.functorOfPoints.obj U) : ofOver U.unop ⟶ X := yonedaEquiv.symm α

end AlgebraicGeometry.AlgebraicSpace
