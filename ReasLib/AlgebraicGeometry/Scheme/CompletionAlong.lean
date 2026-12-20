/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.Sets.Closeds

/-!
# Scheme completion along a closed subset

The completion classifies morphisms of schemes over a base whose point-map
image is contained in the specified closed subset.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

namespace completionAlong

/-- A Yoneda section maps into a subset when the underlying scheme morphism
has image contained in that subset. -/
def mapsInto {S : Scheme.{u}} {X : Over S} (T : Set X.left)
    {U : (Over S)ᵒᵖ} (x : (yoneda.obj X).obj U) : Prop :=
  Set.range (x : unop U ⟶ X).left ⊆ T

end completionAlong

namespace completionAlong

end completionAlong

end AlgebraicGeometry.AffineFormalAlgebraicSpace
