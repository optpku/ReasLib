/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Basic
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous

/-!
# Comparison of big sites of schemes and algebraic spaces

The inclusion of schemes over a base scheme into algebraic spaces over that
base is special cocontinuous for the étale, fppf, and ph topologies, and its
cocontinuous direct image induces equivalences of sheaf categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Every presheaf valued in `Type (u + 1)` on schemes over `S` has a pointwise
right Kan extension along the opposite of the inclusion into algebraic spaces. -/
instance ofOverFunctor_op_hasPointwiseRightKanExtension (S : Scheme.{u})
    (P : (Over S)ᵒᵖ ⥤ Type (u + 1)) :
    (ofOverFunctor S).op.HasPointwiseRightKanExtension P :=
  fun _ ↦ inferInstance

end AlgebraicGeometry.AlgebraicSpace
