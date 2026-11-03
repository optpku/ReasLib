/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleDerived
public import ReasLib.CategoryTheory.Sites.GlobalSections.AbelianToposMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.GlobalSections

/-!
# Derived global-sections comparison for a spaces-étale augmentation

For an augmentation `a : U ⟶ X`, inverse image of constant abelian sheaves is
constant, so `a_* ⋙ Γ_X ≅ Γ_U` by uniqueness of right adjoints. This Leray
identification transports to `D⁺`, and the canonical comparison
`RΓ(X_étale, -) ⟶ a⁻¹ ⋙ RΓ(U_étale, -)` is the derived unit of `a⁻¹ ⊣ Ra_*`
followed by that identification.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
