/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperHypercovering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesian
public import ReasLib.CategoryTheory.Sites.Topos.Abelian
public import Mathlib.CategoryTheory.EssentialImage

/-! # Descent of étale sheaves along proper hypercoverings -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Functor
open scoped Simplicial

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial
