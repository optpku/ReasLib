/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleDerived
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre

/-! # Cartesian cohomology and total étale derived functors

Cartesian abelian sheaves form a weak Serre subcategory. The bounded-below derived
inverse image of a total étale augmentation has cartesian cohomology, and derived
direct image restricts to the full subcategory of objects with cartesian cohomology.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}

namespace EtaleDerived

variable (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

end EtaleDerived

end AlgebraicGeometry.AlgebraicSpace.Simplicial
