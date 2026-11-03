/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded

/-!
# Cohomological connectivity under derived tensor products

Derived tensoring with a module sheaf in degree zero preserves upper cohomological
isomorphism ranges, including the variant with an epimorphism at the boundary.
-/

@[expose] public section

open CategoryTheory DerivedCategory
open SheafOfModules.RingedSite (ringedSiteModuleCategory)
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

-- Local instance justification (defeq pin): `moduleCat_hasDerivedCategory` is reducible to
-- `HasDerivedCategory.standard` and is not global; `ModuleDerived`, `cohomologySheafMap`,
-- `IsBoundedAbove`, `singleFunctor`, and `DerivedTensor.Right.functor` must share that model.
-- `moduleCategoryHasDerivedCategory` unfolds to `moduleCat_hasDerivedCategory` at
-- `ofCommRingSheaf J O`; its site-indexed head lets instance synthesis recover J and O.
-- Local instance justification (defeq pin): the site-indexed standard model aligns ModuleDerived, cohomologySheafMap, singleFunctor, and derived tensoring while recovering J and O.

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (O : Sheaf J CommRingCat.{w})

end RingedSite.Hom.ModuleDerived
