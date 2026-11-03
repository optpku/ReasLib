/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LowerShriek
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived underlying-sheaf comparison

The forgetful functor from module sheaves to additive sheaves is exact.  This leaf transports the
underived inverse-image square to derived categories and then takes its adjoint mate.  It is the
shared owner for derived lower-shriek/forgetful comparisons; geometric specializations only need
to prove that the resulting mate is invertible.
-/

@[expose] public section

-- Keep the existing standard derived-category model available in this leaf.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z uC vC uD vD w

namespace RingedSite.Hom

end RingedSite.Hom

namespace RingedSite.Cocontinuous

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

variable (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
variable (R : Sheaf K RingCat.{w})
variable [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [HasSheafify J AddCommGrpCat.{z}]
variable [HasWeakSheafify K AddCommGrpCat.{z}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable [HasSheafify K AddCommGrpCat.{z}]

namespace moduleInverseImage.derived

end moduleInverseImage.derived

namespace moduleLowerShriek.derived

end moduleLowerShriek.derived

end RingedSite.Cocontinuous

end
