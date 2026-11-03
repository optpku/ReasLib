/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.RingedSiteComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.ExtPresentation
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open SheafOfModules.RingedSite
open scoped DerivedExt
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Thickening
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable (t : Y ⟶ Y')  (f : X ⟶ Y) [Flat f]
-- Local instance justification (defeq pin): all Ext and presentation maps use the standard derived quotient at the independent coefficient universe.
attribute [local instance] HasDerivedCategory.standard

end AlgebraicGeometry.AlgebraicSpace.Thickening
