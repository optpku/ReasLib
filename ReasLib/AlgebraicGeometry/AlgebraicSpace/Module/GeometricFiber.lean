/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasCharts
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse

/-!
# Geometric-fibre local rings and module stalks

A geometric point induces a geometric point of the fibre over its image, with the
same algebraically closed source field. The local ring and pulled-back module stalk
are taken on this fibre.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The geometric point of the fibre over the image of `xbar`, induced by the
universal pullback lift and retaining the source field of `xbar`. -/
def geometricFiberPoint (f : X ⟶ Y) (xbar : GeometricPoint X) :
    GeometricPoint (fieldFiber f (xbar.map f).toFieldValuedPoint) where
  K := xbar.K
  field := xbar.field
  structureHom := xbar.structureHom
  hom := Limits.pullback.lift xbar.hom (𝟙 (ofOver xbar.overObj)) (by
    change xbar.hom ≫ f = 𝟙 (ofOver xbar.overObj) ≫ (xbar.hom ≫ f)
    exact (Category.id_comp _).symm)
  isAlgClosed := xbar.isAlgClosed

/-- The morphism of the induced geometric-fibre point is the universal pullback lift. -/
theorem geometricFiberPoint_hom (f : X ⟶ Y) (xbar : GeometricPoint X) :
    (geometricFiberPoint f xbar).hom =
      Limits.pullback.lift xbar.hom (𝟙 (ofOver xbar.overObj)) (by
        change xbar.hom ≫ f = 𝟙 (ofOver xbar.overObj) ≫ (xbar.hom ≫ f)
        exact (Category.id_comp _).symm) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Modules
