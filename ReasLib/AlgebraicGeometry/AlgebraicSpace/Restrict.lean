/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction

/-!
# Restriction of algebraic spaces over a scheme to a base open

An open `V ⊂ Y` of a scheme determines an algebraic space over `Y` together
with the open immersion into `Y`. Restricting a morphism `f : X ⟶ Y` of
algebraic spaces along that immersion recovers
`openInverseImageTo f (ofSchemeOpensι V)`, and modules pull back along
`openInverseImageι f (ofSchemeOpensι V)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The algebraic space over `Y` represented by an open subscheme `V ⊂ Y`. -/
def ofSchemeOpens {Y : Scheme.{u}} (V : Y.Opens) : AlgebraicSpace Y :=
  ofOver (Over.mk V.ι)

/-- `ofSchemeOpens V` is `ofOver` of the open immersion `V.ι`. -/
theorem ofSchemeOpens_eq {Y : Scheme.{u}} (V : Y.Opens) :
    ofSchemeOpens V = ofOver (Over.mk V.ι) :=
  rfl

/-- The open immersion of `ofSchemeOpens V` into `Y`, as a morphism of algebraic
spaces over `Y`. -/
def ofSchemeOpensι {Y : Scheme.{u}} (V : Y.Opens) :
    ofSchemeOpens V ⟶ ofOver (Over.mk (𝟙 Y)) :=
  ofOverHomMk V.ι (Category.comp_id V.ι)

/-- `ofSchemeOpensι V` is `ofOverHomMk` of `V.ι`. -/
theorem ofSchemeOpensι_eq {Y : Scheme.{u}} (V : Y.Opens) :
    ofSchemeOpensι V = ofOverHomMk V.ι (Category.comp_id V.ι) :=
  rfl

namespace Modules

end Modules

end AlgebraicGeometry.AlgebraicSpace
