/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage

/-!
# Morphisms of algebraic spaces that are isomorphisms over an open

The full subcategory of `Over W` on morphisms `g : X ⟶ W` for which the
comparison `g⁻¹U ⟶ U` is an isomorphism. The closed-complement
specialization is the same property on `W \ T`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `g : X ⟶ Y` of algebraic spaces is an isomorphism over an open
immersion `ι : U ⟶ Y` when `openInverseImageTo g ι : g⁻¹U ⟶ U` is an
isomorphism. -/
def IsIsoOverOpen {S : Scheme.{u}} {X Y U : AlgebraicSpace S}
    (g : X ⟶ Y) (ι : U ⟶ Y) [IsOpenImmersion ι] : Prop :=
  IsIso (openInverseImageTo g ι)

/-- The object property on `Over W` selecting morphisms that are isomorphisms
over the open immersion `ι`. -/
abbrev isoOverOpenProperty {S : Scheme.{u}} {W U : AlgebraicSpace S}
    (ι : U ⟶ W) [IsOpenImmersion ι] : ObjectProperty (Over W) :=
  fun X ↦ IsIsoOverOpen X.hom ι

/-- The full subcategory of morphisms of algebraic spaces over `W` that are
isomorphisms over the open immersion `ι`. -/
abbrev IsoOverOpen {S : Scheme.{u}} {W U : AlgebraicSpace S}
    (ι : U ⟶ W) [IsOpenImmersion ι] :=
  (isoOverOpenProperty ι).FullSubcategory

namespace IsoOverOpen

/-- The inclusion of `IsoOverOpen ι` into the ambient slice category `Over W`. -/
abbrev inclusion {S : Scheme.{u}} {W U : AlgebraicSpace S}
    (ι : U ⟶ W) [IsOpenImmersion ι] : IsoOverOpen ι ⥤ Over W :=
  (isoOverOpenProperty ι).ι

/-- The comparison `g⁻¹U ⟶ U` of an object of `IsoOverOpen ι` is an
isomorphism. -/
instance instIsIso_openInverseImageTo {S : Scheme.{u}} {W U : AlgebraicSpace S}
    {ι : U ⟶ W} [IsOpenImmersion ι] (X : IsoOverOpen ι) :
    IsIso (openInverseImageTo X.obj.hom ι) :=
  X.property

end IsoOverOpen

end AlgebraicGeometry.AlgebraicSpace
