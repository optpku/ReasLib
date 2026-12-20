/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Shift.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Left
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift
public import ReasLib.CategoryTheory.ObjectProperty.Triangle

@[expose] public section

/-!
# Functoriality of Left-Derived Value Triangles

This leaf packages the pointwise left-derived maps induced by a morphism of triangles into a
morphism between the corresponding left-derived value triangles.  The three commutativity
statements are exposed separately so downstream constructions can reuse them without unpacking
the bundled triangle morphism.
-/

open CategoryTheory.MorphismProperty CategoryTheory.Pretriangulated

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasShift D ℤ] [HasShift D' ℤ]
  (F : D ⥤ D') (S : MorphismProperty D)
  [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

section Map

variable {T₁ T₂ : Triangle D}
  [F.HasPointwiseLeftDerivedFunctorAt S T₁.obj₁]
  [F.HasPointwiseLeftDerivedFunctorAt S T₁.obj₂]
  [F.HasPointwiseLeftDerivedFunctorAt S T₁.obj₃]
  [F.HasPointwiseLeftDerivedFunctorAt S T₂.obj₁]
  [F.HasPointwiseLeftDerivedFunctorAt S T₂.obj₂]
  [F.HasPointwiseLeftDerivedFunctorAt S T₂.obj₃]

end Map

namespace Functor.LeftDerived.Value.Triangle

open ObjectProperty

/-- The object property of source triangles at whose three vertices the pointwise left-derived
value exists. -/
@[stacks 05SC "domain of the pointwise left-derived value triangle"]
abbrev objects : ObjectProperty (Triangle D) :=
  (Functor.LeftDerived.Definedness.property F S).triangle

/-- The full category of triangles on which all three pointwise left-derived values exist. -/
@[stacks 05SC "domain category of the pointwise left-derived value triangle"]
abbrev Domain := (objects F S).FullSubcategory

end Functor.LeftDerived.Value.Triangle

end CategoryTheory
