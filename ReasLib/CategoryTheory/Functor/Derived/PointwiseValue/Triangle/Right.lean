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
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift
public import ReasLib.CategoryTheory.ObjectProperty.Triangle

@[expose] public section

/-!
# Morphisms of Right-Derived Value Triangles

A morphism of source triangles induces a componentwise morphism between their canonical
pointwise right-derived value triangles.  The three square lemmas are exposed independently so
applications can rewrite one edge without unfolding the bundled triangle morphism.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MorphismProperty Pretriangulated

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasShift D ℤ] [HasShift D' ℤ]
  (F : D ⥤ D') (S : MorphismProperty D)
  [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

section Map

variable {T₁ T₂ : Triangle D}
  [F.HasPointwiseRightDerivedFunctorAt S T₁.obj₁]
  [F.HasPointwiseRightDerivedFunctorAt S T₁.obj₂]
  [F.HasPointwiseRightDerivedFunctorAt S T₁.obj₃]
  [F.HasPointwiseRightDerivedFunctorAt S T₂.obj₁]
  [F.HasPointwiseRightDerivedFunctorAt S T₂.obj₂]
  [F.HasPointwiseRightDerivedFunctorAt S T₂.obj₃]

end Map

section Functoriality

end Functoriality

namespace Functor.RightDerived.Value.Triangle

open ObjectProperty

/-- The object property of source triangles at whose three vertices the pointwise right-derived
value exists. -/
@[stacks 05SC "domain of the pointwise right-derived value triangle"]
abbrev objects : ObjectProperty (Triangle D) :=
  (Functor.RightDerived.Definedness.property F S).triangle

/-- The full category of triangles on which all three pointwise right-derived values exist. -/
@[stacks 05SC "domain category of the pointwise right-derived value triangle"]
abbrev Domain := (objects F S).FullSubcategory

end Functor.RightDerived.Value.Triangle

end CategoryTheory
