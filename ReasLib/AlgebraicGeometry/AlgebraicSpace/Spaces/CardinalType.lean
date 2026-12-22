/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CardinalType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Coherence
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Stacks of algebraic spaces with cardinal size bounds

The countable locally finite type and cardinal type conditions cut out full
subcategories of algebraic spaces over schemes. Their projections define fppf
stacks admitting full subcategories with small fibers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CountablyAffineLocallyOfFiniteType

/-- Objects `X / U` of `Spaces S` that are locally of finite type with
countable affine inverse images of affine opens. -/
def objectProperty (S : Scheme.{u}) : ObjectProperty (Spaces S) :=
  fun P ↦ CountablyAffineLocallyOfFiniteType P.hom

/-- Membership in the countable locally finite type cut is the morphism
property on `P.hom`. -/
theorem objectProperty_iff (S : Scheme.{u}) (P : Spaces S) :
    objectProperty S P ↔ CountablyAffineLocallyOfFiniteType P.hom :=
  Iff.rfl

/-- The forgetful functor from countable locally finite type algebraic spaces
over schemes over `S`. -/
def forget (S : Scheme.{u}) : (objectProperty S).FullSubcategory ⥤ Over S :=
  (objectProperty S).ι ⋙ (Spaces.p : Spaces S ⥤ Over S)

end CountablyAffineLocallyOfFiniteType

namespace OfCardinalType

/-- Objects `X / U` of `Spaces S` whose structure morphism is of `κ`-type. -/
def objectProperty (κ : Cardinal.{u}) (S : Scheme.{u}) :
    ObjectProperty (Spaces S) :=
  fun P ↦ OfCardinalType κ P.hom

/-- Membership in the `κ`-type cut is the morphism property on `P.hom`. -/
theorem objectProperty_iff (κ : Cardinal.{u}) (S : Scheme.{u})
    (P : Spaces S) :
    objectProperty κ S P ↔ OfCardinalType κ P.hom :=
  Iff.rfl

/-- The forgetful functor from algebraic spaces of `κ`-type over schemes
over `S`. -/
def forget (κ : Cardinal.{u}) (S : Scheme.{u}) :
    (objectProperty κ S).FullSubcategory ⥤ Over S :=
  (objectProperty κ S).ι ⋙ (Spaces.p : Spaces S ⥤ Over S)

end OfCardinalType

end AlgebraicGeometry.AlgebraicSpace
