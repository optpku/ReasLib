/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Effective
public import ReasLib.AlgebraicGeometry.RelativeCycle.Operations
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Seminormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.WeakNormalization.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Locally finite type schemes over a fixed base

`LocallyOfFiniteTypeOver S` is the category of schemes locally of finite type
over `S`. Its morphisms are themselves locally of finite type, and if `S` is
locally Noetherian then so are the schemes in this category.

`SeminormalOver S` is the full subcategory of seminormal schemes, with the
inclusion functor `SeminormalOver.ι`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/-- Schemes locally of finite type over a fixed base `S`. -/
abbrev LocallyOfFiniteTypeOver (S : Scheme.{u}) :=
  MorphismProperty.Over (@LocallyOfFiniteType) ⊤ S

/-- The structure morphism of an object of `LocallyOfFiniteTypeOver S` is
locally of finite type. -/
instance instLocallyOfFiniteType_hom {S : Scheme.{u}} (X : LocallyOfFiniteTypeOver S) :
    LocallyOfFiniteType X.hom :=
  X.prop

/-- A scheme locally of finite type over a locally Noetherian scheme is locally
Noetherian. -/
instance instIsLocallyNoetherian_left {S : Scheme.{u}} [IsLocallyNoetherian S]
    (X : LocallyOfFiniteTypeOver S) : IsLocallyNoetherian X.left :=
  @LocallyOfFiniteType.isLocallyNoetherian X.left S X.hom X.prop
    ‹IsLocallyNoetherian S›

/-- The identity-functor image of a locally finite type scheme over a locally
Noetherian base is locally Noetherian. -/
instance instIsLocallyNoetherian_id_left {S : Scheme.{u}} [IsLocallyNoetherian S]
    (X : LocallyOfFiniteTypeOver S) :
    IsLocallyNoetherian ((𝟭 Scheme).obj X.left) :=
  instIsLocallyNoetherian_left X

/-- Seminormal objects of `LocallyOfFiniteTypeOver S`. -/
abbrev SeminormalOver (S : Scheme.{u}) :=
  ObjectProperty.FullSubcategory fun (X : LocallyOfFiniteTypeOver S) =>
    Scheme.Seminormal X.left

/-- The forgetful functor from seminormal locally finite type `S`-schemes. -/
abbrev SeminormalOver.ι (S : Scheme.{u}) :
    SeminormalOver S ⥤ LocallyOfFiniteTypeOver S :=
  ObjectProperty.ι fun (X : LocallyOfFiniteTypeOver S) => Scheme.Seminormal X.left

/-- Morphisms in `LocallyOfFiniteTypeOver S` are locally of finite type. -/
instance instLocallyOfFiniteType_overHom {S : Scheme.{u}}
    {X Y : LocallyOfFiniteTypeOver S} (φ : X ⟶ Y) :
    LocallyOfFiniteType φ.left :=
  @locallyOfFiniteType_of_comp X.left Y.left S φ.left Y.hom
    ((MorphismProperty.Over.w φ).symm ▸ X.prop)

end AlgebraicGeometry.RelativeCycle
