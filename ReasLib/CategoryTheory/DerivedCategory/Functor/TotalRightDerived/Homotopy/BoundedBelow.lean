/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Inclusion
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Total

/-!
# Bounded-below values of unbounded total right-derived functors

For an additive functor between abelian categories, this leaf compares the total right-derived
functor formed in the bounded-below derived category with the restriction of the unbounded total
right-derived functor.  The comparison is obtained from the universal property of right-derived
functors, so it is independent of resolutions and of the chosen localization model.

The functor-level comparison is constructed over the canonical localization category of
`HomotopyCategory.Plus.quasiIso A`.  Its value, cochain, and cohomology specializations are the
public API intended for downstream use.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Homotopy.BoundedBelow

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive]
variable [F.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [(Functor.Homotopy.toDerived F).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso A (up ℤ))]

/-- The bounded-below homotopy functor, with its values included in the unbounded target derived
category. -/
@[stacks 05SA, stacks 05S9]
abbrev source : HomotopyCategory.Plus A ⥤ DerivedCategory B :=
  F.toBoundedBelowDerived ⋙ DerivedCategory.Plus.ι

/-- The bounded-below total right-derived model, with its values included in the unbounded target
derived category. -/
@[stacks 05SA, stacks 05S9]
abbrev boundedModel :
    (HomotopyCategory.Plus.quasiIso A).Localization ⥤ DerivedCategory B :=
  (F.toBoundedBelowDerived.totalRightDerived
      (HomotopyCategory.Plus.quasiIso A).Q
      (HomotopyCategory.Plus.quasiIso A)) ⋙
    DerivedCategory.Plus.ι

/-- The unit exhibiting the included bounded-below total right-derived model as a derived functor
of `source F`. -/
@[stacks 05SA, stacks 05S9]
noncomputable def boundedUnit :
    source F ⟶
      (HomotopyCategory.Plus.quasiIso A).Q ⋙ boundedModel F :=
  Functor.whiskerRight
      (F.toBoundedBelowDerived.totalRightDerivedUnit
        (HomotopyCategory.Plus.quasiIso A).Q
        (HomotopyCategory.Plus.quasiIso A))
      DerivedCategory.Plus.ι ≫
    (Functor.associator
      (HomotopyCategory.Plus.quasiIso A).Q
      (F.toBoundedBelowDerived.totalRightDerived
        (HomotopyCategory.Plus.quasiIso A).Q
        (HomotopyCategory.Plus.quasiIso A))
      DerivedCategory.Plus.ι).hom

/-- The restriction of the unbounded total right-derived functor to the bounded-below homotopy
category. -/
@[stacks 05SA, stacks 05S9]
abbrev unboundedSource : HomotopyCategory.Plus A ⥤ DerivedCategory B :=
  DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.ι ⋙
    RightDerived.Homotopy.functor F

/-- The canonical bounded-below right-derived functor, with values included in the unbounded
target derived category. -/
@[stacks 05SA, stacks 05S9]
abbrev canonicalBoundedModel : DerivedCategory.Plus A ⥤ DerivedCategory B :=
  Functor.RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι

/-- The included canonical bounded-below unit, expressed over the public localization functor
`DerivedCategory.Plus.Qh`. -/
@[stacks 05SA, stacks 05S9]
noncomputable def canonicalBoundedUnit :
    source F ⟶ DerivedCategory.Plus.Qh ⋙ canonicalBoundedModel F :=
  Functor.whiskerRight (Functor.RightDerived.Bounded.unit F)
      DerivedCategory.Plus.ι ≫
    (Functor.associator DerivedCategory.Plus.Qh
      (Functor.RightDerived.Bounded.functor F) DerivedCategory.Plus.ι).hom

/-- The restriction of the unbounded total right-derived functor to the public bounded-below
derived category. -/
@[stacks 05SA, stacks 05S9]
abbrev canonicalUnboundedModel : DerivedCategory.Plus A ⥤ DerivedCategory B :=
  DerivedCategory.Plus.ι ⋙ RightDerived.Homotopy.functor F

variable [F.toBoundedBelowDerived.HasPointwiseRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]

end CategoryTheory.Functor.RightDerived.Homotopy.BoundedBelow
