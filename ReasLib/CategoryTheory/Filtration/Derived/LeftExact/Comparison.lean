/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Composition
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.RightDerived
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact
public import ReasLib.CategoryTheory.Filtration.GradedPiece.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right

/-!
# Comparisons for left-exact filtered right-derived functors

This leaf owns the source-faithful comparisons for associated graded pieces and for forgetting
finite filtrations.  The comparison maps are assembled from the canonical localization units and
ordinary right-derived functor units; the generic right-derived uniqueness maps remain in
`BoundedFunctor.RightDerived`.
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.GradedPiece

variable {A : Type u₁} {B : Type u₂}
  [_root_.CategoryTheory.Category.{v₁} A]
  [_root_.CategoryTheory.Category.{v₂} B]
  [Abelian A] [Abelian B]

/-- The functor sending a finite filtered object to the image under a left-exact functor of
its `p`-th graded piece. -/
noncomputable abbrev termwiseFunctor (T : A ⥤ₗ B) (p : ℤ) :
    DecreasingFilteredObject.Finite.category A ⥤ B :=
  DecreasingFilteredObject.Finite.AssociatedGraded.functor A ⋙ GradedObject.eval p ⋙ T.obj

variable [HasDerivedCategory A] [HasDerivedCategory B]
variable [HasDerivedCategory (GradedObject ℤ A)]
  [HasDerivedCategory (GradedObject ℤ B)]

namespace gradedPieceIso

variable (T : A ⥤ₗ B) [EnoughInjectives A] (p : ℤ)

end gradedPieceIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.GradedPiece

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.Forget

variable {A : Type u₁} {B : Type u₂}
  [_root_.CategoryTheory.Category.{v₁} A]
  [_root_.CategoryTheory.Category.{v₂} B]
  [Abelian A] [Abelian B]
variable [HasDerivedCategory A] [HasDerivedCategory B]
variable [HasDerivedCategory (GradedObject ℤ A)]
  [HasDerivedCategory (GradedObject ℤ B)]

namespace forgetIso

variable (T : A ⥤ₗ B) [EnoughInjectives A]

end forgetIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Plus.LeftExact.Forget
