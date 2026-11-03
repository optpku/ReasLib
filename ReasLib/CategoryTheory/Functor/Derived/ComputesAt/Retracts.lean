/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Iso
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Direct Summands and Retracts of Computing Derived Values

The computation condition consists of pointwise existence together with an invertible
identity-denominator comparison.  In the situation of Stacks, Situation 05S7 (an exact functor of
triangulated categories and a saturated multiplicative system compatible with the triangulation),
Stacks 05T0 says that each summand of a binary biproduct computing a derived value computes it as
well.  Unlike the definedness statement 05SD (2), no Karoubian hypothesis on the target is needed:
the comparison `RF(X ⊕ Y) = F(X) ⊕ F(Y)` already identifies the summand values.

In a pretriangulated source every retract is a binary-biproduct summand: a split monomorphism
`X ⟶ Y` completes to a distinguished triangle with zero third morphism, which splits (Stacks 05QT,
mathlib `Pretriangulated.exists_iso_binaryBiproduct_of_distTriang`).  Hence 05T0 also gives
retract stability of the computing objects, again without any idempotent-completeness assumption.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open CategoryTheory Limits MorphismProperty ObjectProperty Pretriangulated

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]
  (S : MorphismProperty D) [IsSaturatedMultiplicativeSystem S]
  [S.IsCompatibleWithTriangulation]

section Biproduct

variable {X Y : D}

end Biproduct

end CategoryTheory.Functor
