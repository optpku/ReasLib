/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.K0.GrothendieckGroup
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bifunctorial Maps on Triangulated Grothendieck Groups

A bifunctor that is triangulated in each variable induces a biadditive map on
zeroth Grothendieck groups.  This construction is independent of any monoidal
interpretation of the bifunctor.
-/

open CategoryTheory.Limits

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.TriangulatedK0.Bifunctor

variable {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁]
  [HasZeroObject D₁] [HasShift D₁ ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D₁ n)] [Pretriangulated D₁]
variable {D₂ : Type u₂} [Category.{v₂} D₂] [Preadditive D₂]
  [HasZeroObject D₂] [HasShift D₂ ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D₂ n)] [Pretriangulated D₂]
variable {D₃ : Type u₃} [Category.{v₃} D₃] [Preadditive D₃]
  [HasZeroObject D₃] [HasShift D₃ ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D₃ n)] [Pretriangulated D₃]

variable (F : D₁ ⥤ D₂ ⥤ D₃)
variable [∀ X : D₁, (F.obj X).CommShift ℤ]
variable [∀ X : D₁, (F.obj X).IsTriangulated]
variable [∀ Y : D₂, (F.flip.obj Y).CommShift ℤ]
variable [∀ Y : D₂, (F.flip.obj Y).IsTriangulated]

end CategoryTheory.TriangulatedK0.Bifunctor
