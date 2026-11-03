/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Inferring bounded derived definedness

For a one-sided bounded homotopy object, unbounded source-definedness canonically supplies the
corresponding bounded source-definedness.  Only this downstream direction is registered, so the
equivalence theorems do not create typeclass loops.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

section

variable (F : A ⥤ B) [F.Additive]

variable (K : HomotopyCategory.Plus A)
  [RightDerived.DefinedAt (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ)) K.obj]

variable (L : HomotopyCategory.Minus A)
  [LeftDerived.DefinedAt (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ)) L.obj]

variable [RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
  (HomotopyCategory.quasiIso A (up ℤ))]

end

section

variable (F : A ⥤ B) [F.Additive]
  [LeftDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ))]

end

end CategoryTheory.Functor
