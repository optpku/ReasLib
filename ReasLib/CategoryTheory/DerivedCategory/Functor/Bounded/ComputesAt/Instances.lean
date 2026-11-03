/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.ComputesAt.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting bounded and unbounded computing objects

Unbounded computation canonically supplies bounded computation and is therefore registered as a
one-way instance.  The converse is exposed as an ordinary theorem, so applications can transport
a known bounded computing object without creating a typeclass loop.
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
  [RightDerived.ComputesAt (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ)) K.obj]

variable (L : HomotopyCategory.Minus A)
  [LeftDerived.ComputesAt (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ)) L.obj]

end

end CategoryTheory.Functor
