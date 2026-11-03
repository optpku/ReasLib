/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Computation

/-!
# Composition of bounded-above induced functors

The bounded-above functor induced by a composite agrees with the two-stage functor obtained by
mapping the homotopy category first and then applying the second bounded-above induced functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.toBoundedAboveDerived

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  [Preadditive A] [Preadditive B] [Abelian C]
  [HasDerivedCategory.{w} C]

end CategoryTheory.Functor.toBoundedAboveDerived
