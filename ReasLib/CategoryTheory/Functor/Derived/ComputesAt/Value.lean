/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt

@[expose] public section

/-!
# Values at Objects Computing a Derived Functor

The identity-denominator leg or projection identifies the original value with the pointwise
derived value at every computing object.  This local API requires neither global definedness nor
a chosen model of the derived functor.
-/

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D) [S.ContainsIdentities]

/-- At an object computing the right-derived functor, the identity-denominator leg identifies
the original value with the pointwise right-derived value. -/
@[stacks 05SX "right-derived value at a computing object"]
noncomputable def RightDerived.ComputesAt.valueIso (X : D)
    [RightDerived.ComputesAt F S X] :
    F.obj X ≅ RightDerived.Value.obj F S X :=
  asIso (RightDerived.Value.ι F S (𝟙 X) (S.id_mem X))

/-- At an object computing the left-derived functor, the identity-denominator projection
identifies the pointwise left-derived value with the original value. -/
@[stacks 05SX "left-derived value at a computing object"]
noncomputable def LeftDerived.ComputesAt.valueIso (X : D)
    [LeftDerived.ComputesAt F S X] :
    LeftDerived.Value.obj F S X ≅ F.obj X :=
  asIso (LeftDerived.Value.π F S (𝟙 X) (S.id_mem X))

end CategoryTheory.Functor
