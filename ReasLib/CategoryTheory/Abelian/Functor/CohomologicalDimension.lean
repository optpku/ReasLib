/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomological dimension of an additive functor

This module packages uniform vanishing and coproduct preservation for the right-derived functors
of an additive functor.  It is independent of any geometric realization of the source category.
-/

open CategoryTheory.Limits CategoryTheory.ObjectProperty

universe v₂ u₂ v₁ u₁

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- The right-derived functors of `F` carry objects satisfying `P` to objects satisfying `Q`
in every degree. -/
@[stacks 0D6U "right-derived functors on object properties"]
def MapsRightDerived (P : ObjectProperty A) (Q : ObjectProperty B) : Prop :=
  ∀ n : ℕ, P ≤ Q.inverseImage (F.rightDerived n)

/-- The right-derived functors of `F` vanish above `d` on objects satisfying `P`. -/
@[stacks 0D6U "relative cohomological dimension"]
def HasCohomologicalDimensionLEOn (P : ObjectProperty A) (d : ℤ) : Prop :=
  ∀ n : ℕ, d < (n : ℤ) → ∀ ⦃X : A⦄, P X → IsZero ((F.rightDerived n).obj X)

/-- The right-derived functors of `F` vanish in every natural-number degree strictly above `d`. -/
def HasCohomologicalDimensionLE (d : ℤ) : Prop :=
  ∀ n : ℕ, d < (n : ℤ) → ∀ X : A, IsZero ((F.rightDerived n).obj X)

/-- The right-derived functors of `F` vanish above a uniform finite bound. -/
@[stacks 0F5Z "finite cohomological dimension", stacks 09J7 "finite cohomological dimension"]
def HasFiniteCohomologicalDimension : Prop :=
  ∃ d : ℤ, F.HasCohomologicalDimensionLE d

/-- Every right-derived functor of `F` preserves coproducts indexed in the maximal universe of
the source category. -/
@[stacks 0F5Z "cohomology commutes with coproducts"]
def PreservesCoproductsOfRightDerived : Prop :=
  ∀ (n : ℕ) (I : Type (max u₁ v₁)),
    PreservesColimitsOfShape (Discrete I) (F.rightDerived n)

end CategoryTheory.Functor
