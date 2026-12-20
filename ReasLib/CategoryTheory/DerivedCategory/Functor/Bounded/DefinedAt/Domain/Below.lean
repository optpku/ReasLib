/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded.Refinement
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Domain
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below comparison on the ambient source-defined domain

For a fixed additive functor, the bounded-below homotopy objects at which the ambient
right-derived diagram is essentially constant form a canonical full subcategory.  On this common
domain the bounded and ambient pointwise-value constructions are functors and their objectwise
comparisons assemble into a natural isomorphism.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived.Value.BoundedBelow

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

/-- The property of bounded-below homotopy objects where the ambient right-derived diagram is
essentially constant. -/
@[stacks 05T5 "ambient source-defined bounded-below objects"]
abbrev objects (F : A ⥤ B) [F.Additive] : ObjectProperty (HomotopyCategory.Plus A) :=
  (RightDerived.DefinedAt.objects (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso A (up ℤ))).inverseImage (HomotopyCategory.Plus.ι A)

/-- The full subcategory of ambient source-defined bounded-below homotopy objects. -/
@[stacks 05T5 "ambient source-defined bounded-below domain"]
abbrev Domain (F : A ⥤ B) [F.Additive] := (objects F).FullSubcategory

namespace Domain.toBounded

end Domain.toBounded

namespace Domain.toAmbient

end Domain.toAmbient

namespace natIso

end natIso

namespace natIso

end natIso

namespace boundedFunctor

end boundedFunctor

namespace ambientFunctor

end ambientFunctor

end CategoryTheory.Functor.RightDerived.Value.BoundedBelow
