/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.Transport
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Final
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFractionColimit

/-!
# Derived definedness on denominator categories

The comma-category diagrams in the canonical definitions of pointwise derived functors can be
tested on ordinary target or source denominators.  This file owns those smaller diagrams and the
Prop-valued comparison API.  Concrete comparisons of their (co)limits with pointwise derived
values live in `PointwiseValue/Denominator`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace RightDerived.Denominator

/-- The target-denominator diagram which computes the pointwise right-derived value at `X`. -/
@[stacks 05S9 "target-denominator diagram for a pointwise right-derived value"]
noncomputable abbrev diagram (F : C ⥤ D) (S : MorphismProperty C) (X : C) :
    MorphismProperty.Under S ⊤ X ⥤ D :=
  MorphismProperty.Under.toCostructuredArrow S X ⋙
    CostructuredArrow.proj S.Q (S.Q.obj X) ⋙ F

end RightDerived.Denominator

namespace LeftDerived.Denominator

/-- The source-denominator diagram which computes the pointwise left-derived value at `X`. -/
@[stacks 05S9 "source-denominator diagram for a pointwise left-derived value"]
noncomputable abbrev diagram (F : C ⥤ D) (S : MorphismProperty C) (X : C) :
    MorphismProperty.Over S ⊤ X ⥤ D :=
  MorphismProperty.Over.toStructuredArrow S X ⋙
    StructuredArrow.proj (S.Q.obj X) S.Q ⋙ F

end LeftDerived.Denominator

end CategoryTheory.Functor
