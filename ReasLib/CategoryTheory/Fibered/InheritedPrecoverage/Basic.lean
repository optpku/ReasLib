/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.MorphismProperty
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Pullback.Basic
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Property

/-!
# Inherited precoverage on the total category of a fibered category

For a precoverage `J` on `C` and a functor `p : S ⥤ C`, the inherited precoverage on `S`
consists of represented families whose arrows are all strongly cartesian and whose image is
`J`-covering in the base.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory

open Limits

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]

namespace Precoverage

/-- The inherited precoverage consists of families whose arrows are
strongly cartesian and whose image is covering in the base. -/
@[stacks 06NU]
def stronglyCartesianLift (J : Precoverage C) (p : S ⥤ C) : Precoverage S :=
  (Functor.IsStronglyCartesian.property p).precoverage ⊓ J.comap p

variable (J : Precoverage C) (p : S ⥤ C)

namespace StronglyCartesianLift

end StronglyCartesianLift

end Precoverage

end CategoryTheory
