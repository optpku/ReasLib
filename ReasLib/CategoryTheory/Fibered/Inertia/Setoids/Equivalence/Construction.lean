/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Closure.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-! # Inertia equivalences for categories fibred in setoids -/

@[expose] public section

universe u v vS w uY vY

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace BasedCategory.RelativeInertia.forget

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vS, max w vS} C} {Y : BasedCategory.{vY, uY} C}

end BasedCategory.RelativeInertia.forget

namespace BasedCategory.Inertia.forget

variable {C : Type u} [Category.{v} C]

end BasedCategory.Inertia.forget
end CategoryTheory
