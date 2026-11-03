/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InSets
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Projection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-fibred projection closure

This leaf owns the explicit relative and absolute projection instances for
discrete fibrations.
-/

@[expose] public section

universe u v uS vS uT vT

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace RelativeInertia.Projection.Sets

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {T : Type uT} [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C}

end RelativeInertia.Projection.Sets

namespace BasedCategory.Inertia.Projection.Sets

variable {C : Type u} [Category.{v} C]

end BasedCategory.Inertia.Projection.Sets

end CategoryTheory
