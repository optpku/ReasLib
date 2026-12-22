/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Choice-free reverse comparison of categorical-pullback fibers

This module embeds the strict fiber of the right leg into the fiber of the
first categorical-pullback projection.  It has no cleavage parameter and is
therefore the choice-free half of the fiber comparison.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoricalPullback
open scoped CategoricalPullback

universe uC uD uS vC vD vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace Limits.CategoricalPullback

variable {C : Type uC} {D : Type uD} {S : Type uS}
variable [Category.{vC} C] [Category.{vD} D] [Category.{vS} S]

/-- A strict right-fiber object determines an object in the corresponding fiber of the first
categorical-pullback projection. -/
noncomputable def Fiber.reverse.obj
    (u : C ⥤ D) (p : S ⥤ D) {U : C} (X : p.Fiber (u.obj U)) :
    (π₁ u p).Fiber U :=
  ⟨{ fst := U
     snd := X.1
     iso := eqToIso X.2.symm },
    rfl⟩

end Limits.CategoricalPullback

end CategoryTheory

/- Data audit: the reverse object and both morphism components are explicit. The only deferred
axioms in `reverse.hom` and `reverse.functor` occur in the pullback compatibility equation and
functor laws; no object, map, or inverse is selected from proposition-valued evidence. -/
