/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through stages of a colimit

This leaf identifies the image of the canonical representable-colimit comparison with the
morphisms that factor through one object of the diagram.  The formulation works in an arbitrary
category and does not require the indexing category to be filtered.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.Limits.colimitPost

variable {J : Type v} [SmallCategory J]
variable {C : Type u} [Category.{v} C]

/-- A morphism into a colimit factors through a single stage of the diagram. -/
@[stacks 05NN "factorization through a colimit stage"]
def FactorsThroughStage {A : C} (B : J ⥤ C) [HasColimit B]
    (f : A ⟶ colimit B) : Prop :=
  ∃ (j : J) (g : A ⟶ B.obj j), g ≫ colimit.ι B j = f

end CategoryTheory.Limits.colimitPost
