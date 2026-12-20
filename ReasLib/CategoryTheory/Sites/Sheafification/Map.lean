/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms presenting sheafifications

A morphism of presheaves presents its target as a sheafification when it is inverted by
sheafification and its target is already a sheaf. This formulation uses the canonical
localizing class `GrothendieckTopology.W` and is independent of any chosen sheafification
functor.
-/

@[expose] public section

universe uC vC uA vA

namespace CategoryTheory.Presheaf

variable {C : Type uC} [Category.{vC} C]
variable {A : Type uA} [Category.{vA} A]

/-- A presheaf morphism presents its target as a sheafification when it belongs to the
sheafification localizing class and its target is a sheaf. -/
@[stacks 02ZP "presheaf morphism presenting a sheafification",
  stacks 02ZN "stackification Hom-presheaf sheafification predicate"]
def IsSheafification
    (J : GrothendieckTopology C) {P Q : Cᵒᵖ ⥤ A} (f : P ⟶ Q) : Prop :=
  J.W f ∧ IsSheaf J Q

end CategoryTheory.Presheaf
