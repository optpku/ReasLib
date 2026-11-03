/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Representable.Lifted
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Composition
public import ReasLib.CategoryTheory.Functor.OverIso

/-!
# Transport of representable categories fibred in groupoids

Representability under change of base and equivalence of total categories.
-/

@[expose] public section

universe u v wZ vZ wP vP wQ vQ

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/- Proof strategy: choose a canonical slice presentation of `Q`, compose it with `e`, and
strictify the comparison over `C`; groupoid fibredness upgrades the total equivalence to a
bicategorical equivalence over the base. -/

/- Proof strategy: apply `IsRepresentable.ofTotalEquivalence` to `e` in one direction and to a
chosen quasi-inverse, equipped with the inverse projection comparison, in the other. -/

/- Proof strategy: choose a lifted slice presentation of `Q`, compose it with `e`, and strictify
the resulting comparison over `C`; groupoid fibredness upgrades it to an equivalence in the
source saturated owner. -/

/- Proof strategy: apply `IsRepresentable.Lifted.ofTotalEquivalence` to `e` and to a chosen
quasi-inverse, using the inverse of the projection comparison for the reverse implication. -/

/- Proof strategy: apply `IsRepresentable.ofTotalEquivalence hQ e.functor e.iso`. -/

/- Proof strategy: use `IsRepresentable.ofOverIso` for the forward implication and apply it to
`e.inverse` for the reverse implication. -/

/- Proof strategy: apply `IsRepresentable.Lifted.ofTotalEquivalence hQ e.functor e.iso`. -/

/- Proof strategy: apply `IsRepresentable.Lifted.ofOverIso` in both directions, using
`e.inverse` for the reverse direction. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
