/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived Functors of Functors Inverting a Localization Class

If a functor already inverts the chosen denominators, its localization lift is simultaneously a
left- and right-derived model. This leaf records model-independent uniqueness as
`IsIsomorphic`, avoiding a public choice of an isomorphism that depends on a derived-functor
proof witness.
-/

universe vC vD vH uC uD uH

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable (F : C ⥤ H) (W : MorphismProperty C)
variable (L : C ⥤ D) [L.IsLocalization W]

end CategoryTheory.Functor
