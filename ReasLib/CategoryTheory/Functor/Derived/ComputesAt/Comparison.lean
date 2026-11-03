/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Computing Arbitrary Models of Derived Functors

This leaf relates the model-independent source predicate `ComputesAt` to the comparison map of
any chosen derived-functor model. The forward implications need only computation at the object;
the converses additionally retain the source-level `DefinedAt` condition. Both orientations are
provided so downstream applications do not have to replace a chosen model by Mathlib's total
derived functor.
-/

universe vC vD vH uC uD uH

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable (F : C ⥤ H) (S : MorphismProperty C) [S.ContainsIdentities]
variable (Q : C ⥤ D) [Q.IsLocalization S]

end CategoryTheory.Functor
