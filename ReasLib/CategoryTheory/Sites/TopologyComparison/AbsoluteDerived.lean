/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived direct image for an absolute topology comparison

For `τ' ≤ τ` on one category, the identity functor gives a direct image from `τ`-sheaves to
`τ'`-sheaves. This file owns that functor and its unbounded total right-derived functor without
introducing a slice object or a chapter dependency.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.Derived.Absolute

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

/-- The quasi-isomorphism denominator for the source homotopy category. -/
@[stacks 0EZF "absolute topology-comparison denominator"]
abbrev qis (J : GrothendieckTopology C) :
    MorphismProperty
      (HomotopyCategory (Sheaf J AddCommGrpCat.{max u v}) (up ℤ)) :=
  HomotopyCategory.quasiIso (Sheaf J AddCommGrpCat.{max u v}) (up ℤ)

section Derived

variable [HasSheafify τ AddCommGrpCat.{max u v}]
variable [HasSheafify τ' AddCommGrpCat.{max u v}]

end Derived

end CategoryTheory.GrothendieckTopology.Derived.Absolute

end
