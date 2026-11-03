/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Flat
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formulas for ordinary right derived functors

The canonical projection-formula mate may be right-derived after comparing derivation with
exact tensor functors on both sides.  This file owns that categorical construction; geometric
libraries only need to supply flatness, preservation of injectives, and dualizability.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction.RightDerived

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable [MonoidalCategory C] [BraidedCategory C]
variable [MonoidalCategory D] [BraidedCategory D]
variable [MonoidalPreadditive C] [MonoidalPreadditive D]
variable {L : Functor C D} {R : Functor D C} [L.Monoidal] [R.Additive]
variable [HasInjectiveResolutions D]

end CategoryTheory.Adjunction.RightDerived

namespace CategoryTheory.IsRightDualizable.RightDerived

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable [MonoidalCategory C] [BraidedCategory C]
variable [MonoidalCategory D] [BraidedCategory D]
variable [MonoidalPreadditive C] [MonoidalPreadditive D]
variable {L : Functor C D} {R : Functor D C} [L.Monoidal] [R.Additive]
variable [HasInjectiveResolutions D]

end CategoryTheory.IsRightDualizable.RightDerived
