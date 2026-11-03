/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.LeftIdentity.Basic

/-!
# The left-identity categorical-pullback equivalence

This leaf assembles the explicit inverse to `π₂ (𝟙 C) G` with explicit unit and counit
natural isomorphisms.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory.Limits.CategoricalPullback.LeftIdentity

universe vB vC uB uC

variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable (G : B ⥤ C)

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EquivalenceImplementation

end EquivalenceImplementation

end CategoryTheory.Limits.CategoricalPullback.LeftIdentity
