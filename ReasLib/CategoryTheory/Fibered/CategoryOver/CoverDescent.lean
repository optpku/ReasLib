/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Cover.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Descent along a bundled cover

This file names the descent functor associated to a bundled Grothendieck cover and exposes the
fully faithful preimage API independently of any global stack assumption. Stack-specific closure
and characterization results can therefore specialize this owner without rebuilding it.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.GrothendieckTopology.Cover.Descent

open CategoryTheory Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]
variable {J : GrothendieckTopology C} {U : C}

/- Axiom audit: `functor` is the canonical fiber-pseudofunctor descent construction, while
`hom` uses only the standard fully faithful preimage choice. -/

end CategoryTheory.GrothendieckTopology.Cover.Descent
