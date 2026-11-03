/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Left
public import ReasLib.CategoryTheory.NatTrans.IsIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Natural Transformations

This leaf gives generic isomorphism criteria for natural transformations
between total left-derived functors.  It is independent of tensor products,
complexes, and any chosen localization model.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.LeftDerived

variable {K : Type u₁} {H : Type u₂}
variable [Category.{v₁} K] [Category.{v₂} H]

end CategoryTheory.Functor.LeftDerived
