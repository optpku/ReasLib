/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedAction
public import ReasLib.Algebra.Module.IdealPower.Submodule
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal-power factorization through the derived action

This leaf owns the reusable derived-category formulation of the eventual ideal-power
factorization.  The target is the two-variable derived tensor bifunctor, followed by the
canonical degree-zero action; no monoidal structure on the derived category is required.

@stack 064M
@stack 0928
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ModuleCat.DerivedAction

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IdealPower.Action

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.IdealPower.Action
