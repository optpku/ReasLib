/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.KoszulLimit.Nonpositive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Nakayama vanishing

A derived-complete object is detected by its derived reduction modulo a finitely generated ideal.
The statement is kept separate from the module-level Nakayama theorem and from the powered-Koszul
proof route.

@stack 0G1U
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DerivedTensorProduct

universe u

namespace DerivedCategory.DerivedComplete

variable {A : Type u} [CommRing A]

end DerivedCategory.DerivedComplete
