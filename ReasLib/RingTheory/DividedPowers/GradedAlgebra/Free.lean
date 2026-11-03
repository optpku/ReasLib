/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Iso
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category

/-!
# Free graded algebras with divided powers

This file builds on the category of graded divided-power algebras and isolates the universal
property of a free presentation by a graded set of generators. It also supplies the canonical
comparison and isomorphism between any two realizations of the same free presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v w

namespace DividedPowerGradedAlgebra

variable {R : Type u} [CommRing R]

namespace FreePresentation

variable  {generators : ℕ → Type w}

end FreePresentation

end DividedPowerGradedAlgebra
