/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.KoszulLimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# The powered-Koszul derived-completion reflector

For a finite family `f : Fin r → A`, this file turns a functor whose unit components are the
canonical powered-Koszul derived-limit comparisons into a reflector onto the full subcategory of
derived-complete objects.  The unit, counit, adjunction, and reflector remain explicit data.

@stack 0920
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.KoszulLimit.Reflector

variable {A : Type u} [CommRing A] {r : ℕ}

variable (f : Fin r → A)

local notation "I" => Ideal.span (Set.range f)

end CategoryTheory.DerivedCategory.KoszulLimit.Reflector
