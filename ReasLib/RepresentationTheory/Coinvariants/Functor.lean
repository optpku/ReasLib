/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.RepresentationTheory.Coinvariants

/-!
# The coinvariants functor on monoid-algebra modules
-/

@[expose] public section

open CategoryTheory
open scoped MonoidAlgebra

noncomputable section

universe u v w

namespace MonoidAlgebra.Coinvariants

variable (Λ : Type u) (G : Type v) [Ring Λ] [Monoid G]

end MonoidAlgebra.Coinvariants
