/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.Construction
public import ReasLib.CategoryTheory.Adjunction.Iteration

/-!
# Generators in the free-forgetful resolution

This leaf owns the iterated free generators and the generator-level formulas for the counit,
comultiplication, faces, and degeneracies. Finite linear-combination formulas are kept in the
separate `Generators.FiniteSums` leaf.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.IteratedEndofunctor

universe u

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]

/-- The `(n + 1)`-fold free generator of an element, valued in the corresponding positive
iterate of the free-forgetful endofunctor. The recursion is the generic adjunction-unit
iteration specialized to `ModuleCat.adj`. -/
@[stacks 0G5T "iterated free-module generator"]
noncomputable abbrev freeMk.iterate {R : Type u} [Ring R] (M : ModuleCat R) :
    (n : ℕ) → M → ((functor R) ⁺⦋n⦌).obj M :=
  fun n ↦ CategoryTheory.Adjunction.unit.iterateApp (ModuleCat.adj R) M n

end CategoryTheory.ModuleCat.FreeForgetResolution
