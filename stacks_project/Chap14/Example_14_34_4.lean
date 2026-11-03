/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.AlternatingFace
import StacksCheckRecall

@[expose] public section

/-!
@stack 0G5T

# Example 14.34.4

Let `R` be a ring and `M` an `R`-module.  The source's simplicial module `X(M)` is the evaluated
canonical comonad resolution.  All construction data and the two derived comparison properties
are owned by `ModuleCat.FreeForgetResolution`; this file is intentionally only a chapter-facing
recall surface.
-/

open CategoryTheory
open CategoryTheory.ModuleCat.FreeForgetResolution
open Opposite
open scoped Simplicial IteratedEndofunctor

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]
variable (M : ModuleCat R)
variable (n : ℕ) (x : M)

/- Example 14.34.4: the iterated free-forgetful resolution and its augmentation. -/

@[stacks 0G5T "Example 14.34.4 (iterated canonical generators)"]
#check (freeMk.iterate M n x : (functor R) ⁺⦋n⦌.obj M)

end CategoryTheory.ModuleCat.FreeForgetResolution
