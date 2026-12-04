/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Grothendieck abelian categories of modules

This module re-exports Mathlib's results that modules over a ring form a Grothendieck
abelian category. Filtered colimits, coproducts, and products are exact, and the ring
viewed as a module over itself gives a separator.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe r w
namespace ModuleCat
variable (R : Type r) [Ring R]

end ModuleCat
