/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FreeForgetResolution.Generators

/-!
@stack 0G5U

# Finite-sum formulas for free-forgetful resolution generators

This leaf records the coefficientwise face and degeneracy formulas for finite families, `Finset`
supports, and `Finsupp` supports. The generator-level owners live in `Generators`.
-/

@[expose] public section

open CategoryTheory

universe u uι uκ

namespace CategoryTheory.ModuleCat.FreeForgetResolution

variable (R : Type u) [Ring R]

/-!
The statements below are the finite-support core of the coefficientwise formulas. The
ambient-`Fintype` versions above remain the source-facing entry points; downstream arguments
should use these `Finset`/`Finsupp` forms whenever only a local finite support is available.
-/

end CategoryTheory.ModuleCat.FreeForgetResolution
