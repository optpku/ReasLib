/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.Algebra.Category.ModuleCat.SquareZero
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.SquareZero

@[expose] public section

/-!
# Dual-number modules as square-zero differentials

A module over `R[ε]` is equivalently an `R`-module with a square-zero endomorphism. This file
builds that equivalence using the algebra-independent API in `ModuleCat.SquareZero`.
-/

universe u v

open CategoryTheory
open scoped DualNumber

namespace ModuleCat

namespace DualNumber.Differential

variable {R : Type u} [CommRing R]

end DualNumber.Differential

end ModuleCat
