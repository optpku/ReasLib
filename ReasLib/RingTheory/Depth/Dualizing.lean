/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.Algebra.Regular.Defs

/-!
# Dualizing complexes and Serre conditions

This module re-exports the intrinsic definition of a dualizing complex over a
Noetherian commutative ring and Serre's conditions for rings and modules.
Condition `(R_k)` tests regularity in codimension at most `k`, while `(S_k)`
imposes a lower bound on depth at each prime. The module also exports the
definitions of regular elements.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace SerreConditionS

end SerreConditionS
