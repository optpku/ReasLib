/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.RightExact
public import ReasLib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleValuedFunctor.Frobenius

variable (p : ℕ) [Fact p.Prime]

end ModuleValuedFunctor.Frobenius
