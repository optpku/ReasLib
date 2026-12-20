/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The underlying module of a commutative algebra under a ring

@stack 08NA

An object of `Under A` is canonically a commutative `A`-algebra, hence in particular an
`A`-module.  This file owns that forgetful functor independently of any resolution built from it.
-/

@[expose] public section

open CategoryTheory

universe u

namespace CommRingCat.Under

variable (A : CommRingCat.{u})

/-- The forgetful functor from commutative rings under `A` to `A`-modules. -/
@[stacks 08NA "underlying module of a commutative algebra under a ring"]
abbrev forgetToModule : Under A ⥤ ModuleCat A :=
  (commAlgCatEquivUnder A).inverse ⋙
    forget₂ (CommAlgCat A) (AlgCat A) ⋙ forget₂ (AlgCat A) (ModuleCat A)

end CommRingCat.Under
