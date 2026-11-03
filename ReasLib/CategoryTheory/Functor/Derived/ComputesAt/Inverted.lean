/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived values of functors which invert denominators

A functor which already inverts the chosen denominator class needs no replacement before deriving.
This leaf records the source-strength everywhere-defined and computation statements, independently
of complexes or a particular localization model.

The statements require the calculus of fractions used in the source situation (a saturated
multiplicative system); without it, even `F = W.Q` need not have an essentially constant indexing
diagram. See `ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Stability` for a counterexample.
-/

universe vC vD uC uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

end CategoryTheory.Functor
