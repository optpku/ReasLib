/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyNoetherianTarget
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NoetherianAtSpecializations.Counterexample

/-!
# Locally Noetherian targets and the specialization example

This module re-exports the morphism property of having a locally Noetherian
target and the coordinate ring used in the specialization example. That ring is
the quotient of the complex polynomial ring on integer-indexed variables by
the products of distinct variables.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.LocallyNoetherianTarget

end AlgebraicGeometry.LocallyNoetherianTarget
