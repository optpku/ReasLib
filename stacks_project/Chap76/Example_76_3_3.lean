/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient.Radicial
import StacksCheckRecall

/-!
# Universally injective but not radicial

The structure morphism of `[Spec algebraicQ / Gal(algebraicQ / ℚ)]` over
`Spec ℚ` is universally injective, but not radicial.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient

/- Example 76.3.3: the absolute Galois quotient over the rational spectrum is
universally injective but not radicial, with a nonempty reduced identity fibre. -/

