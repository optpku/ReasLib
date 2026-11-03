/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Sum.Factors
import StacksCheckRecall

/-!
# Lemma 71.6.8

If the product of the ideal sheaves of two closed subspaces of an algebraic
space cuts out an effective Cartier divisor, then both subspaces are effective
Cartier divisors and the given divisor is their sum.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 71.6.8 (1): if the product of the ideal sheaves of two closed subspaces
of an algebraic space cuts out an effective Cartier divisor, then the left
closed subspace is an effective Cartier divisor. -/

/- Lemma 71.6.8 (2): if the product of the ideal sheaves of two closed subspaces
of an algebraic space cuts out an effective Cartier divisor, then the right
closed subspace is an effective Cartier divisor. -/

/- Lemma 71.6.8 (3): if the product of the ideal sheaves of two closed subspaces
of an algebraic space equals the ideal sheaf of `D`, then `D` is isomorphic
over `X` to the sum of the two effective Cartier divisors. -/

/- If the product of the ideal sheaves of two effective Cartier divisors equals
the ideal sheaf of a closed subspace `D`, then `D` has the same ideal sheaf as
the sum of the two divisors. -/

end AlgebraicGeometry.AlgebraicSpace
