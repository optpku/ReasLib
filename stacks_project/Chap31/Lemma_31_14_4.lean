/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum.AssociatedSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

/- Lemma 31.14.4: for effective Cartier divisors `D₁` and `D₂` on a scheme, there is a unique
isomorphism from the tensor product of their associated sheaves to the associated sheaf of their
sum which carries the pure tensor of their canonical sections to the canonical section of the
sum. -/

