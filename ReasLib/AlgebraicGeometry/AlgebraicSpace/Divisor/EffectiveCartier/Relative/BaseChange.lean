/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage

/-!
# Base change of relative effective Cartier divisors on algebraic spaces

An effective Cartier divisor on an algebraic space which is flat over the base
remains effective Cartier after base change along a morphism from a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsRelativeEffectiveCartierDivisor

end AlgebraicGeometry.AlgebraicSpace.IsRelativeEffectiveCartierDivisor
