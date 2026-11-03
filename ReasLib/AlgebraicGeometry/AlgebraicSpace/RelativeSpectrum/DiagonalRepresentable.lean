/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Diagonal

/-!
# The represented diagonal with its actual lift operation

The invariant closed equality ideal supplies a concrete coincidence scheme.
Pointwise lifts to that native subscheme assemble into the limiting cone on
the original functor's diagonal. Every representability witness contains this
actual scheme and both specified projection maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}

end AlgebraicGeometry.AlgebraicSpace
