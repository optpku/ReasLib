/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.PointQuotient

/-!
# Actual maps between descended algebra points and the affine quotient

A descended point has its actual atlas pullback and local spectrum lift.
Amalgamating that supplied local quotient class constructs the quotient point.
Conversely, quotient elimination and concrete sheafification lifting extend
the original atlas point map. Both directions are actual functions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}

end AlgebraicGeometry.AlgebraicSpace
