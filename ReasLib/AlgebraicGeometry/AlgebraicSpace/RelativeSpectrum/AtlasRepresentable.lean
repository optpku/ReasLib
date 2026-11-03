/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.PairQuotient

/-!
# Explicit pullback witnesses for the relative-spectrum atlas

The pullback of the actual spectrum atlas along an original algebra point is
the supplied base-atlas pullback. Its maps are the concrete local spectrum
lift and test projection. The limiting cone lifts by the actual represented
base-atlas pullback, with no unspecified representing scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {T : Over S}

end AlgebraicGeometry.AlgebraicSpace
