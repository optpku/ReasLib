/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.ChartEvaluationCover

/-!
# Evaluate algebra sections on the concrete chart spectrum

Both scheme charts may be nonaffine. Restrict a morphism into the constructed
chart spectrum to the inverse images of the target's affine opens, use the
actual local spectrum identifications and affine scalar-extension evaluation,
then amalgamate the resulting ring maps on the test scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {E : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
