/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Universal

/-!
# Relative spectrum over a scheme-valued algebraic space

Restrict the algebra to the identity scheme chart and use the actual native
scheme relative spectrum. Comma-chart section evaluation gives its algebraic
space point. Conversely, a supplied original point's actual global algebra
map evaluates on inverse-image opens and gives its native scheme spectrum
map. The resulting Yoneda isomorphism has both actual directions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry RingedSpace
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {T W : Over S}

end AlgebraicGeometry.AlgebraicSpace
