/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.RiemannHurwitz
public import ReasLib.AlgebraicGeometry.Curve.GenericallyEtale
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Curve

/- Lemma 53.12.2: for a morphism of smooth proper curves over a field satisfying the
finite-separable function-field condition, with constant global functions and genera `gX` and
`gY`, the genus formula is `2 * gX - 2 = (2 * gY - 2) * deg(f) + deg(R)`, where `R` is the
effective Cartier divisor defined by the Kähler different. -/

end AlgebraicGeometry.Curve
