/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.Frobenius
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

universe u

namespace AlgebraicGeometry.Curve

/- Lemma 53.13.4: for a nonconstant morphism of proper nonsingular curves over a
field of characteristic `p > 0`, with smooth source and purely inseparable induced
function-field extension, there is a unique `n : ℕ` and a unique over-`k` isomorphism
`Y ≅ Scheme.pPowerTwist X.hom n` through which the morphism is
`Scheme.iteratedRelativeFrobenius X.hom n`. -/

end AlgebraicGeometry.Curve
