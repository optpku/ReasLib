/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Thickening.Flat
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsThickening

/- Lemma 76.18.4 (1): under the stated finiteness and cartesian hypotheses for
a commutative diagram of thickenings of algebraic spaces, `f'` is flat. -/

/- Lemma 76.18.4 (2): under the stated finiteness and cartesian hypotheses for
a commutative diagram of thickenings of algebraic spaces, `pY'` is flat at
every point of `|Y'|` in the image of `|f'|`. -/

end AlgebraicGeometry.AlgebraicSpace.IsThickening
