/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Separated.SchemeTheoreticallyDominant
import StacksCheckRecall

universe u

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

variable {S X Y : Scheme.{u}} [X.Over S] [Y.Over S]
variable (U : X.Opens)

/- Lemma 29.7.10: if two `S`-morphisms `f, g : X ⟶ Y` agree on an open subscheme
`U ⊆ X` whose scheme-theoretic closure is `X`, and `Y ⟶ S` is separated, then `f = g`. -/

end AlgebraicGeometry
