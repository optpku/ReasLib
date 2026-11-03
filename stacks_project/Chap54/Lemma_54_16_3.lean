/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FormalNeighborhood.ExceptionalCurve

import StacksCheckRecall

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.FormalNeighborhood

variable {X : Scheme.{u}} [IsNoetherian X]
variable (E : X.IdealSheafData) 

/- Lemma 54.16.3 (1): the inverse limit of the section rings of the positive infinitesimal
neighborhoods of an exceptional curve of the first kind is a regular local ring. -/

/- Lemma 54.16.3 (2): the formal-neighborhood ring of an exceptional curve of the first kind
is a complete local ring. -/

/- Lemma 54.16.3 (3): the formal-neighborhood ring of an exceptional curve of the first kind
has Krull dimension two. -/

/- Lemma 54.16.3 (4): the kernel of the projection to positive stage `n` is the `(n + 1)`st
power of the maximal ideal. -/

end AlgebraicGeometry.Scheme.FormalNeighborhood
