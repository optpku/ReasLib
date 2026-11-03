/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CohenMacaulay.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/- Lemma 37.22.4 (1): Cohen--Macaulayness at compatible points is preserved
by composition when the fibres of both morphisms and their composite are
locally Noetherian. -/

/- Lemma 37.22.4 (2): the composite of Cohen--Macaulay morphisms is
Cohen--Macaulay when all three fibre families are locally Noetherian. -/

/- Lemma 37.22.4 (3): if a composite is Cohen--Macaulay at `x` and its first
factor is flat there, then both factors are Cohen--Macaulay at the corresponding
points. -/

/- Lemma 37.22.4 (4): if a composite is Cohen--Macaulay and its first factor
is flat, then the first factor is Cohen--Macaulay and the second is
Cohen--Macaulay at every point in the image of the first. -/

end AlgebraicGeometry
