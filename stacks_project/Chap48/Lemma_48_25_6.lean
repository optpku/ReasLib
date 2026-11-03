/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein.Composition
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/- Lemma 48.25.6 (1): Gorensteinness at compatible points is preserved by
composition when the fibres of both morphisms and their composite are locally
Noetherian. -/

/- Lemma 48.25.6 (2): the composite of Gorenstein morphisms is Gorenstein when
all three fibre families are locally Noetherian. -/

/- Lemma 48.25.6 (3): if a composite is Gorenstein at `x` and its first factor
is flat there, then both factors are Gorenstein at the corresponding points. -/

/- Lemma 48.25.6 (4): if a composite is Gorenstein and its first factor is
flat, then the first factor is Gorenstein and the second is Gorenstein at every
point in the image of the first. -/

end AlgebraicGeometry
