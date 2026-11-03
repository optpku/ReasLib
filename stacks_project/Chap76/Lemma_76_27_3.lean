/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.Locality

/-!
# Characterizations of Gorenstein morphisms of algebraic spaces

Both global Gorensteinness and Gorensteinness at a point are characterized by
flatness and Gorenstein fibres when the fibres are locally Noetherian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.27.3 (1): Global Gorensteinness is equivalent to flatness and
Gorenstein fibres after some, equivalently every, étale scheme chart. -/

/- Lemma 76.27.3 (2): Gorensteinness at a point is equivalent to flatness of
the canonical étale local-ring map and Gorensteinness of its closed fibre. -/

end AlgebraicGeometry.AlgebraicSpace
