/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.StandardNeighborhood
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 33.18.3 (1): an unramified morphism at a point has, over any fixed affine target
neighborhood, an affine source neighborhood immersed into a standard étale presentation by a
monic polynomial localized at its derivative. -/

/- Lemma 33.18.3 (2): when the morphism is étale at the point, the immersion into the standard
étale presentation can be chosen to be an open immersion. -/

