/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.StandardNeighborhood
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Theorem 41.12.3: an étale morphism at a point has, over any fixed affine target
neighborhood, an affine source neighborhood openly immersed into a standard étale presentation
by a monic polynomial localized at its derivative. -/

