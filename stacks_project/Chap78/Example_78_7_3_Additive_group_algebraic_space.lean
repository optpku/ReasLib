/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.AdditiveGroup

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicSpace
open scoped AlgebraicGeometry CategoryTheory.MonObj

universe u

/- Example 78.7.3 (Additive group algebraic space) (1): for every algebraic space `B` over
a scheme `S`, the additive group over `B` is a commutative group object in `Over B`. -/

/- Example 78.7.3 (Additive group algebraic space) (2): the representing object is
`B ×_S 𝔾ₐ[S]`, with the first projection as its structure morphism to `B`. -/

/- Example 78.7.3 (Additive group algebraic space) (3): its points on every scheme over `B`
are group-isomorphic to the additive global sections of that scheme. -/

/- Example 78.7.3 (Additive group algebraic space) (4): this representation is natural;
precomposition of points along schemes over `B` corresponds to pullback of sections. -/

