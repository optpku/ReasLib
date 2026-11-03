/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.GenericallyFinite
import StacksCheckRecall

/-!
# Equal δ-dimension morphisms of good integral algebraic spaces

In Situation 82.2.1, a morphism of good integral algebraic spaces of equal
`δ`-dimension over `B` either factors through a proper closed subspace of the
target or is dominant with finite function-field extension.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

universe u

/- Lemma 82.7.4: In Situation 82.2.1, a morphism over `B` between good integral
algebraic spaces with equal `δ`-dimensions either factors through a proper closed
subspace of the target or is dominant with finite function-field extension.
The dimensions are evaluated at generic points, whose residue fields are the
function fields; a proper closed subspace has point-set different from `Set.univ`. -/

-- The dominant case has finite generic residue-field extension.

