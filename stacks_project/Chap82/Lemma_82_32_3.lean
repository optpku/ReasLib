/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.ChernClass
import StacksCheckRecall

/-!
# Numerical intersections and iterated first-Chern caps
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Modules.Intersection

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 82.32.3: Let `k` be a field. Let `X` be a proper algebraic space over
`k`. Let `Z ⊂ X` be a closed subspace of dimension `d`. Let
`L 0, …, L (d - 1)` be invertible `𝒪_X`-modules. Then the intersection number
`(L 0 ⋯ L (d - 1) · Z)` of Definition 72.18.3 equals the Chow degree of
`c1(L 0) ∩ ⋯ ∩ c1(L (d - 1)) ∩ [Z]_d`. -/

end Modules.Intersection
end AlgebraicGeometry.AlgebraicSpace
