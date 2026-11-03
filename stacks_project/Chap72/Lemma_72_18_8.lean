/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.EffectiveCartier
import StacksCheckRecall

/-!
# Lemma 72.18.8

The intersection number of invertible modules with a closed subspace equals the
finite-difference coefficient of the remaining factors on an effective Cartier
divisor cut out by the first restriction.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Intersection

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 72.18.8: if `k` is a field, `X` is proper over `k`, `Z ⊂ X` is a closed subspace of
dimension `d`, `L 0, …, L (d - 1)` are invertible `𝒪_X`-modules, and `D ⊂ Z` is an effective
Cartier divisor with `(L 0)|_Z ≅ 𝒪_Z(D)`, then
`(L 0 ⋯ L (d - 1) · Z) = (L 1 ⋯ L (d - 1) · D)`. -/

end AlgebraicGeometry.AlgebraicSpace.Modules.Intersection
