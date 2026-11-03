/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.Components
import StacksCheckRecall

/-!
# Lemma 72.18.6

The intersection number of invertible modules with a closed subspace proper over
a field is the length-weighted sum of the intersection numbers of its
top-dimensional irreducible components.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory TopologicalSpace
open scoped AlgebraicGeometry BigOperators

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules
namespace Intersection

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 72.18.6: in the situation of Definition 72.18.3, let `Z i ⊂ Z` be the
irreducible components of dimension `d`. Let
`m i = length_{𝒪_{X, x̄ i}}(𝒪_{Z, x̄ i})` where `x̄ i` is a geometric generic
point of `Z i`. Then
`(L 0 ⋯ L (d - 1) · Z) = ∑ m i (L 0 ⋯ L (d - 1) · Z i)`. -/

end Intersection
end AlgebraicGeometry.AlgebraicSpace.Modules
