/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType

/-!
# Surjective morphisms of formal algebraic spaces

A morphism of formal algebraic spaces is surjective when the induced map of
algebraic-space reductions is a surjective morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/- The induced morphism of algebraic-space reductions along a morphism of
formal algebraic spaces, as the unique factor of `reductionι X ≫ f` through
`reductionι Y`. -/

/- `mapReduction f` factors `reductionι X ≫ f` through `reductionι Y`. -/

/- A morphism of reductions over `f` equals `mapReduction f`. -/

/- Reduction sends identity morphisms to identity morphisms. -/

/- Reduction preserves composition. -/

/- A morphism of formal algebraic spaces is surjective if the induced map of
underlying reduced algebraic spaces is surjective. -/

/- The legacy surjectivity class is equivalent to the predicate on explicit reductions. -/

/- On morphisms of algebraic spaces, viewed as formal algebraic spaces via
`instIsFormalAlgebraicSpace_functorOfPoints`, surjectivity agrees with
`AlgebraicSpace.Surjective`. -/

namespace Surjective

/- The identity morphism of a formal algebraic space is surjective. -/

/- An isomorphism of formal algebraic spaces is surjective. -/

/- A surjective morphism of algebraic spaces is surjective as a morphism of
formal algebraic spaces, via the functor-of-points reduction. -/

/- A surjective morphism of formal algebraic spaces induces a surjective
morphism of algebraic-space reductions. -/

/- A morphism of formal algebraic spaces is surjective as soon as the induced
map of algebraic-space reductions is surjective. -/

end Surjective

end AlgebraicGeometry.FormalAlgebraicSpace
