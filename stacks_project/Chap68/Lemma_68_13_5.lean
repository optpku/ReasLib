/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidualSpace
import StacksCheckRecall

/-!
# Existence and uniqueness of residual spaces at a point

Every point of an algebraic space has a residual-space monomorphism, unique as
a subobject: any two such monomorphisms are related by a unique isomorphism
over the ambient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsResidualSpace

/- Lemma 68.13.5 (1): Let `S` be a scheme. Let `X` be an algebraic space over
`S`. Let `x ∈ |X|`. There exists a monomorphism `ι : Z ⟶ X` of algebraic
spaces over `S` such that `Z` satisfies the equivalent conditions of
Lemma 68.13.3 (reduced, locally Noetherian, and a singleton) and the image of
`Points.map ι` is `{x}`. -/

/- Lemma 68.13.5 (2): The monomorphism of Lemma 68.13.5 is unique as a
subobject: any two monomorphisms `Z ⟶ X` and `Z' ⟶ X` from algebraic spaces
satisfying the equivalent conditions of Lemma 68.13.3 whose images on points
are `{x}` are related by a unique isomorphism over `X`. -/

/- There is a unique morphism over `X` between residual spaces at the same
point. -/

/- Any morphism over `X` between residual spaces at the same point is an
isomorphism. -/

end IsResidualSpace

end AlgebraicGeometry.AlgebraicSpace
