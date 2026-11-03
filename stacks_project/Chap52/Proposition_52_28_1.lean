/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Proposition_52_28_1_Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology

/- Proposition 52.28.1: for a proper scheme `P` over a field, an ample invertible
module `L` with section `s`, a coherent module `F`, and the inverse system of the
cohomology modules of the infinitesimal neighborhoods `Qₙ` of `Q = Z(s)`, if
`depth(Fₚ) + dim(closure {p}) > σ` away from `Q`, then the canonical comparison
`Hⁱ(P, F) ⟶ lim Hⁱ(Qₙ, Fₙ)` is an isomorphism for `0 ≤ i < σ`; the
neighborhood terms are `Scheme.Hom.cohomology (toAmbient n ≫ P.hom)` of the
pulled-back module, transported to the ambient pushforward tower by the canonical
stage identifications. -/

end AlgebraicGeometry.Scheme.InfinitesimalNeighbourhoodCohomology
