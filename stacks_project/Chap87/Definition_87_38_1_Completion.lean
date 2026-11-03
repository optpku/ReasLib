/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace

/-!
# Completion along a closed subspace

The completion, its infinitesimal-neighbourhood diagram, and its canonical maps
are provided by their shared mathematical owners.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom.InfinitesimalNeighbourhood

/- For `n ≤ m`, the defining ideal of the `m`th infinitesimal neighbourhood is
contained in the defining ideal of the `n`th neighbourhood. -/

/- The closed-subspace inclusion `Z_n ⟶ Z_m` of infinitesimal neighbourhoods
for `n ≤ m`. -/

/- On underlying maps into the coborder, `transition i h` is the nested
closed-subspace inclusion of the neighbourhood ideals. -/

/- The transition `Z_n ⟶ Z_m` is a relative thickening: a closed immersion
inducing an isomorphism on reductions. -/

/- Postcomposing a neighbourhood transition with `toAmbient` recovers the
earlier ambient inclusion. -/

end Hom.InfinitesimalNeighbourhood

/- A Yoneda section of `X` factors through the `n`th infinitesimal neighbourhood
of a closed immersion `i : Z ⟶ X` when it lifts along
`Hom.InfinitesimalNeighbourhood.toAmbient i n`. -/

/- Factoring through the `n`th infinitesimal neighbourhood means lifting along
`Hom.InfinitesimalNeighbourhood.toAmbient i n`. -/

/- The image of a section of the `n`th infinitesimal neighbourhood under
`Hom.InfinitesimalNeighbourhood.toAmbient i n` factors through that
neighbourhood. -/

/- Factoring through an infinitesimal neighbourhood is stable under
precomposition with a morphism of schemes over `S`. -/

/- A Yoneda section of `X` fppf-locally factors through some infinitesimal
neighbourhood of `i` when it does so after restriction along an fppf cover. -/

/- Fppf-local factorization is equivalent to factorization through neighbourhoods
on a covering family, with the neighbourhood allowed to vary over the cover. -/

/- A section that factors through some infinitesimal neighbourhood fppf-locally
factors through a neighbourhood. -/

/- Fppf-local factoring through an infinitesimal neighbourhood is stable under
precomposition with a morphism of schemes over `S`. -/

/- The completion of an algebraic space `X` along a closed subspace given by a
closed immersion `i : Z ⟶ X`, as the fppf sheaf of morphisms into `X` that
fppf-locally factor through some infinitesimal neighbourhood of `i`. -/

/- Sections of `completionAlongSubspace i` over `U` are the sections of
`X.functorOfPoints` that fppf-locally factor through some infinitesimal
neighbourhood of `i`. -/

/- The completion along a closed subspace is an fppf sheaf on schemes over `S`. -/

/- The completion of an algebraic space along a closed subspace is a formal
algebraic space. -/

/- The coequalizer size condition: there exist objects `U`, `R` of `(Sch/S)_fppf`
and fppf-locally surjective maps from their representables onto the completion
and onto the fibre product of that atlas with itself. -/

namespace completionAlongSubspace

/- The canonical morphism `completionAlongSubspace i ⟶ X.functorOfPoints` from
the completion along the closed subspace. -/

/- Components of `ι i` are the subtype projections of
`completionAlongSubspace i`. -/

/- A Yoneda section of `X` fppf-locally factors through some infinitesimal
neighbourhood of `i` if and only if it lifts through `ι i`. -/

/- The canonical morphism from the `n`th infinitesimal neighbourhood of a closed
immersion into the formal completion along that closed subspace. -/

/- Postcomposing `fromStage i n` with `ι i` recovers the neighbourhood inclusion
into `X`. -/

/- Neighbourhood transitions are compatible with the cocone maps
`fromStage i n`. -/

end completionAlongSubspace

/- The directed system of infinitesimal neighbourhoods of a closed immersion,
as functors of points. -/

/- Objects of `neighbourhoodSystem i` are the functors of points of the
infinitesimal neighbourhoods of `i`. -/

/- The cocone of infinitesimal neighbourhoods with vertex
`completionAlongSubspace i`. -/

/- Components of `fromStageCocone i` are the morphisms
`completionAlongSubspace.fromStage i n`. -/

/- A morphism from `completionAlongSubspace i` to an fppf sheaf is uniquely
determined by a compatible family of morphisms from the infinitesimal
neighbourhoods, so the completion is the colimit of the `Z_n` in fppf sheaves. -/

/- On test objects, `completionAlongSubspace.fromStage i n` is the image of
`Hom.InfinitesimalNeighbourhood.toAmbient i n` in the completion. -/

end AlgebraicGeometry.AlgebraicSpace
