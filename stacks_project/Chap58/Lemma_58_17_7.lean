/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.NeighborhoodSections
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/- Lemma 58.17.7 (1): if `X` is a Noetherian quasi-affine scheme and neighborhood sections of
`𝒪_V` map isomorphically to the inverse limit of sections on the infinitesimal
neighbourhoods of a closed subscheme `Y ⊂ X`, then `colim_V FÉt_V ⟶ FÉt_Y` is fully
faithful. -/

/- Lemma 58.17.7 (2): if `X` is a Noetherian scheme with an ample invertible module `L`
whose nonnegative tensor powers are eventually neighborhood-complete along the infinitesimal
neighbourhoods of a closed subscheme `Y ⊂ X`, then `colim_V FÉt_V ⟶ FÉt_Y` is fully
faithful. -/

/- Lemma 58.17.7 (3): if `X` is a Noetherian scheme and every finite locally free module on
every open neighborhood `V` of a closed subscheme `Y ⊂ X` is neighborhood-complete along the
infinitesimal neighbourhoods of `Y`, then `colim_V FÉt_V ⟶ FÉt_Y` is fully faithful. -/

end AlgebraicGeometry.Scheme
