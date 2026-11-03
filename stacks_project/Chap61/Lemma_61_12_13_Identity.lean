/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig.Identity

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigProetaleSite

/- Lemma 61.12.13 (1): the identity-base relocalization functor defines a morphism
of small-to-big pro-étale sites. -/

/- Lemma 61.12.13 (2): the identity-base site morphism induces the morphism of
topoi `π_S`. -/

/- Lemma 61.12.13 (3): the site-induced morphism `π_S` composed with
`i_S = i_{𝟙 S}` has inverse image canonically isomorphic to the identity on the small pro-étale topos. -/

/- Lemma 61.12.13 (4): the inverse image `i_S⁻¹` equals the direct image
`π_{S,*}`. -/

/- Lemma 61.12.13 (5): the direct image `π_{S,*}` evaluates a big pro-étale sheaf
on the relocalized small pro-étale object. -/

/- Identity-base relocalization agrees with the full inclusion. -/

/- Identity-base relocalization is fully faithful. -/

/- Identity-base relocalization preserves the terminal object. -/

/- Sheaf pullback along identity-base relocalization preserves finite limits. -/

end AlgebraicGeometry.ChosenBigProetaleSite
