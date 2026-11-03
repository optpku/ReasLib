/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/- Lemma 34.4.14 (1): the identity-base relocalization functor defines a morphism
of small-to-big étale sites. -/

/- Lemma 34.4.14 (2): the identity-base site morphism induces the morphism of
topoi `π_S`. -/

/- Lemma 34.4.14 (3): the site-induced morphism `π_S` composed with
`i_S = i_{𝟙 S}` is the identity on the small étale topos. -/

/- Lemma 34.4.14 (4): the inverse image `i_S⁻¹` equals the direct image
`π_{S,*}`. -/

/- Lemma 34.4.14 (5): the direct image `π_{S,*}` evaluates a big-étale sheaf
on the relocalized small-étale object. -/

end AlgebraicGeometry.Scheme
