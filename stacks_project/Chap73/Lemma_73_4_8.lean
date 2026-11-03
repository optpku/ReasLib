/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityRelocalization

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
open Etale.SpacesToBig

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/- Lemma 73.4.8 (1): the identity-base relocalization functor defines a morphism
of spaces-étale to big étale sites. -/

/- Lemma 73.4.8 (2): the identity-base site morphism induces the morphism of
topoi `π_X`. -/

/- Lemma 73.4.8 (3): the site-induced morphism `π_X` composed with
`i_X = i_{𝟙 X}` is the identity on the spaces-étale topos. -/

/- Lemma 73.4.8 (4): the inverse image `i_X⁻¹` equals the direct image
`π_{X,*}`. -/

/- Lemma 73.4.8 (5): the direct image `π_{X,*}` evaluates a big-étale sheaf
on the relocalized spaces-étale object. -/

end AlgebraicGeometry.AlgebraicSpace
