/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
import StacksCheckRecall

/-!
# Lemma 34.4.17

The small and big etale morphism API is owned by
`ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback` and
`ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig`.

@stack 021I
-/

@[expose] public section

open CategoryTheory
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}} (f : T ⟶ S)

/- Lemma 34.4.17 (1): small étale base change sends an object over `S` to its
pullback over `T`. -/
@[stacks 021I] #check
  (AlgebraicGeometry.Scheme.smallEtalePullback f : S.Etale ⥤ T.Etale)

/- Lemma 34.4.17 (2): small étale base change is continuous. -/
@[stacks 021I] #check
  (AlgebraicGeometry.Scheme.smallEtalePullback_isContinuous f :
    Functor.IsContinuous (AlgebraicGeometry.Scheme.smallEtalePullback f)
      S.smallEtaleTopology T.smallEtaleTopology)

/- Lemma 34.4.17 (3): small étale base change defines a morphism of sites. -/
@[stacks 021I] #check
  (AlgebraicGeometry.Scheme.smallEtalePullback_isMorphismOfSites f :
    CategoryTheory.IsMorphismOfSites S.smallEtaleTopology T.smallEtaleTopology
      (AlgebraicGeometry.Scheme.smallEtalePullback f))

variable [HasSheafify T.smallEtaleTopology (Type (u + 1))]

/- Lemma 34.4.17 (4): small étale base change induces the morphism of topoi
`f_small`. -/

/- Lemma 34.4.17 (5): the direct image along `f_small` evaluates a sheaf on
the base-changed object. -/

/- Lemma 34.4.17 (6): the relocalization morphism factors through the big
étale morphism and the identity-base relocalization. -/

/- Lemma 34.4.17 (7): the square comparing the small and big étale
morphisms commutes. -/

/- Lemma 34.4.17 (8): `f_small` factors through the big étale morphism and
the identity-base relocalization. -/

/- Lemma 34.4.17 (9): `f_small` is the composite of the small-to-big site
morphism with the relocalization morphism. -/

end AlgebraicGeometry.Scheme
