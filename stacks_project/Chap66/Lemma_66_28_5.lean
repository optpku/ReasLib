/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Reconstruction
import StacksCheckRecall

/-!
# Recovering isomorphisms of algebraic spaces over Spec ℤ from ringed topoi

If a morphism of small étale ringed topoi between algebraic spaces over `Spec ℤ`
is a ringed equivalence, then it is `2`-isomorphic to the morphism of ringed topoi
induced by a unique morphism of algebraic spaces, and that morphism is an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

/- Lemma 66.28.5: Each structure-map component of a ringed-topos equivalence is local. -/

/- Lemma 66.28.5 (1): An equivalence of small étale ringed topoi is induced, up to
`2`-isomorphism, by a unique morphism of algebraic spaces over `Spec ℤ`. -/

/- Lemma 66.28.5 (2): A morphism inducing a small étale ringed-topos morphism
`2`-isomorphic to a ringed-topos equivalence is an isomorphism of algebraic spaces. -/

