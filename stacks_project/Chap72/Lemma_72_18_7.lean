/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.ProjectionFormula
import StacksCheckRecall

/-!
# Lemma 72.18.7

Pullback of invertible modules multiplies the intersection number on the
scheme-theoretic image by the degree of `Z ⟶ f(Z)`, or vanishes if the image
dimension drops.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

-- Local instance justification (defeq pin): Match the Abelian-induced Preadditive and HasZeroMorphisms instances used by Intersection.number and its HasInjectiveResolutions parameters.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

universe u

/- Lemma 72.18.7 -/

