/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Colimit

/-!
# Lemma 81.3.1

A scheme-colimit of schemes over `S` remains a colimit in algebraic spaces over `S`
under surjectivity of `∐ X_i ⟶ X`, étale base-change of the colimit, and an essential-image
hypothesis on separated cartesian étale systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u v

/- Lemma 81.3.1: A scheme colimit satisfying the étale base-change and descent criteria is also
a colimit in algebraic spaces after applying `schemeFunctor`. -/

