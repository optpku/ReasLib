/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AtlasDescent
import StacksCheckRecall

/-!
# Lemma 66.18.14

A sheaf on the small étale site of an algebraic space is equivalent to a sheaf
on a presenting atlas equipped with a cocycle isomorphism along the kernel pair.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory.Limits

universe u

/- Lemma 66.18.14 (1): for a sheaf F on X_étale, the inverse image
G = φ^{-1} F along a presenting atlas carries a canonical isomorphism
α : t^{-1} G ≅ s^{-1} G. -/

/- Lemma 66.18.14 (cocycle): the canonical kernel-pair isomorphism satisfies
the cocycle identity on the composable-arrow pullback. -/

/- Lemma 66.18.14 (2): the functor F ↦ (G, α) is an equivalence between sheaves
on X_étale and pairs (G, α) as above. -/

