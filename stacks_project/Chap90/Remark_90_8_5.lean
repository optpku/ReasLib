/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.IsoClass

/-!
# Smoothness of the morphism to fibrewise isomorphism classes

If `F` is cofibered in groupoids over `ArtinianLocalAlgCat Λ k`, then the canonical
morphism to the category of fibrewise isomorphism classes is smooth.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Remark 90.8.5: if `F` is a category cofibered in groupoids over
`ArtinianLocalAlgCat Λ k`, then the canonical morphism `toIsoClass p` from `F` to
the category of fibrewise isomorphism classes is smooth. -/

