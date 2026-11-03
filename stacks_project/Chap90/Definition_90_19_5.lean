/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.AutomorphismFunctor
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u₁ v₁ u₂ v₂

/- Definition 90.19.5: for a projection cofibered in groupoids and a supplied
cleavage of its opposite, the automorphism functor sends an arrow under `p.obj x`
to the automorphisms of its pushforward of `x` in the fibre over the codomain.
Its maps are induced by the unique compatible pushforward comparison. -/

