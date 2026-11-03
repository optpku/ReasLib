/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Pullback

universe u

/- Lemma 31.6.4: for a morphism of schemes `f : X ⟶ S`, a quasi-coherent
`𝒪_S`-module `𝒢`, and a point `x : X`, if `f` is flat at `x`, `x` is generic in the fiber over
`f x`, and `f x` is weakly associated to `𝒢`, then `x` is weakly associated to the pullback of
`𝒢`. -/

