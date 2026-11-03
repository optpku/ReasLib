/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Pushforward
import StacksCheckRecall

open AlgebraicGeometry

universe u

/- Lemma 31.6.1: for an affine morphism of schemes `f : X ⟶ S` and a quasi-coherent
`𝒪_X`-module `ℱ`, the weakly associated points of `f_*ℱ` lie in the image under `f` of the
weakly associated points of `ℱ`. -/

