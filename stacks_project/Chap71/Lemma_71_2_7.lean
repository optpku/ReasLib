/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.WeaklyAssociatedPoints.Support
import StacksCheckRecall

/-!
# Lemma 71.2.7

On a decent algebraic space, every minimal specialization point of the support
of a quasi-coherent module is weakly associated to that module.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 71.2.7: for a scheme `S`, a decent algebraic space `X` over `S`
(for example a quasi-separated or locally separated algebraic space), and a
quasi-coherent `𝒪_X`-module `F`, every minimal specialization point of
`F.moduleSupport` is weakly associated to `F`. -/

/- If `x` lies in the support of a quasi-coherent module `F` on a decent
algebraic space and no distinct point of that support specializes to `x`, then
`x` is weakly associated to `F`. -/

