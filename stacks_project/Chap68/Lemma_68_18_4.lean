/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber.Finite
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

/- Lemma 68.18.4: In the cartesian square of algebraic spaces over `S` with
legs `p : W ⟶ X`, `q : W ⟶ Z`, `f : X ⟶ Y`, and `g : Z ⟶ Y`, the pair-fibre
`fibre p q x z` is finite if `f` is of finite type and `f` is quasi-finite at
`x`, whenever `x` and `z` have the same image in `Points Y`. -/

end AlgebraicGeometry.AlgebraicSpace.Points
