/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubset.Proper.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 75.7.4: in a cartesian diagram of algebraic spaces over a scheme `S`,
if `f : X ⟶ Y` is locally of finite type and a closed subset `T ⊆ Points X` is
proper over `Y`, then its inverse image in `X'` is a closed subset of `Points X'`
proper over `Y'`. -/

