/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Polarized.ToSpaces
import StacksCheckRecall

/-!
# The forgetful functor from Polarized to Spaces'_{fp, flat, proper}
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces hiding p

noncomputable section

universe u

/- 99.14.1.1: the forgetful construction sends a polarized proper flat
finitely presented scheme family `(X ⟶ S, L)` to its underlying family
`(X ⟶ S)` in `Spaces'_{fp, flat, proper}`, retaining the cartesian square on
morphisms and forgetting the line-bundle isomorphism. -/

