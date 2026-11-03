/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Automorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Diagonal
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

/- 106.6.8.1: Acting on the supplied diagonal identifies the sheaf of
`O_U`-linear maps from `Δ^* Ω_{I/U}` to `C_{U/U'}` with the automorphism
sections of the first-order cartesian diagram. -/

