/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.SquareFractions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.SquareDirect

/-! # Meromorphic pullback with the new actual module as target

Squarewise quotient maps extend by small-index Ran and the certified
sheafification adjunction. Compatible values on all square source charts
glue by the inverse of their fixed restriction map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.Pullback

open Squares

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.Pullback
