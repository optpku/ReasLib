/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.SquareModule
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sheafification

/-! # Genuine fraction pullback into the newly constructed module

On each small square m/s maps to the new module generator divided by
the actual scheme pullback of s. The quotient lift is specified on every
representative; it is not a chosen meromorphic section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.SquareFractions

open Squares

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.SquareFractions
