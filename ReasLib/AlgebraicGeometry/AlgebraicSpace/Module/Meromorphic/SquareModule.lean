/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.GeometricPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Pullback

/-! # Actual module sections on the small étale squares

The geometric generator comes from the concrete Lan and sheafification
units. The scalar step is the already constructed tensor/sheafification
unit. Neither step uses the old chosen module-pullback adjunction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory Opposite
open Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.SquareModule

open Squares

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.SquareModule
