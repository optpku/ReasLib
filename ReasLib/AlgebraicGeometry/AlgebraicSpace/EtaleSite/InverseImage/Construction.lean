/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.SquareKan
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.TypeComparison

/-! # Geometric inverse image on the original Type u site

Data are restriction to specified atlas charts, the explicit square-colimit
inverse image, and small-index Ran back to the original site. The owner
comparison evaluates old sections on the actual square maps; it is never
chosen from an existence assertion about arbitrary functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Geometric

open Squares

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Geometric
