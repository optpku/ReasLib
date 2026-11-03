/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.ResidualConstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.Closure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints

/-! # The concrete reduced point closure in the quasi-separated source range

Its reduced atlas is the direct public owner. Its decency certificate
contains the explicitly descended equalizer-field point. No broad
unconditional point-closure integrality instance is introduced.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.PointClosure

variable {S : Scheme.{u}} {X : AlgebraicSpace S} (x : Points X)

end AlgebraicGeometry.AlgebraicSpace.PointClosure
