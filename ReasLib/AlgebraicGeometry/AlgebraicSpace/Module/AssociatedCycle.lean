/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.LocallyFinsupp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.DeltaDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic

/-!
# Associated cycles of coherent modules

Component multiplicities are finite lengths at generic points of coherent support.
Associated cycles retain the multiplicity coefficients in a prescribed dimension.
For a good morphism, the support-dimension bound specifies the associated cycle's degree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set Topology TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end Modules

namespace Hom

end Hom

end AlgebraicGeometry.AlgebraicSpace
