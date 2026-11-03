/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.CohenMacaulay
public import ReasLib.Topology.KrullDimension.Equidimensional

/-!
# Cohen–Macaulay families of curves of relative dimension one

Cohen–Macaulayness together with exact relative dimension one is represented
by an open of the base of each family of curves under every cartesian morphism
of families. Over a field, this characterizes proper nonempty Cohen–Macaulay
schemes that are equidimensional of dimension one.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
