/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.CodimensionZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteAbove
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reasonable

/-!
# Decency and finite irreducible components

Decency with finitely many irreducible components is characterized by
quasi-compact étale schemes and by dense open schemes with quasi-compact
generic-point morphisms. These conditions imply reasonableness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsReasonable

end IsReasonable

end AlgebraicGeometry.AlgebraicSpace
