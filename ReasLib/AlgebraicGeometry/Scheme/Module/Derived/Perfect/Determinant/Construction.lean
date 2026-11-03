/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.AffineRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace ActualGlobalDeterminant

open ActualAffineRestriction

variable (X : Scheme.{u})

end ActualGlobalDeterminant
